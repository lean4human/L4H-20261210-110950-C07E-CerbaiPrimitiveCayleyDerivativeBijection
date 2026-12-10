import Mathlib

universe u

/-- An exact alphabet size and a surjective word with that alphabet. -/
def CerbaiPrimitive.CayleyWord (U : Type u) :=
  Σ k : ℕ, {w : U → Fin k // Function.Surjective w}

/-- The positive letter represented by a zero based alphabet index. -/
def CerbaiPrimitive.letter {U : Type u} (w : CerbaiPrimitive.CayleyWord U) (x : U) : ℕ :=
  (w.2.1 x).val + 1

/-- A primitive word on the order obtained by adjoining a new minimum. -/
def CerbaiPrimitive.Derivative (U : Type u) [LinearOrder U] :=
  {w : CerbaiPrimitive.CayleyWord (WithBot U) //
    ∀ i j : WithBot U, i < j →
      (¬ ∃ k : WithBot U, i < k ∧ k < j) →
        CerbaiPrimitive.letter w i ≠ CerbaiPrimitive.letter w j}

/-- Two Cayley words on ordered complementary subsets of positions. -/
def CerbaiPrimitive.Square (U : Type u) :=
  Σ A : Set U, CerbaiPrimitive.CayleyWord A × CerbaiPrimitive.CayleyWord {x : U // x ∉ A}

/-- Transport fixes the extra position and moves every original position. -/
def CerbaiPrimitive.DerivativeRel {U V : Type u} [LinearOrder U] [LinearOrder V]
    (σ : U ≃o V) (p : CerbaiPrimitive.Derivative U) (q : CerbaiPrimitive.Derivative V) : Prop :=
  p.1.1 = q.1.1 ∧
    CerbaiPrimitive.letter p.1 (⊥ : WithBot U) =
      CerbaiPrimitive.letter q.1 (⊥ : WithBot V) ∧
    ∀ x : U,
      CerbaiPrimitive.letter p.1 (x : WithBot U) =
        CerbaiPrimitive.letter q.1 (σ x : WithBot V)

/-- Transport moves the two subsets and preserves the letters of both factors. -/
def CerbaiPrimitive.SquareRel {U V : Type u} [LinearOrder U] [LinearOrder V]
    (σ : U ≃o V) (p : CerbaiPrimitive.Square U) (q : CerbaiPrimitive.Square V) : Prop :=
  (∀ x : U, x ∈ p.1 ↔ σ x ∈ q.1) ∧
    p.2.1.1 = q.2.1.1 ∧ p.2.2.1 = q.2.2.1 ∧
    (∀ (x : U) (hx : x ∈ p.1) (hy : σ x ∈ q.1),
      CerbaiPrimitive.letter p.2.1 ⟨x, hx⟩ = CerbaiPrimitive.letter q.2.1 ⟨σ x, hy⟩) ∧
    (∀ (x : U) (hx : x ∉ p.1) (hy : σ x ∉ q.1),
      CerbaiPrimitive.letter p.2.2 ⟨x, hx⟩ = CerbaiPrimitive.letter q.2.2 ⟨σ x, hy⟩)

/-- A bijection of linear order species for the identity in Theorem 7.2. -/
def wishpool_target_prop : Prop :=
  ∃ Φ : ∀ (U : Type u) [LinearOrder U] [Finite U],
      CerbaiPrimitive.Derivative U ≃ CerbaiPrimitive.Square U,
    ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Finite U] [Finite V]
      (σ : U ≃o V) (p : CerbaiPrimitive.Derivative U) (q : CerbaiPrimitive.Derivative V),
      CerbaiPrimitive.DerivativeRel σ p q →
        CerbaiPrimitive.SquareRel σ (Φ U p) (Φ V q)
