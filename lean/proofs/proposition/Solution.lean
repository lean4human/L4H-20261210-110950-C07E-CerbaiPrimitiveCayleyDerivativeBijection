import Mathlib
import Target

private def withBotOrderIso {U : Type*} {V : Type*} [LinearOrder U] [LinearOrder V]
    (e : U ≃o V) : WithBot U ≃o WithBot V where
  toFun
    | ⊥ => ⊥
    | (x : U) => (e x : WithBot V)
  invFun
    | ⊥ => ⊥
    | (y : V) => (e.symm y : WithBot U)
  left_inv x := by
    cases x with
    | bot => rfl
    | coe x => simp
  right_inv y := by
    cases y with
    | bot => rfl
    | coe y => simp
  map_rel_iff' := by
    intro a b
    cases a with
    | bot =>
      cases b with
      | bot => simp
      | coe b => simp
    | coe a =>
      cases b with
      | bot => simp
      | coe b => simp

private def cayleyTransport {U : Type*} {V : Type*} (e : U ≃ V) :
    CerbaiPrimitive.CayleyWord U ≃ CerbaiPrimitive.CayleyWord V where
  toFun w := ⟨w.1, ⟨fun y => w.2.1 (e.symm y), w.2.2.comp e.symm.surjective⟩⟩
  invFun w := ⟨w.1, ⟨fun x => w.2.1 (e x), w.2.2.comp e.surjective⟩⟩
  left_inv w := by
    rcases w with ⟨k, ⟨f, hf⟩⟩
    dsimp
    congr 1
    apply Subtype.ext
    funext x
    simp
  right_inv w := by
    rcases w with ⟨k, ⟨f, hf⟩⟩
    dsimp
    congr 1
    apply Subtype.ext
    funext y
    simp

private def derivativeTransport {U : Type*} {V : Type*} [LinearOrder U] [LinearOrder V]
    (e : U ≃o V) : CerbaiPrimitive.Derivative U ≃ CerbaiPrimitive.Derivative V where
  toFun p :=
    ⟨cayleyTransport (withBotOrderIso e).toEquiv p.1, by
      intro i j hij hgap
      apply p.2 ((withBotOrderIso e).symm i) ((withBotOrderIso e).symm j)
      · exact (withBotOrderIso e).symm.strictMono hij
      · rintro ⟨k, h1, h2⟩
        apply hgap
        refine ⟨withBotOrderIso e k, ?_, ?_⟩
        · simpa using (withBotOrderIso e).strictMono h1
        · simpa using (withBotOrderIso e).strictMono h2⟩
  invFun q :=
    ⟨(cayleyTransport (withBotOrderIso e).toEquiv).symm q.1, by
      intro i j hij hgap
      apply q.2 (withBotOrderIso e i) (withBotOrderIso e j)
      · exact (withBotOrderIso e).strictMono hij
      · rintro ⟨k, h1, h2⟩
        apply hgap
        refine ⟨(withBotOrderIso e).symm k, ?_, ?_⟩
        · simpa using (withBotOrderIso e).symm.strictMono h1
        · simpa using (withBotOrderIso e).symm.strictMono h2⟩
  left_inv p := by
    apply Subtype.ext
    exact (cayleyTransport (withBotOrderIso e).toEquiv).left_inv p.1
  right_inv q := by
    apply Subtype.ext
    exact (cayleyTransport (withBotOrderIso e).toEquiv).right_inv q.1

private def setPreimageEquiv {U : Type*} {V : Type*} (e : U ≃ V) (A : Set U) :
    A ≃ (e.symm ⁻¹' A : Set V) where
  toFun x := ⟨e x.1, by simp [x.2]⟩
  invFun y := ⟨e.symm y.1, y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

private def setPreimageComplEquiv {U : Type*} {V : Type*} (e : U ≃ V) (A : Set U) :
    {x : U // x ∉ A} ≃ {y : V // y ∉ (e.symm ⁻¹' A : Set V)} where
  toFun x := ⟨e x.1, by simp [x.2]⟩
  invFun y := ⟨e.symm y.1, y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

private lemma cayleyWord_eq {U : Type*} {w₁ w₂ : CerbaiPrimitive.CayleyWord U}
    (hk : w₁.1 = w₂.1) (hf : ∀ x : U, (w₁.2.1 x).val = (w₂.2.1 x).val) : w₁ = w₂ := by
  rcases w₁ with ⟨k₁, ⟨f₁, hf₁⟩⟩
  rcases w₂ with ⟨k₂, ⟨f₂, hf₂⟩⟩
  dsimp at hk hf
  subst hk
  congr 1
  apply Subtype.ext
  funext x
  exact Fin.ext (hf x)

private lemma square_eq {U : Type*} {s₁ s₂ : CerbaiPrimitive.Square U}
    (hA : s₁.1 = s₂.1)
    (hk₁ : s₁.2.1.1 = s₂.2.1.1)
    (hk₂ : s₁.2.2.1 = s₂.2.2.1)
    (hf₁ : ∀ (x : U) (h₁ : x ∈ s₁.1) (h₂ : x ∈ s₂.1),
      (s₁.2.1.2.1 ⟨x, h₁⟩).val = (s₂.2.1.2.1 ⟨x, h₂⟩).val)
    (hf₂ : ∀ (x : U) (h₁ : x ∉ s₁.1) (h₂ : x ∉ s₂.1),
      (s₁.2.2.2.1 ⟨x, h₁⟩).val = (s₂.2.2.2.1 ⟨x, h₂⟩).val) : s₁ = s₂ := by
  rcases s₁ with ⟨A₁, w₁, v₁⟩
  rcases s₂ with ⟨A₂, w₂, v₂⟩
  dsimp at hA hk₁ hk₂ hf₁ hf₂
  subst hA
  congr 1
  exact Prod.ext
    (cayleyWord_eq hk₁ (fun x => hf₁ x.1 x.2 x.2))
    (cayleyWord_eq hk₂ (fun x => hf₂ x.1 x.2 x.2))

private def squareTransport {U : Type*} {V : Type*} (e : U ≃ V) :
    CerbaiPrimitive.Square U ≃ CerbaiPrimitive.Square V where
  toFun s :=
    ⟨e.symm ⁻¹' s.1,
      cayleyTransport (setPreimageEquiv e s.1) s.2.1,
      cayleyTransport (setPreimageComplEquiv e s.1) s.2.2⟩
  invFun s :=
    ⟨e ⁻¹' s.1,
      cayleyTransport (setPreimageEquiv e.symm s.1) s.2.1,
      cayleyTransport (setPreimageComplEquiv e.symm s.1) s.2.2⟩
  left_inv s := by
    apply square_eq
    · ext x; simp
    · rfl
    · rfl
    · intro x h₁ h₂
      change (s.2.1.2.1 ⟨e.symm (e x), _⟩).val = (s.2.1.2.1 ⟨x, h₂⟩).val
      exact congrArg (fun z => (s.2.1.2.1 z).val) (Subtype.ext (e.symm_apply_apply x))
    · intro x h₁ h₂
      change (s.2.2.2.1 ⟨e.symm (e x), _⟩).val = (s.2.2.2.1 ⟨x, h₂⟩).val
      exact congrArg (fun z => (s.2.2.2.1 z).val) (Subtype.ext (e.symm_apply_apply x))
  right_inv s := by
    apply square_eq
    · ext y; simp
    · rfl
    · rfl
    · intro y h₁ h₂
      change (s.2.1.2.1 ⟨e (e.symm y), _⟩).val = (s.2.1.2.1 ⟨y, h₂⟩).val
      exact congrArg (fun z => (s.2.1.2.1 z).val) (Subtype.ext (e.apply_symm_apply y))
    · intro y h₁ h₂
      change (s.2.2.2.1 ⟨e (e.symm y), _⟩).val = (s.2.2.2.1 ⟨y, h₂⟩).val
      exact congrArg (fun z => (s.2.2.2.1 z).val) (Subtype.ext (e.apply_symm_apply y))

private def withBotFinEquiv (n : ℕ) : WithBot (Fin n) ≃o Fin (n + 1) where
  toFun
    | ⊥ => 0
    | (i : Fin n) => i.succ
  invFun := Fin.cases ⊥ (fun i => (i : WithBot (Fin n)))
  left_inv x := by
    cases x with
    | bot => rfl
    | coe i => simp
  right_inv y := by
    refine Fin.cases ?_ ?_ y
    · rfl
    · intro i; simp
  map_rel_iff' := by
    intro a b
    cases a with
    | bot =>
      cases b with
      | bot => simp
      | coe j => simp
    | coe i =>
      cases b with
      | bot =>
        simp [Fin.succ_ne_zero]
      | coe j =>
        simp

private def AdjDistinct {n m : ℕ} (w : Fin (n + 1) → Fin m) : Prop :=
  ∀ i : Fin n, w i.castSucc ≠ w i.succ

private def derivFinEquiv (n : ℕ) :
    CerbaiPrimitive.Derivative (Fin n) ≃
      Σ k : ℕ, {w : Fin (n + 1) → Fin (k + 1) // Function.Surjective w ∧ AdjDistinct w} where
  toFun p :=
    have hm : 0 < p.1.1 := Fin.pos (p.1.2.1 ⊥)
    have hkm : p.1.1 = (p.1.1 - 1) + 1 := by omega
    ⟨p.1.1 - 1,
      ⟨fun i => Fin.cast hkm (p.1.2.1 ((withBotFinEquiv n).symm i)),
        by
          intro y
          rcases p.1.2.2 (Fin.cast hkm.symm y) with ⟨x, hx⟩
          refine ⟨withBotFinEquiv n x, ?_⟩
          simp [hx],
        by
          intro i hEq
          have hval : (p.1.2.1 ((withBotFinEquiv n).symm i.castSucc)).val =
              (p.1.2.1 ((withBotFinEquiv n).symm i.succ)).val := by
            simpa using congrArg Fin.val hEq
          have hne := p.2 ((withBotFinEquiv n).symm i.castSucc)
            ((withBotFinEquiv n).symm i.succ)
            ((withBotFinEquiv n).symm.strictMono (by
              show (i.castSucc : Fin (n + 1)) < i.succ
              exact Fin.castSucc_lt_succ))
            (by
              rintro ⟨k, h1, h2⟩
              have h1' : i.castSucc < withBotFinEquiv n k := by
                simpa using (withBotFinEquiv n).strictMono h1
              have h2' : withBotFinEquiv n k < i.succ := by
                simpa using (withBotFinEquiv n).strictMono h2
              have hv1 : i.val < (withBotFinEquiv n k).val := h1'
              have hv2 : (withBotFinEquiv n k).val < i.val + 1 := h2'
              omega)
          apply hne
          simp [CerbaiPrimitive.letter, hval]⟩⟩
  invFun s :=
    ⟨⟨s.1 + 1, ⟨fun x => s.2.1 (withBotFinEquiv n x),
      s.2.2.1.comp (withBotFinEquiv n).surjective⟩⟩,
      by
        intro i j hij hgap hlet
        have hlt : withBotFinEquiv n i < withBotFinEquiv n j :=
          (withBotFinEquiv n).strictMono hij
        have hstep : (withBotFinEquiv n j).val = (withBotFinEquiv n i).val + 1 := by
          by_contra hne
          have hlt2 : (withBotFinEquiv n i).val + 1 < (withBotFinEquiv n j).val := by
            have : (withBotFinEquiv n i).val < (withBotFinEquiv n j).val := hlt
            omega
          let mid : Fin (n + 1) := ⟨(withBotFinEquiv n i).val + 1, by
            have := (withBotFinEquiv n j).isLt
            omega⟩
          apply hgap
          refine ⟨(withBotFinEquiv n).symm mid, ?_, ?_⟩
          · have : withBotFinEquiv n i < mid := by
              change (withBotFinEquiv n i).val < (withBotFinEquiv n i).val + 1
              omega
            simpa using (withBotFinEquiv n).symm.strictMono this
          · have : mid < withBotFinEquiv n j := hlt2
            simpa using (withBotFinEquiv n).symm.strictMono this
        let idx : Fin n := ⟨(withBotFinEquiv n i).val, by
          have := (withBotFinEquiv n j).isLt
          omega⟩
        have hi : withBotFinEquiv n i = idx.castSucc := by
          ext; rfl
        have hj : withBotFinEquiv n j = idx.succ := by
          ext; exact hstep
        have hval : (s.2.1 idx.castSucc).val = (s.2.1 idx.succ).val := by
          have h1 : (s.2.1 (withBotFinEquiv n i)).val + 1 =
              (s.2.1 (withBotFinEquiv n j)).val + 1 := hlet
          rw [hi, hj] at h1
          omega
        exact s.2.2.2 idx (Fin.ext hval)⟩
  left_inv p := by
    apply Subtype.ext
    apply cayleyWord_eq
    · dsimp
      have hm : 0 < p.1.1 := Fin.pos (p.1.2.1 ⊥)
      omega
    · intro x
      simp
  right_inv s := by
    rcases s with ⟨k, ⟨w, hsurj, hadj⟩⟩
    have hk : k + 1 - 1 = k := by omega
    refine Sigma.ext hk ?_
    apply heq_of_eq
    apply Subtype.ext
    funext i
    ext
    simp

private def fwdPerm {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    Fin (n + 1) → Equiv.Perm (Fin (k + 1)) :=
  Fin.induction (Equiv.swap 0 c)
    (fun i π => π * Equiv.swap 0 (g i).succ)

private lemma fwdPerm_zero {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    fwdPerm c g 0 = Equiv.swap 0 c := by
  simp [fwdPerm]

private lemma fwdPerm_succ {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) (i : Fin n) :
    fwdPerm c g i.succ = fwdPerm c g i.castSucc * Equiv.swap 0 (g i).succ := by
  simp [fwdPerm]

private def fwdWord {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    Fin (n + 1) → Fin (k + 1) :=
  fun i => fwdPerm c g i 0

private lemma fwdWord_zero {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    fwdWord c g 0 = c := by
  simp [fwdWord, fwdPerm_zero]

private lemma fwdWord_succ {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) (i : Fin n) :
    fwdWord c g i.succ = fwdPerm c g i.castSucc (g i).succ := by
  simp [fwdWord, fwdPerm_succ]

private lemma fwdWord_adjDistinct {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    AdjDistinct (fwdWord c g) := by
  intro i h
  rw [fwdWord_succ] at h
  have h0 : (0 : Fin (k + 1)) = (g i).succ := (fwdPerm c g i.castSucc).injective h
  exact (Fin.succ_ne_zero (g i)) h0.symm

private def bwdPerm {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1)) :
    Fin (n + 1) → Equiv.Perm (Fin (k + 1)) :=
  Fin.induction (Equiv.swap 0 (w 0))
    (fun i π => π * Equiv.swap 0 (π.symm (w i.succ)))

private lemma bwdPerm_zero {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1)) :
    bwdPerm w 0 = Equiv.swap 0 (w 0) := by
  simp [bwdPerm]

private lemma bwdPerm_succ {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1)) (i : Fin n) :
    bwdPerm w i.succ =
      bwdPerm w i.castSucc * Equiv.swap 0 ((bwdPerm w i.castSucc).symm (w i.succ)) := by
  simp [bwdPerm]

private lemma bwdPerm_apply_zero {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1))
    (i : Fin (n + 1)) : bwdPerm w i 0 = w i := by
  refine Fin.induction ?_ ?_ i
  · simp [bwdPerm_zero]
  · intro j _
    simp [bwdPerm_succ]

private lemma bwdPerm_symm_ne_zero {n k : ℕ} {w : Fin (n + 1) → Fin (k + 1)}
    (hadj : AdjDistinct w) (i : Fin n) :
    (bwdPerm w i.castSucc).symm (w i.succ) ≠ 0 := by
  intro h
  have h1 : w i.succ = bwdPerm w i.castSucc 0 := by
    simpa using congrArg (bwdPerm w i.castSucc) h
  rw [bwdPerm_apply_zero] at h1
  exact hadj i h1.symm

private def bwdG {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1)) (hadj : AdjDistinct w) :
    Fin n → Fin k :=
  fun i => ((bwdPerm w i.castSucc).symm (w i.succ)).pred (bwdPerm_symm_ne_zero hadj i)

private lemma bwdPerm_fwdWord {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k)
    (i : Fin (n + 1)) : bwdPerm (fwdWord c g) i = fwdPerm c g i := by
  refine Fin.induction ?_ ?_ i
  · simp [bwdPerm_zero, fwdPerm_zero, fwdWord_zero]
  · intro j ih
    rw [bwdPerm_succ, fwdPerm_succ, ih, fwdWord_succ]
    simp

private lemma bwdG_fwdWord {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    bwdG (fwdWord c g) (fwdWord_adjDistinct c g) = g := by
  funext i
  simp [bwdG, bwdPerm_fwdWord, fwdWord_succ]

private lemma fwdPerm_bwdG {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1)) (hadj : AdjDistinct w)
    (i : Fin (n + 1)) : fwdPerm (w 0) (bwdG w hadj) i = bwdPerm w i := by
  refine Fin.induction ?_ ?_ i
  · simp [fwdPerm_zero, bwdPerm_zero]
  · intro j ih
    rw [fwdPerm_succ, bwdPerm_succ, ih]
    simp [bwdG]

private lemma fwdWord_bwdG {n k : ℕ} (w : Fin (n + 1) → Fin (k + 1)) (hadj : AdjDistinct w) :
    fwdWord (w 0) (bwdG w hadj) = w := by
  funext i
  simp [fwdWord, fwdPerm_bwdG, bwdPerm_apply_zero]

private lemma fwdPerm_range_iff {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k)
    (i : Fin (n + 1)) :
    (∃ j : Fin (n + 1), j ≤ i ∧ fwdWord c g j = fwdPerm c g i 0) ∧
      ∀ x : Fin k,
        (∃ j : Fin (n + 1), j ≤ i ∧ fwdWord c g j = fwdPerm c g i x.succ) ↔
        (∃ j : Fin n, j.castSucc < i ∧ g j = x) := by
  refine Fin.induction ?_ ?_ i
  · refine ⟨⟨0, le_rfl, rfl⟩, ?_⟩
    intro x
    constructor
    · rintro ⟨j, hj, hEq⟩
      have hj0 : j = 0 := Fin.le_zero_iff.mp hj
      subst hj0
      have h0 : (0 : Fin (k + 1)) = x.succ := (fwdPerm c g 0).injective hEq
      exact absurd h0.symm (Fin.succ_ne_zero x)
    · rintro ⟨j, hj, _⟩
      exact absurd hj (Fin.not_lt_zero _)
  · intro r ih
    refine ⟨⟨r.succ, le_rfl, rfl⟩, ?_⟩
    intro x
    by_cases hxr : x = g r
    · subst hxr
      constructor
      · intro _
        exact ⟨r, Fin.castSucc_lt_succ, rfl⟩
      · intro _
        rcases ih.1 with ⟨j, hj, hEq⟩
        refine ⟨j, le_trans hj (le_of_lt Fin.castSucc_lt_succ), ?_⟩
        rw [fwdPerm_succ]
        simpa [Equiv.Perm.mul_apply] using hEq
    · have hswap : fwdPerm c g r.succ x.succ = fwdPerm c g r.castSucc x.succ := by
        rw [fwdPerm_succ, Equiv.Perm.mul_apply]
        have hne0 : x.succ ≠ 0 := Fin.succ_ne_zero x
        have hneg : x.succ ≠ (g r).succ := fun h => hxr (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hneg]
      rw [hswap]
      constructor
      · rintro ⟨j, hj, hEq⟩
        by_cases hjr : j = r.succ
        · subst hjr
          rw [fwdWord_succ] at hEq
          exact absurd (Fin.succ_injective _ ((fwdPerm c g r.castSucc).injective hEq)).symm hxr
        · have hjlt : j < r.succ := lt_of_le_of_ne hj hjr
          have hjle : j ≤ r.castSucc := Fin.le_castSucc_iff.mpr hjlt
          rcases (ih.2 x).mp ⟨j, hjle, hEq⟩ with ⟨m, hm, hgm⟩
          exact ⟨m, lt_trans hm Fin.castSucc_lt_succ, hgm⟩
      · rintro ⟨m, hm, hgm⟩
        have hmr : m ≠ r := by
          intro h
          subst h
          exact hxr hgm.symm
        have hmle : m.castSucc ≤ r.castSucc := Fin.le_castSucc_iff.mpr hm
        have hmlt : m.castSucc < r.castSucc := lt_of_le_of_ne hmle (fun h => hmr (Fin.castSucc_injective _ h))
        rcases (ih.2 x).mpr ⟨m, hmlt, hgm⟩ with ⟨j, hj, hEq⟩
        exact ⟨j, le_trans hj (le_of_lt Fin.castSucc_lt_succ), hEq⟩

private lemma fwdWord_surjective_iff {n k : ℕ} (c : Fin (k + 1)) (g : Fin n → Fin k) :
    Function.Surjective (fwdWord c g) ↔ Function.Surjective g := by
  have hlast := fwdPerm_range_iff c g (Fin.last n)
  constructor
  · intro hsurj x
    rcases hsurj (fwdPerm c g (Fin.last n) x.succ) with ⟨j, hj⟩
    rcases (hlast.2 x).mp ⟨j, Fin.le_last j, hj⟩ with ⟨m, _, hgm⟩
    exact ⟨m, hgm⟩
  · intro hsurj y
    let z := (fwdPerm c g (Fin.last n)).symm y
    have hy : y = fwdPerm c g (Fin.last n) z := by simp [z]
    rw [hy]
    refine Fin.cases ?_ ?_ z
    · rcases hlast.1 with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    · intro x
      rcases hsurj x with ⟨m, hm⟩
      rcases (hlast.2 x).mpr ⟨m, Fin.castSucc_lt_last m, hm⟩ with ⟨j, _, hj⟩
      exact ⟨j, hj⟩

private def slotSwapEquiv (n k : ℕ) :
    {w : Fin (n + 1) → Fin (k + 1) // Function.Surjective w ∧ AdjDistinct w} ≃
      Fin (k + 1) × {g : Fin n → Fin k // Function.Surjective g} where
  toFun w :=
    ⟨w.1 0, ⟨bwdG w.1 w.2.2, by
      have h := (fwdWord_surjective_iff (w.1 0) (bwdG w.1 w.2.2)).mp
      rw [fwdWord_bwdG] at h
      exact h w.2.1⟩⟩
  invFun p :=
    ⟨fwdWord p.1 p.2.1,
      (fwdWord_surjective_iff p.1 p.2.1).mpr p.2.2,
      fwdWord_adjDistinct p.1 p.2.1⟩
  left_inv w := by
    apply Subtype.ext
    exact fwdWord_bwdG w.1 w.2.2
  right_inv p := by
    rcases p with ⟨c, ⟨g, hg⟩⟩
    apply Prod.ext
    · exact fwdWord_zero c g
    · apply Subtype.ext
      exact bwdG_fwdWord c g

private lemma splitCayley_eq {n : ℕ}
    {s₁ s₂ : Σ k : ℕ, Fin (k + 1) × {g : Fin n → Fin k // Function.Surjective g}}
    (hk : s₁.1 = s₂.1) (hc : s₁.2.1.val = s₂.2.1.val)
    (hg : ∀ x : Fin n, (s₁.2.2.1 x).val = (s₂.2.2.1 x).val) : s₁ = s₂ := by
  rcases s₁ with ⟨k₁, c₁, ⟨g₁, hg₁⟩⟩
  rcases s₂ with ⟨k₂, c₂, ⟨g₂, hg₂⟩⟩
  dsimp at hk hc hg
  subst hk
  congr 1
  exact Prod.ext (Fin.ext hc) (Subtype.ext (funext fun x => Fin.ext (hg x)))

private noncomputable def splitCayleyEquivSquare (n : ℕ) :
    (Σ k : ℕ, Fin (k + 1) × {g : Fin n → Fin k // Function.Surjective g}) ≃
      CerbaiPrimitive.Square (Fin n) where
  toFun
    | ⟨k, c, ⟨g, hg⟩⟩ =>
      ⟨{x : Fin n | (g x).val < c.val},
        ⟨c.val, ⟨fun x => ⟨(g x.1).val, x.2⟩, by
          intro y
          have hy : y.val < k := by
            have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
            omega
          rcases hg ⟨y.val, hy⟩ with ⟨x, hx⟩
          have hxA : x ∈ ({x : Fin n | (g x).val < c.val} : Set (Fin n)) := by
            change (g x).val < c.val
            rw [hx]
            exact y.isLt
          refine ⟨⟨x, hxA⟩, ?_⟩
          ext
          simp [hx]⟩⟩,
        ⟨k - c.val, ⟨fun x => ⟨(g x.1).val - c.val, by
          have hnot : ¬ (g x.1).val < c.val := x.2
          have hlt : (g x.1).val < k := (g x.1).isLt
          omega⟩, by
          intro y
          have hy : c.val + y.val < k := by
            have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
            have hylt : y.val < k - c.val := y.isLt
            omega
          rcases hg ⟨c.val + y.val, hy⟩ with ⟨x, hx⟩
          have hxA : x ∉ ({x : Fin n | (g x).val < c.val} : Set (Fin n)) := by
            change ¬ (g x).val < c.val
            rw [hx]
            dsimp
            omega
          refine ⟨⟨x, hxA⟩, ?_⟩
          ext
          simp [hx]⟩⟩⟩
  invFun
    | ⟨A, ⟨k₁, ⟨w₁, hw₁⟩⟩, ⟨k₂, ⟨w₂, hw₂⟩⟩⟩ =>
      letI : DecidablePred (· ∈ A) := Classical.decPred (· ∈ A)
      ⟨k₁ + k₂,
        ⟨⟨k₁, by omega⟩,
          ⟨fun x =>
            if hx : x ∈ A then
              ⟨(w₁ ⟨x, hx⟩).val, by have := (w₁ ⟨x, hx⟩).isLt; omega⟩
            else
              ⟨k₁ + (w₂ ⟨x, hx⟩).val, by have := (w₂ ⟨x, hx⟩).isLt; omega⟩,
            by
              intro y
              by_cases hy : y.val < k₁
              · rcases hw₁ ⟨y.val, hy⟩ with ⟨⟨x, hx⟩, hEq⟩
                refine ⟨x, ?_⟩
                ext
                simp [hx, hEq]
              · have hy2 : y.val - k₁ < k₂ := by
                  have := y.isLt
                  omega
                rcases hw₂ ⟨y.val - k₁, hy2⟩ with ⟨⟨x, hx⟩, hEq⟩
                refine ⟨x, ?_⟩
                ext
                simp [hx, hEq]
                omega⟩⟩⟩
  left_inv s := by
    classical
    rcases s with ⟨k, c, ⟨g, hg⟩⟩
    apply splitCayley_eq
    · dsimp
      have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
      omega
    · rfl
    · intro x
      dsimp
      by_cases hx : (g x).val < c.val
      · simp [hx]
      · simp [hx]
        omega
  right_inv s := by
    classical
    rcases s with ⟨A, ⟨k₁, ⟨w₁, hw₁⟩⟩, ⟨k₂, ⟨w₂, hw₂⟩⟩⟩
    apply square_eq
    · ext x
      by_cases hx : x ∈ A
      · simp [hx, (w₁ ⟨x, hx⟩).isLt]
      · simp [hx]
    · rfl
    · dsimp; omega
    · intro x h₁ h₂
      simp [h₂]
    · intro x h₁ h₂
      simp [h₂]

private noncomputable def finBijection (n : ℕ) :
    CerbaiPrimitive.Derivative (Fin n) ≃ CerbaiPrimitive.Square (Fin n) :=
  (derivFinEquiv n).trans
    ((Equiv.sigmaCongrRight (slotSwapEquiv n)).trans (splitCayleyEquivSquare n))

private lemma orderIso_fin_le_apply {n : ℕ} (τ : Fin n ≃o Fin n) (i : Fin n) : i ≤ τ i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.inductionOn with
    | zero => exact Fin.zero_le _
    | succ j ih =>
      have hlt : τ j.castSucc < τ j.succ := τ.strictMono Fin.castSucc_lt_succ
      have h1 : j.val ≤ (τ j.castSucc).val := ih
      have h2 : (τ j.castSucc).val < (τ j.succ).val := hlt
      show j.val + 1 ≤ (τ j.succ).val
      omega

private lemma orderIso_fin_eq_id {n : ℕ} (τ : Fin n ≃o Fin n) (i : Fin n) : τ i = i := by
  apply le_antisymm
  · have h := orderIso_fin_le_apply τ.symm (τ i)
    simpa using h
  · exact orderIso_fin_le_apply τ i

private lemma orderIso_fin_unique {U V : Type*} [LinearOrder U] [LinearOrder V] {n : ℕ}
    (eU : U ≃o Fin n) (eV : V ≃o Fin n) (σ : U ≃o V) (x : U) : eV (σ x) = eU x := by
  let τ : Fin n ≃o Fin n := eU.symm.trans (σ.trans eV)
  have h := orderIso_fin_eq_id τ (eU x)
  simpa [τ] using h

private noncomputable def phi (U : Type*) [LinearOrder U] [Finite U] :
    CerbaiPrimitive.Derivative U ≃ CerbaiPrimitive.Square U :=
  letI : Fintype U := Fintype.ofFinite U
  let eU : U ≃o Fin (Fintype.card U) := (Fintype.orderIsoFinOfCardEq (h := rfl)).symm
  (derivativeTransport eU).trans
    ((finBijection (Fintype.card U)).trans (squareTransport eU.symm.toEquiv))

private lemma phi_natural {U V : Type _} [LinearOrder U] [LinearOrder V]
    {n : ℕ} (eU : U ≃o Fin n) (eV : V ≃o Fin n)
    (σ : U ≃o V) (p : CerbaiPrimitive.Derivative U) (q : CerbaiPrimitive.Derivative V)
    (hrel : CerbaiPrimitive.DerivativeRel σ p q) :
    CerbaiPrimitive.SquareRel σ
      (squareTransport eU.symm.toEquiv (finBijection n (derivativeTransport eU p)))
      (squareTransport eV.symm.toEquiv (finBijection n (derivativeTransport eV q))) := by
  have heq : ∀ x : U, eV (σ x) = eU x := orderIso_fin_unique eU eV σ
  have hpq : derivativeTransport eU p = derivativeTransport eV q := by
    apply Subtype.ext
    apply cayleyWord_eq hrel.1
    intro i
    cases i with
    | bot =>
      have h := hrel.2.1
      simp only [CerbaiPrimitive.letter] at h
      have hval : (p.1.2.1 ⊥).val = (q.1.2.1 ⊥).val := by omega
      change (p.1.2.1 ⊥).val = (q.1.2.1 ⊥).val
      exact hval
    | coe y =>
      let x := eU.symm y
      have hxy : eU x = y := eU.apply_symm_apply y
      have hvx : eV.symm y = σ x := by
        apply eV.injective
        rw [eV.apply_symm_apply, heq x, hxy]
      have h := hrel.2.2 x
      simp only [CerbaiPrimitive.letter] at h
      have hval : (p.1.2.1 (x : WithBot U)).val = (q.1.2.1 (σ x : WithBot V)).val := by omega
      change (p.1.2.1 (eU.symm y : WithBot U)).val = (q.1.2.1 (eV.symm y : WithBot V)).val
      rw [hvx]
      exact hval
  rw [hpq]
  set s := finBijection n (derivativeTransport eV q)
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro x
    change eU x ∈ s.1 ↔ eV (σ x) ∈ s.1
    rw [heq x]
  · intro x hx hy
    change (s.2.1.2.1 ⟨eU x, _⟩).val + 1 = (s.2.1.2.1 ⟨eV (σ x), _⟩).val + 1
    exact congrArg (fun z => (s.2.1.2.1 z).val + 1) (Subtype.ext (heq x).symm)
  · intro x hx hy
    change (s.2.2.2.1 ⟨eU x, _⟩).val + 1 = (s.2.2.2.1 ⟨eV (σ x), _⟩).val + 1
    exact congrArg (fun z => (s.2.2.2.1 z).val + 1) (Subtype.ext (heq x).symm)

private lemma phi_natural_card {U V : Type _} [LinearOrder U] [LinearOrder V]
    {nU nV : ℕ} (hcard : nU = nV) (eU : U ≃o Fin nU) (eV : V ≃o Fin nV)
    (σ : U ≃o V) (p : CerbaiPrimitive.Derivative U) (q : CerbaiPrimitive.Derivative V)
    (hrel : CerbaiPrimitive.DerivativeRel σ p q) :
    CerbaiPrimitive.SquareRel σ
      (squareTransport eU.symm.toEquiv (finBijection nU (derivativeTransport eU p)))
      (squareTransport eV.symm.toEquiv (finBijection nV (derivativeTransport eV q))) := by
  subst hcard
  exact phi_natural eU eV σ p q hrel

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun U _ _ => phi U, ?_⟩
  intro U V _ _ _ _ σ p q hrel
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card U = Fintype.card V := Fintype.card_congr σ.toEquiv
  let eU : U ≃o Fin (Fintype.card U) := (Fintype.orderIsoFinOfCardEq (h := rfl)).symm
  let eV : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq (h := rfl)).symm
  exact phi_natural_card hcard eU eV σ p q hrel
