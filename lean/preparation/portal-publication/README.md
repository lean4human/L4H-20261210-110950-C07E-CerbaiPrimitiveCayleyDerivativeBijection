# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A direct bijection for the derivative of primitive Cayley permutations

## Original statement

    For each finite totally ordered set $U$, construct a direct bijection $\Phi_U:\operatorname{Prim}'[U]\to(\operatorname{Cay}\cdot\operatorname{Cay})[U]$ and give its inverse. For every order isomorphism $\sigma:U\to V$ and every $w\in\operatorname{Prim}'[U]$, require $\Phi_V(\sigma_*w)=\sigma_*(\Phi_U(w))$, where $\sigma_*$ denotes transport of position labels. The construction includes $U=\varnothing$.

## Source or original work

    Giulio Cerbai, Anders Claesson, Dana C. Ernst, and Hannah Golab, “Pattern-avoiding Cayley permutations via combinatorial species”, Australasian Journal of Combinatorics 94(2) (2026), 267–299. §7, printed p. 292 (PDF p. 26), final paragraph beginning “Despite its simplicity, we could not find a bijective proof of the species equality”, referring to Theorem 7.2 on printed p. 290 (PDF p. 24).

## Definitions and assumptions

    Write $[k]=\{1,\ldots,k\}$ for a nonnegative integer $k$, with $[0]=\varnothing$. A Cayley permutation on a set of positions is a surjection onto $[k]$ for some $k$. A primitive Cayley permutation is nonempty and has unequal letters in adjacent positions. The derivative $\operatorname{Prim}'[U]$ consists of primitive Cayley permutations on $1\oplus U$, obtained by adjoining a new minimum $\star$. An element of the product consists of an ordered decomposition $U=A\sqcup B$ and a Cayley permutation on each of $A$ and $B$. The subsets inherit the order from $U$ and may interleave. An empty factor uses the empty alphabet. Relabeling fixes all letter values and carries the adjoined minimum to the adjoined minimum.
