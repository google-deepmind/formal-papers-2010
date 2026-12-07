module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Papers.arxiv_1002_4435.Encodings
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Recognizing Uniquely Hamiltonian Graphs: Cycle Ideals and Gröbner Bases (Section 3)

Formalization of the cycle ideals, reduced Gröbner bases (`cycleGB`), and affine Hilbert series
corollary (`ejc.tex:583-672`) from Section 3 of J. A. De Loera, C. Hillar, P. N. Malkin, and
M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`).
The cycle ideal radicality, Hamiltonian ideal decomposition (`cycencodingthm`, `H_Gcountscycles`,
`H_Gdecompthm`), and Examples 3.11--3.12 reside in
`Papers.arxiv_1002_4435.HamiltonianDecomposition`.

All declarations live in `namespace Papers.arxiv_1002_4435` and use standard Lean axioms.

## Main declarations

* `neZero_nat_of_isPrimitiveRoot`, `omega_sq_ne_one`, `omega_cube_sub_omega_ne_zero`,
  `not_forall_geomSum_eq_zero_of_isPrimitiveRoot`, `isPrimitiveRoot_iff_forall_Ico_geomSum_eq_zero`,
  `isPrimitiveRoot_iff_isRoot_cyclotomic`
* `IsDirectedCycleTuple`, `IsDoublyCoveredCycleTuple`, `fin_val_add_one`, `shiftFin`,
  `shiftFin_apply`, `revAtZeroFin`, `revAtZeroFin_apply`, `directedCycleArcs`,
  `undirectedCycleGen`, `directedCycleGen`, `undirectedCycleIdealFin`, `directedCycleIdealFin`,
  `undirectedCycleIdeal`, `directedCycleIdeal`
* `degree_add_eq_of_support_subset`, `support_neg_one_subset`, `degree_pow_X`,
  `isReducedGroebnerBasis_undirectedCycleIdealFin`, `isReducedGroebnerBasis_directedCycleIdealFin`,
  `isReducedGroebnerBasis_undirectedCycleIdealFin_degRevLex`,
  `isReducedGroebnerBasis_directedCycleIdealFin_degRevLex`
* `dMon`, `dMon_inj`, `standardMonomials_directedCycleIdealFin_eq`, `uMon`, `uMon_inj`,
  `standardMonomials_undirectedCycleIdealFin_eq`
* `affineFiltration`, `affineGradedDim`, `affineHilbertSeries`,
  `finrank_affineFiltration_eq_natCard`, `finrank_affineFiltration_initialIdeal_eq`,
  `affineGradedDim_directedCycleIdealFin`, `affineGradedDim_undirectedCycleIdealFin`,
  `affineHilbertSeries_directedCycleIdealFin`, `affineHilbertSeries_undirectedCycleIdealFin`

## Source correspondence

* `ejc.tex` (Section 3, lines 583-672): `ejc.tex:592-594`,
  Equations `(26)`/`(27)`, and
  Corollary 3.5 (`ejc.tex:667-672`).

## Formalization Notes

* `ejc.tex:592`: `1 ≤ i ≤ n` includes `i = n` where the sum is `(n : K) ≠ 0`
  (`not_forall_geomSum_eq_zero_of_isPrimitiveRoot`; repaired on `Finset.Ico 1 n`).
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial
open scoped MonomialOrder

/-! ### 0. Primitive Root Characteristic and Cyclotomic Equations -/

section PrimitiveRootEquations

/-- Any field `K` containing a primitive `k`-th root of unity (`0 < k`) satisfies `(k : K) ≠ 0`. -/
theorem neZero_nat_of_isPrimitiveRoot {K : Type*} [Field K] {k : ℕ} (hk : 0 < k)
    {ω : K} (hω : IsPrimitiveRoot ω k) : (k : K) ≠ 0 := by
  intro hk0; set p : ℕ := ringChar K
  have hpdvd : p ∣ k := (CharP.cast_eq_zero_iff K p k).mp hk0
  rcases CharP.char_is_prime_or_zero K p with hp | hp0
  · obtain ⟨m, hkm⟩ := hpdvd
    have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hkm ▸ hk)
    have hmlt : m < k := by have := hp.one_lt; nlinarith
    have hpow : (ω ^ m - 1) ^ p = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm m p, ← hkm, hω.pow_eq_one, sub_self]
    exact (Nat.le_of_dvd hmpos ((hω.pow_eq_one_iff_dvd m).mp
      (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)))).not_gt hmlt
  · rw [hp0, zero_dvd_iff] at hpdvd; exact hk.ne' hpdvd

/-- If `ω` is a primitive `k`-th root of unity with `2 < k`, then `ω ^ 2 ≠ 1`. -/
lemma omega_sq_ne_one {K : Type*} [Field K] {k : ℕ} (hk : 2 < k)
    {ω : K} (hω : IsPrimitiveRoot ω k) : ω ^ 2 ≠ 1 := fun h ↦ by
  have := Nat.le_of_dvd (by decide) ((hω.pow_eq_one_iff_dvd 2).mp h); omega

/-- If `ω` is a primitive `k`-th root of unity with `2 < k`, then `ω ^ 3 - ω ≠ 0`. -/
theorem omega_cube_sub_omega_ne_zero {K : Type*} [Field K] {k : ℕ} (hk : 2 < k)
    {ω : K} (hω : IsPrimitiveRoot ω k) : ω ^ 3 - ω ≠ 0 := fun h ↦ by
  rcases mul_eq_zero.mp (show ω * (ω ^ 2 - 1) = 0 by linear_combination h) with h0 | h1
  · exact hω.ne_zero (by omega) h0
  · exact omega_sq_ne_one hk hω (sub_eq_zero.mp h1)

/-- In `ejc.tex:592`, `1 ≤ i ≤ n` includes `i = n`, where the geometric sum equals `(n : K) ≠ 0`. -/
theorem not_forall_geomSum_eq_zero_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) {ω : K} (hω : IsPrimitiveRoot ω n) :
    ¬ ∀ i ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range n, (ω ^ i) ^ r = 0 := by
  intro hall; have hn0 := hall n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  simp only [hω.pow_eq_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hn0
  exact neZero_nat_of_isPrimitiveRoot hn hω hn0

/-- Repaired primitive-root characterization (`1 ≤ i < n` with `1 < n` and `(n : K) ≠ 0`). -/
theorem isPrimitiveRoot_iff_forall_Ico_geomSum_eq_zero {K : Type*} [Field K] {n : ℕ}
    (hn : 1 < n) (hnK : (n : K) ≠ 0) {ω : K} :
    IsPrimitiveRoot ω n ↔ ∀ i ∈ Finset.Ico 1 n, ∑ r ∈ Finset.range n, (ω ^ i) ^ r = 0 := by
  constructor
  · intro hω i hi; rw [Finset.mem_Ico] at hi
    have hmul : (∑ r ∈ Finset.range n, (ω ^ i) ^ r) * (1 - ω ^ i) = 0 := by
      rw [geom_sum_mul_neg, ← pow_mul, mul_comm i n, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right fun h ↦ by
      have := Nat.le_of_dvd hi.1 ((hω.pow_eq_one_iff_dvd i).mp (sub_eq_zero.mp h).symm); omega
  · intro hsum
    have h1 := hsum 1 (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩); simp only [pow_one] at h1
    have hwn : ω ^ n = 1 := by
      have hmul := geom_sum_mul_neg ω n; rw [h1, zero_mul] at hmul
      exact (sub_eq_zero.mp hmul.symm).symm
    refine (IsPrimitiveRoot.iff_def ω n).mpr ⟨hwn, fun l hl ↦ ?_⟩; by_contra hndvd
    have hwr : ω ^ (l % n) = 1 := by
      have hl' : ω ^ (n * (l / n) + l % n) = 1 := by rwa [Nat.div_add_mod l n]
      rwa [pow_add, pow_mul, hwn, one_pow, one_mul] at hl'
    have hrsum := hsum (l % n) (Finset.mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0), Nat.mod_lt l (by omega)⟩)
    simp only [hwr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hrsum
    exact hnK hrsum

/-- Cyclotomic polynomial characterization: when `(n : K) ≠ 0`, the roots of
`Polynomial.cyclotomic n K` in `K` are precisely the primitive `n`-th roots of unity. -/
theorem isPrimitiveRoot_iff_isRoot_cyclotomic {K : Type*} [Field K] {n : ℕ}
    (hn : (n : K) ≠ 0) {ω : K} :
    Polynomial.IsRoot (Polynomial.cyclotomic n K) ω ↔ IsPrimitiveRoot ω n := by
  have : NeZero (n : K) := ⟨hn⟩
  exact Polynomial.isRoot_cyclotomic_iff

end PrimitiveRootEquations

/-! ### 1. Cycle Tuples, Encodings, and Cycle Ideals -/

section CycleIdeals

variable {V : Type*}

/-- Value of `i + 1` in `Fin k` for `NeZero k`. -/
lemma fin_val_add_one {k : ℕ} [NeZero k] (i : Fin k) : (i + 1).val = (i.val + 1) % k := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A length-`k` directed cycle tuple `v : Fin k ↪ V` in `D` (`D.Adj (v i) (v (i + 1))`). -/
def IsDirectedCycleTuple (D : Digraph V) {k : ℕ} [NeZero k] (v : Fin k ↪ V) : Prop :=
  ∀ i : Fin k, D.Adj (v i) (v (i + 1))

lemma isDirectedCycleTuple_def (D : Digraph V) {k : ℕ} [NeZero k] (v : Fin k ↪ V) :
    IsDirectedCycleTuple D v = ∀ i : Fin k, D.Adj (v i) (v (i + 1)) := by
  delta IsDirectedCycleTuple; rfl

/-- A doubly covered cycle tuple in `D`: consecutive vertices are joined in both directions. -/
def IsDoublyCoveredCycleTuple (D : Digraph V) {k : ℕ} [NeZero k] (v : Fin k ↪ V) : Prop :=
  ∀ i : Fin k, D.Adj (v i) (v (i + 1)) ∧ D.Adj (v (i + 1)) (v i)

lemma isDoublyCoveredCycleTuple_def (D : Digraph V) {k : ℕ} [NeZero k] (v : Fin k ↪ V) :
    IsDoublyCoveredCycleTuple D v =
      ∀ i : Fin k, D.Adj (v i) (v (i + 1)) ∧ D.Adj (v (i + 1)) (v i) := by
  delta IsDoublyCoveredCycleTuple; rfl

theorem isDoublyCoveredCycleTuple_toDigraph_iff (G : SimpleGraph V) {k : ℕ} [NeZero k]
    (v : Fin k ↪ V) :
    IsDoublyCoveredCycleTuple G.toDigraph v ↔ IsDirectedCycleTuple G.toDigraph v :=
  ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, (SimpleGraph.toDigraph_adj G _ _).mpr
    ((SimpleGraph.toDigraph_adj G _ _).mp (h i)).symm⟩⟩

/-- Cyclic index shift `i ↦ r + i` on `Fin k`. -/
@[expose] def shiftFin {k : ℕ} (r : Fin k) : Fin k ≃ Fin k where
  toFun i := r + i
  invFun i := i - r
  left_inv i := by cases k with | zero => exact i.elim0 | succ _ => exact add_sub_cancel_left r i
  right_inv i := by cases k with | zero => exact i.elim0 | succ _ => exact add_sub_cancel r i

/-- Applying `shiftFin r` yields `r + i`. -/
@[simp] theorem shiftFin_apply {k : ℕ} (r i : Fin k) : shiftFin r i = r + i := rfl

/-- Applying `(shiftFin r).symm` yields `i - r`. -/
@[simp] theorem shiftFin_symm_apply {k : ℕ} (r i : Fin k) : (shiftFin r).symm i = i - r := rfl

/-- Reversal `j ↦ -j` on `Fin k` fixing `0`. -/
@[expose] def revAtZeroFin {k : ℕ} : Fin k ≃ Fin k where
  toFun i := -i
  invFun i := -i
  left_inv i := by cases k with | zero => exact i.elim0 | succ _ => exact neg_neg i
  right_inv i := by cases k with | zero => exact i.elim0 | succ _ => exact neg_neg i

/-- Applying `revAtZeroFin` yields `-i`. -/
@[simp] theorem revAtZeroFin_apply {k : ℕ} (i : Fin k) : revAtZeroFin i = -i := rfl

/-- Applying `revAtZeroFin.symm` yields `-i`. -/
@[simp] theorem revAtZeroFin_symm_apply {k : ℕ} (i : Fin k) : revAtZeroFin.symm i = -i := rfl

/-- Cyclic shifts preserve directed cycle tuples. -/
theorem isDirectedCycleTuple_shift {D : Digraph V} {k : ℕ} [NeZero k] {v : Fin k ↪ V}
    (hv : IsDirectedCycleTuple D v) (r : Fin k) :
    IsDirectedCycleTuple D ((shiftFin r).toEmbedding.trans v) := fun i ↦ by
  change D.Adj (v (r + i)) (v (r + (i + 1))); rw [← add_assoc]; exact hv (r + i)

/-- Reversal preserves directed cycle tuples in the bidirected digraph `G.toDigraph`. -/
theorem isDirectedCycleTuple_rev_toDigraph (G : SimpleGraph V) {k : ℕ} [NeZero k]
    {v : Fin k ↪ V} (hv : IsDirectedCycleTuple G.toDigraph v) :
    IsDirectedCycleTuple G.toDigraph (revAtZeroFin.toEmbedding.trans v) := fun i ↦ by
  change G.toDigraph.Adj (v (-i)) (v (-(i + 1)))
  rw [show (-i : Fin k) = -(i + 1) + 1 by abel]
  exact (SimpleGraph.toDigraph_adj G _ _).mpr
    ((SimpleGraph.toDigraph_adj G _ _).mp (hv (-(i + 1)))).symm

/-- Equivalence between `D.HasDirectedHamiltonCycle` and a bijective `IsDirectedCycleTuple`. -/
theorem hasDirectedHamiltonCycle_iff_exists_isDirectedCycleTuple [Fintype V] [Nonempty V]
    (D : Digraph V) :
    D.HasDirectedHamiltonCycle ↔
      ∃ v : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple D v.toEmbedding := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  rw [Digraph.hasDirectedHamiltonCycle_iff]; let e := ZMod.finEquiv (Fintype.card V)
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨e.toEquiv.trans ψ, fun i ↦ by simpa [e, map_add] using hψ (e i)⟩,
    fun ⟨v, hv⟩ ↦ ⟨e.toEquiv.symm.trans v, fun t ↦ by simpa [e, map_add] using hv (e.symm t)⟩⟩

/-- Equivalence between `IsDirectedCycleTuple D v` and `D.IsDirectedCycle (List.ofFn v)`. -/
theorem isDirectedCycleTuple_iff_isDirectedCycle {k : ℕ} [NeZero k] (D : Digraph V)
    (v : Fin k ↪ V) : IsDirectedCycleTuple D v ↔ D.IsDirectedCycle (List.ofFn v) := by
  have hk := NeZero.pos k; rw [Digraph.isDirectedCycle_iff]
  have hstep : ∀ i : Fin k, (hi : i.val + 1 < k) → i + 1 = ⟨i.val + 1, hi⟩ := fun i hi ↦
    Fin.ext (by rw [fin_val_add_one, Nat.mod_eq_of_lt hi])
  have hlast : (⟨k - 1, Nat.sub_lt hk one_pos⟩ + 1 : Fin k) = 0 := Fin.ext <| by
    rw [fin_val_add_one]; dsimp only [Fin.val_zero]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
  constructor
  · intro hv
    refine ⟨by simp [List.ofFn_eq_nil_iff, hk.ne'], List.nodup_ofFn.mpr v.injective, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]; intro i hi; simp only [List.length_ofFn] at hi
      simpa [hstep ⟨i, by omega⟩ hi] using hv ⟨i, by omega⟩
    · rw [List.getLast_ofFn, List.head_ofFn]
      simpa [Fin.last, hlast] using hv ⟨k - 1, Nat.sub_lt hk one_pos⟩
  · rintro ⟨_, _, hchain, hclose⟩ i
    by_cases hi : i.val + 1 < k
    · have hget := (List.isChain_iff_getElem.mp hchain) i.val (by simpa using hi)
      simp only [List.getElem_ofFn] at hget; rwa [hstep i hi]
    · have hieq : i = ⟨k - 1, Nat.sub_lt hk one_pos⟩ :=
        Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hieq, hlast]; simpa [List.getLast_ofFn, List.head_ofFn, Fin.last] using hclose

/-- Directed arc set `{(v i, v (i + 1)) | i : Fin k}` associated to a cycle tuple `v`. -/
@[expose] def directedCycleArcs [DecidableEq V] {k : ℕ} [NeZero k] (v : Fin k ↪ V) :
    Finset (V × V) := Finset.univ.image fun i : Fin k ↦ (v i, v (i + 1))

/-- Cyclic shifts leave `directedCycleArcs` invariant. -/
theorem directedCycleArcs_shift [DecidableEq V] {k : ℕ} [NeZero k] (v : Fin k ↪ V) (r : Fin k) :
    directedCycleArcs ((shiftFin r).toEmbedding.trans v) = directedCycleArcs v := by
  ext ⟨a, b⟩
  simp only [directedCycleArcs, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Embedding.coe_trans, Equiv.toEmbedding_apply, Function.comp_apply, shiftFin,
    Equiv.coe_fn_mk]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨r + i, by rwa [add_assoc]⟩,
    fun ⟨j, h⟩ ↦ ⟨j - r, by rwa [add_sub_cancel, ← add_assoc, add_sub_cancel]⟩⟩

/-- Two bijective cycle tuples with equal `directedCycleArcs` differ by a cyclic shift. -/
theorem directedCycleTuple_eq_shift_of_directedCycleArcs_eq [DecidableEq V] {k : ℕ} [NeZero k]
    {v₁ v₂ : Fin k ≃ V} (h : directedCycleArcs v₁.toEmbedding = directedCycleArcs v₂.toEmbedding) :
    ∃ r : Fin k, v₁ = (shiftFin r).trans v₂ := by
  let r : Fin k := v₂.symm (v₁ 0); refine ⟨r, Equiv.ext fun i ↦ ?_⟩
  have hnat : ∀ m : ℕ, ∀ hm : m < k, v₁ ⟨m, hm⟩ = v₂ (r + ⟨m, hm⟩) := fun m hm ↦ by
    induction m with
    | zero => simp [r]
    | succ m ih =>
      have hm0 : m < k := by omega
      have hsucc : (⟨m, hm0⟩ + 1 : Fin k) = ⟨m + 1, hm⟩ :=
        Fin.ext (by rw [fin_val_add_one, Nat.mod_eq_of_lt hm])
      have hmem : (v₁ ⟨m, hm0⟩, v₁ ⟨m + 1, hm⟩) ∈ directedCycleArcs v₂.toEmbedding := by
        rw [← h]; exact Finset.mem_image.mpr ⟨⟨m, hm0⟩, Finset.mem_univ _, by simp [hsucc]⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem; obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
      rw [← hj2, v₂.injective (hj1.trans (ih hm0)), Equiv.toEmbedding_apply, add_assoc, hsucc]
  simpa [shiftFin] using hnat i.val i.isLt

/-- The `k` generating polynomials (`(26)` in `ejc.tex:612-618`) of the doubly covered undirected
cycle encoding for `2 < k` in `MvPolynomial (Fin k) K`. -/
noncomputable def undirectedCycleGen {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] (ω : K)
    (i : Fin k) : MvPolynomial (Fin k) K :=
  if i.val < k - 2 then
    X i + C ((ω ^ ((i.val : ℤ) + 3) - ω ^ (1 - (i.val : ℤ))) / (ω ^ 3 - ω)) * X ⟨k - 2, by omega⟩
      + C ((ω ^ (-(i.val : ℤ)) - ω ^ ((i.val : ℤ) + 4)) / (ω ^ 3 - ω)) * X ⟨k - 1, by omega⟩
  else if i.val = k - 2 then
    (X ⟨k - 2, by omega⟩ - C ω * X ⟨k - 1, by omega⟩) *
      (X ⟨k - 2, by omega⟩ - C ω⁻¹ * X ⟨k - 1, by omega⟩)
  else X ⟨k - 1, by omega⟩ ^ k - 1

lemma undirectedCycleGen_def {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] (ω : K) (i : Fin k) :
    undirectedCycleGen hk ω i =
      if i.val < k - 2 then
        X i + C ((ω ^ ((i.val : ℤ) + 3) - ω ^ (1 - (i.val : ℤ))) / (ω ^ 3 - ω)) *
          X ⟨k - 2, by omega⟩ +
        C ((ω ^ (-(i.val : ℤ)) - ω ^ ((i.val : ℤ) + 4)) / (ω ^ 3 - ω)) * X ⟨k - 1, by omega⟩
      else if i.val = k - 2 then
        (X ⟨k - 2, by omega⟩ - C ω * X ⟨k - 1, by omega⟩) *
          (X ⟨k - 2, by omega⟩ - C ω⁻¹ * X ⟨k - 1, by omega⟩)
      else X ⟨k - 1, by omega⟩ ^ k - 1 := by delta undirectedCycleGen; rfl

/-- The `k` generating polynomials (`(27)` in `ejc.tex:622-627`) of the directed cycle encoding for
`0 < k` in `MvPolynomial (Fin k) K`. -/
noncomputable def directedCycleGen {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] (ω : K)
    (i : Fin k) : MvPolynomial (Fin k) K :=
  if i.val < k - 1 then
    X ⟨k - 2 - i.val, by omega⟩ - C (ω ^ (k - 1 - i.val)) * X ⟨k - 1, Nat.sub_lt hk one_pos⟩
  else X ⟨k - 1, Nat.sub_lt hk one_pos⟩ ^ k - 1

lemma directedCycleGen_def {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] (ω : K) (i : Fin k) :
    directedCycleGen hk ω i = if i.val < k - 1 then
      X ⟨k - 2 - i.val, by omega⟩ - C (ω ^ (k - 1 - i.val)) * X ⟨k - 1, Nat.sub_lt hk one_pos⟩
    else X ⟨k - 1, Nat.sub_lt hk one_pos⟩ ^ k - 1 := by delta directedCycleGen; rfl

/-- Doubly covered cycle ideal `H_{G, C} ⊆ K[Fin k]` (`(26)`). -/
noncomputable def undirectedCycleIdealFin {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (ω : K) : Ideal (MvPolynomial (Fin k) K) := Ideal.span (Set.range (undirectedCycleGen hk ω))

lemma undirectedCycleIdealFin_def {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] (ω : K) :
    undirectedCycleIdealFin hk ω = Ideal.span (Set.range (undirectedCycleGen hk ω)) := by
  delta undirectedCycleIdealFin; rfl

/-- Directed cycle ideal `H_{G, C} ⊆ K[Fin k]` (`(27)`). -/
noncomputable def directedCycleIdealFin {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (ω : K) : Ideal (MvPolynomial (Fin k) K) := Ideal.span (Set.range (directedCycleGen hk ω))

lemma directedCycleIdealFin_def {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] (ω : K) :
    directedCycleIdealFin hk ω = Ideal.span (Set.range (directedCycleGen hk ω)) := by
  delta directedCycleIdealFin; rfl

/-- Doubly covered cycle ideal `H_{G, C} ⊆ K[V]` along `v : Fin k ↪ V`. -/
noncomputable def undirectedCycleIdeal {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (v : Fin k ↪ V) (ω : K) : Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range fun i ↦ rename v (undirectedCycleGen hk ω i))

lemma undirectedCycleIdeal_def {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (v : Fin k ↪ V) (ω : K) :
    undirectedCycleIdeal hk v ω =
      Ideal.span (Set.range fun i ↦ rename v (undirectedCycleGen hk ω i)) := by
  delta undirectedCycleIdeal; rfl

/-- Directed cycle ideal `H_{G, C} ⊆ K[V]` along `v : Fin k ↪ V`. -/
noncomputable def directedCycleIdeal {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (v : Fin k ↪ V) (ω : K) : Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range fun i ↦ rename v (directedCycleGen hk ω i))

lemma directedCycleIdeal_def {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (v : Fin k ↪ V) (ω : K) :
    directedCycleIdeal hk v ω =
      Ideal.span (Set.range fun i ↦ rename v (directedCycleGen hk ω i)) := by
  delta directedCycleIdeal; rfl

/-- Transport `undirectedCycleIdeal` from `Fin k` via `rename v`. -/
lemma undirectedCycleIdeal_eq_map_rename {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (v : Fin k ↪ V) (ω : K) :
    undirectedCycleIdeal hk v ω =
      (undirectedCycleIdealFin hk ω).map (rename (R := K) v).toRingHom := by
  rw [undirectedCycleIdeal_def, undirectedCycleIdealFin_def, Ideal.map_span, ← Set.range_comp]; rfl

/-- Transport `directedCycleIdeal` from `Fin k` via `rename v`. -/
lemma directedCycleIdeal_eq_map_rename {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (v : Fin k ↪ V) (ω : K) :
    directedCycleIdeal hk v ω =
      (directedCycleIdealFin hk ω).map (rename (R := K) v).toRingHom := by
  rw [directedCycleIdeal_def, directedCycleIdealFin_def, Ideal.map_span, ← Set.range_comp]; rfl

end CycleIdeals

/-! ### 2. Gröbner Basis and Reduced Gröbner Basis (`cycleGB`) -/

section CycleGroebner

/-- Leading monomial degree and monicity are preserved when adding a strictly smaller-degree
tail supported on `S`. -/
lemma degree_add_eq_of_support_subset {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {p q : MvPolynomial σ K} {d : σ →₀ ℕ} {S : Finset (σ →₀ ℕ)} (hp : m.degree p = d)
    (hqS : q.support ⊆ S) (hlt : ∀ α ∈ S, α ≺[m] d) :
    m.degree (p + q) = d ∧ (m.Monic p → m.Monic (p + q)) := by
  classical
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨by simpa using hp, fun hmon ↦ by simpa using hmon⟩
  · have hlt' : m.degree q ≺[m] m.degree p := hp ▸ hlt _ (hqS (m.degree_mem_support hq0))
    exact ⟨(m.degree_add_of_lt hlt').trans hp, fun hmon ↦ hmon.add_of_lt hlt'⟩

private lemma support_C_mul_X_subset {σ K : Type*} [Field K] (c : K) (a : σ) :
    (C c * X a : MvPolynomial σ K).support ⊆ {Finsupp.single a 1} := by
  rw [X, C_mul_monomial, mul_one]; exact support_monomial_subset

/-- The support of `-1 : MvPolynomial σ K` is contained in `{0}`. -/
lemma support_neg_one_subset {σ K : Type*} [Field K] :
    (-1 : MvPolynomial σ K).support ⊆ {0} := by
  rw [← C_1, ← map_neg C, C_apply]; exact support_monomial_subset

/-- Monomial order degree of `X a ^ n`. -/
lemma degree_pow_X {σ K : Type*} [Field K] (m : MonomialOrder σ) (a : σ) (n : ℕ) :
    m.degree (X a ^ n : MvPolynomial σ K) = Finsupp.single a n := by
  rw [m.degree_pow, m.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma diag_X_pow_sub_one_spec {σ K : Type*} [Field K] (m : MonomialOrder σ) (b : σ)
    {n : ℕ} (hn : 0 < n) (E : σ → ℕ) (hE : ∀ s, 0 < E s) (hEb : E b = n) :
    m.degree (X b ^ n - 1 : MvPolynomial σ K) = Finsupp.single b (E b) ∧
      m.Monic (X b ^ n - 1 : MvPolynomial σ K) ∧
      (∀ c ∈ (X b ^ n - 1 : MvPolynomial σ K).support, ∀ j ≠ b, c j < E j) := by
  classical
  rw [sub_eq_add_neg]
  obtain ⟨hdeg, hmon⟩ := degree_add_eq_of_support_subset (degree_pow_X m b n)
      (support_neg_one_subset (σ := σ) (K := K)) fun α hα ↦ by
    rw [Finset.mem_singleton.mp hα]
    exact lt_of_le_of_ne (by simp) (m.toSyn.injective.ne (Finsupp.single_ne_zero.mpr hn.ne').symm)
  refine ⟨hEb ▸ hdeg, hmon m.monic_X.pow, fun c hc j hj ↦ ?_⟩
  rcases Finset.mem_union.mp (support_add hc) with h | h
  · rw [X_pow_eq_monomial] at h
    rw [Finset.mem_singleton.mp (support_monomial_subset h), Finsupp.single_eq_of_ne hj]; exact hE j
  · rw [Finset.mem_singleton.mp (support_neg_one_subset h), Finsupp.coe_zero, Pi.zero_apply]
    exact hE j

private lemma isReducedGB_and_std_of_diagonal {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (g : σ → MvPolynomial σ K) (e : σ ≃ σ) (d : σ → ℕ) (hd : ∀ s, 0 < d s)
    (hdeg : ∀ i, m.degree (g i) = Finsupp.single (e i) (d (e i))) (hmon : ∀ i, m.Monic (g i))
    (hsub : ∀ i, ∀ c ∈ (g i).support, ∀ j ≠ e i, c j < d j) :
    m.IsGroebnerBasis (Set.range g) (Ideal.span (Set.range g)) ∧
      m.IsReducedGroebnerBasis (Set.range g) (Ideal.span (Set.range g)) ∧
      (∀ α : σ →₀ ℕ, α ∈ m.standardMonomials (Ideal.span (Set.range g)) ↔ ∀ j, α j < d j) := by
  have hgb : m.IsGroebnerBasis (Set.range g) (Ideal.span (Set.range g)) := by
    refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rw [hdeg i, hdeg j, Finsupp.support_single _ (hd _).ne',
      Finsupp.support_single _ (hd _).ne', Finset.disjoint_singleton]
    exact e.injective.ne fun h ↦ hne (congrArg g h)
  have hred : m.IsReducedGroebnerBasis (Set.range g) (Ideal.span (Set.range g)) := by
    refine ⟨hgb, fun _ ⟨i, hi⟩ ↦ hi ▸ (hmon i).ne_zero, fun _ ⟨i, hi⟩ ↦ hi ▸ hmon i, ?_⟩
    rintro _ ⟨i, rfl⟩ c hc _ ⟨j, rfl⟩ hne hle
    have h1 := hle (e j); rw [hdeg j, Finsupp.single_eq_same] at h1
    exact (hsub i c hc (e j) (e.injective.ne fun h ↦ hne (congrArg g h))).not_ge h1
  refine ⟨hgb, hred, fun α ↦ ?_⟩; rw [hgb.mem_standardMonomials_iff]
  refine ⟨fun h j ↦ by_contra fun hge ↦ h (g (e.symm j)) ⟨e.symm j, rfl⟩ (hmon _).ne_zero ?_,
    fun hlt _ ⟨i, hi⟩ _ hle ↦ ?_⟩
  · rw [hdeg, e.apply_symm_apply]; intro s; by_cases hs : s = j
    · subst hs; simp; omega
    · simp [hs]
  · subst hi; have h1 := hle (e i); rw [hdeg i, Finsupp.single_eq_same] at h1
    exact (hlt (e i)).not_ge h1

private def uExp (k : ℕ) (j : Fin k) : ℕ :=
  if j.val < k - 2 then 1 else if j.val = k - 2 then 2 else k

private lemma uExp_pos {k : ℕ} (hk : 2 < k) (j : Fin k) : 0 < uExp k j := by
  unfold uExp; split_ifs <;> omega

private lemma lt_uExp_ab {k : ℕ} (hk : 2 < k) {c : Fin k →₀ ℕ}
    (hc : c = Finsupp.single ⟨k - 2, by omega⟩ 1 ∨ c = Finsupp.single ⟨k - 1, by omega⟩ 1 ∨
      c = Finsupp.single ⟨k - 2, by omega⟩ 1 + Finsupp.single ⟨k - 1, by omega⟩ 1 ∨
      c = Finsupp.single ⟨k - 1, by omega⟩ 2) (j : Fin k) : c j < uExp k j := by
  by_cases hja : j = ⟨k - 2, by omega⟩
  · subst hja; simp only [uExp, show ¬ k - 2 < k - 2 by omega, ↓reduceIte]
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [Finsupp.single_eq_of_ne, Fin.ext_iff, show k - 2 ≠ k - 1 by omega]
  · by_cases hjb : j = ⟨k - 1, by omega⟩
    · subst hjb
      simp only [uExp, show ¬ k - 1 < k - 2 by omega, show k - 1 ≠ k - 2 by omega, ↓reduceIte]
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [Finsupp.single_eq_of_ne, Fin.ext_iff, show k - 1 ≠ k - 2 by omega] <;> omega
    · rcases hc with rfl | rfl | rfl | rfl <;>
        simp [Finsupp.single_eq_of_ne hja, Finsupp.single_eq_of_ne hjb, uExp_pos hk]

private lemma undirected_diag_spec {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] (ω : K)
    {m : MonomialOrder (Fin k)}
    (hm : ∀ i j : Fin k, i < j → Finsupp.single j 1 ≺[m] Finsupp.single i 1) (i : Fin k) :
    m.degree (undirectedCycleGen hk ω i) = Finsupp.single i (uExp k i) ∧
      m.Monic (undirectedCycleGen hk ω i) ∧
      (∀ c ∈ (undirectedCycleGen hk ω i).support, ∀ j ≠ i, c j < uExp k j) := by
  classical
  let a : Fin k := ⟨k - 2, by omega⟩; let b : Fin k := ⟨k - 1, by omega⟩
  by_cases hi1 : i.val < k - 2
  · let q := C ((ω ^ ((i.val : ℤ) + 3) - ω ^ (1 - (i.val : ℤ))) / (ω ^ 3 - ω)) * X a +
      C ((ω ^ (-(i.val : ℤ)) - ω ^ ((i.val : ℤ) + 4)) / (ω ^ 3 - ω)) * X b
    have heq : undirectedCycleGen hk ω i = X i + q := by
      simp [undirectedCycleGen_def, hi1, q, a, b, add_assoc]
    have hqS : q.support ⊆ {Finsupp.single a 1, Finsupp.single b 1} := fun α hα ↦ by
      rcases Finset.mem_union.mp (support_add hα) with h | h <;>
        simp [Finset.mem_singleton.mp (support_C_mul_X_subset _ _ h)]
    obtain ⟨hdeg, hmon⟩ := degree_add_eq_of_support_subset (m.degree_X (s := i)) hqS fun α hα ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl <;> exact hm i _ (Fin.mk_lt_mk.mpr (by omega))
    refine ⟨by simp [heq, uExp, hi1, hdeg], heq ▸ hmon m.monic_X, fun c hc j hj ↦ ?_⟩
    rw [heq] at hc; rcases Finset.mem_union.mp (support_add hc) with h | h
    · rw [support_X] at h; rw [Finset.mem_singleton.mp h, Finsupp.single_eq_of_ne hj]
      exact uExp_pos hk j
    · have hc' := hqS h; simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      exact lt_uExp_ab hk (hc'.elim Or.inl (fun hh ↦ Or.inr (Or.inl hh))) j
  · by_cases hi2 : i.val = k - 2
    · have hi_eq : i = a := Fin.ext hi2
      let q : MvPolynomial (Fin k) K := C (-(ω + ω⁻¹)) * (X a * X b) + C (ω * ω⁻¹) * X b ^ 2
      have heq : undirectedCycleGen hk ω i = X a ^ 2 + q := by
        rw [hi_eq]; simp only [undirectedCycleGen_def, show a.val = k - 2 from rfl,
          show ¬ k - 2 < k - 2 by omega, ↓reduceIte, map_neg, map_add, map_mul, q]; ring
      have hqS : q.support ⊆ {Finsupp.single a 1 + Finsupp.single b 1, Finsupp.single b 2} := by
        intro α hα; rcases Finset.mem_union.mp (support_add hα) with h | h
        · rw [X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one] at h
          simp [Finset.mem_singleton.mp (support_monomial_subset h)]
        · rw [X_pow_eq_monomial, C_mul_monomial, mul_one] at h
          simp [Finset.mem_singleton.mp (support_monomial_subset h)]
      have hba := hm a b (Fin.mk_lt_mk.mpr (by omega))
      have hlt1 : Finsupp.single a 1 + Finsupp.single b 1 ≺[m] Finsupp.single a 2 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add, m.toSyn.map_add, m.toSyn.map_add]
        exact add_lt_add_right hba _
      have hlt2 : Finsupp.single b 2 ≺[m] Finsupp.single a 1 + Finsupp.single b 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add, m.toSyn.map_add, m.toSyn.map_add]
        exact add_lt_add_left hba _
      obtain ⟨hdeg, hmon⟩ := degree_add_eq_of_support_subset (degree_pow_X m a 2) hqS
          fun α hα ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hα
        rcases hα with rfl | rfl <;> [exact hlt1; exact hlt2.trans hlt1]
      refine ⟨by rw [heq, hdeg, hi_eq]; simp [uExp, show a.val = k - 2 from rfl],
        heq ▸ hmon (m.monic_X.pow), fun c hc j hj ↦ ?_⟩
      rw [heq] at hc; rcases Finset.mem_union.mp (support_add hc) with h | h
      · rw [X_pow_eq_monomial] at h
        rw [Finset.mem_singleton.mp (support_monomial_subset h),
          Finsupp.single_eq_of_ne (hi_eq ▸ hj)]; exact uExp_pos hk j
      · have hc' := hqS h; simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        exact lt_uExp_ab hk (Or.inr (Or.inr hc')) j
    · have hi_eq : i = b := Fin.ext (by dsimp [b]; have := i.isLt; omega)
      have heq : undirectedCycleGen hk ω i = X b ^ k - 1 := by
        rw [hi_eq]; simp [undirectedCycleGen_def, show b.val = k - 1 from rfl,
          show ¬ k - 1 < k - 2 by omega, show k - 1 ≠ k - 2 by omega]; rfl
      rw [heq, hi_eq]; exact diag_X_pow_sub_one_spec m b (by omega) (uExp k) (uExp_pos hk)
        (by simp [uExp, show b.val = k - 1 from rfl, show ¬ k - 1 < k - 2 by omega,
          show k - 1 ≠ k - 2 by omega])

private def dVarEquiv (k : ℕ) (hk : 0 < k) : Fin k ≃ Fin k where
  toFun i := if i.val < k - 1 then ⟨k - 2 - i.val, by omega⟩ else ⟨k - 1, Nat.sub_lt hk one_pos⟩
  invFun j := if j.val < k - 1 then ⟨k - 2 - j.val, by omega⟩ else ⟨k - 1, Nat.sub_lt hk one_pos⟩
  left_inv i := by ext; have := i.isLt; dsimp only; split_ifs <;> simp only at * <;> omega
  right_inv j := by ext; have := j.isLt; dsimp only; split_ifs <;> simp only at * <;> omega

private def dExp (k : ℕ) (j : Fin k) : ℕ := if j.val < k - 1 then 1 else k

private lemma dExp_pos {k : ℕ} (hk : 0 < k) (j : Fin k) : 0 < dExp k j := by
  unfold dExp; split_ifs <;> omega

private lemma directed_diag_spec {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] (ω : K)
    {m : MonomialOrder (Fin k)}
    (hm : ∀ i j : Fin k, i < j → Finsupp.single j 1 ≺[m] Finsupp.single i 1) (i : Fin k) :
    m.degree (directedCycleGen hk ω i) =
        Finsupp.single (dVarEquiv k hk i) (dExp k (dVarEquiv k hk i)) ∧
      m.Monic (directedCycleGen hk ω i) ∧
      (∀ c ∈ (directedCycleGen hk ω i).support, ∀ j ≠ dVarEquiv k hk i, c j < dExp k j) := by
  classical
  let b : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  by_cases hi : i.val < k - 1
  · let a : Fin k := ⟨k - 2 - i.val, by omega⟩
    have ha : dVarEquiv k hk i = a := by dsimp [dVarEquiv]; split_ifs; rfl
    have heq : directedCycleGen hk ω i = X a + C (-(ω ^ (k - 1 - i.val))) * X b := by
      simp [directedCycleGen_def, hi, sub_eq_add_neg, a, b]
    have hqS : (C (-(ω ^ (k - 1 - i.val))) * X b : MvPolynomial (Fin k) K).support ⊆
        {Finsupp.single b 1} := support_C_mul_X_subset _ b
    obtain ⟨hdeg, hmon⟩ := degree_add_eq_of_support_subset (m.degree_X (s := a)) hqS fun α hα ↦ by
      rw [Finset.mem_singleton.mp hα]; exact hm a b (Fin.mk_lt_mk.mpr (by omega))
    refine ⟨by rw [heq, hdeg, ha]; simp [dExp, a, show k - 2 - i.val < k - 1 by omega],
      heq ▸ hmon m.monic_X, fun c hc j hj ↦ ?_⟩
    rw [heq] at hc; rcases Finset.mem_union.mp (support_add hc) with h | h
    · rw [support_X] at h; rw [Finset.mem_singleton.mp h, Finsupp.single_eq_of_ne (ha ▸ hj)]
      exact dExp_pos hk j
    · rw [Finset.mem_singleton.mp (hqS h)]; by_cases hjb : j = b
      · subst hjb; simp [dExp, show b.val = k - 1 from rfl]; omega
      · rw [Finsupp.single_eq_of_ne hjb]; exact dExp_pos hk j
  · have hb : dVarEquiv k hk i = b := by simp [dVarEquiv, hi, b]
    have heq : directedCycleGen hk ω i = X b ^ k - 1 := by simp [directedCycleGen_def, hi, b]
    rw [heq, hb]; exact diag_X_pow_sub_one_spec m b hk (dExp k) (dExp_pos hk)
      (by simp [dExp, show b.val = k - 1 from rfl])

/-- **Lemma `cycleGB` (reduced Gröbner basis, undirected)**: `(26)` is the reduced Gröbner basis
for `undirectedCycleIdealFin hk ω` for any monomial order with `X (k - 1) ≺ ... ≺ X 0`. -/
theorem isReducedGroebnerBasis_undirectedCycleIdealFin {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (ω : K) {m : MonomialOrder (Fin k)}
    (hm : ∀ i j : Fin k, i < j → Finsupp.single j 1 ≺[m] Finsupp.single i 1) :
    m.IsReducedGroebnerBasis (Set.range (undirectedCycleGen hk ω))
      (undirectedCycleIdealFin hk ω) := by
  rw [undirectedCycleIdealFin_def]
  exact (isReducedGB_and_std_of_diagonal _ (Equiv.refl _) (uExp k) (uExp_pos hk)
    (fun i ↦ (undirected_diag_spec hk ω hm i).1) (fun i ↦ (undirected_diag_spec hk ω hm i).2.1)
    (fun i ↦ (undirected_diag_spec hk ω hm i).2.2)).2.1

/-- **Lemma `cycleGB` (reduced Gröbner basis, directed)**: `(27)` is the reduced Gröbner basis for
`directedCycleIdealFin hk ω` for any monomial order with `X (k - 1) ≺ ... ≺ X 0`. -/
theorem isReducedGroebnerBasis_directedCycleIdealFin {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (ω : K) {m : MonomialOrder (Fin k)}
    (hm : ∀ i j : Fin k, i < j → Finsupp.single j 1 ≺[m] Finsupp.single i 1) :
    m.IsReducedGroebnerBasis (Set.range (directedCycleGen hk ω)) (directedCycleIdealFin hk ω) := by
  rw [directedCycleIdealFin_def]
  exact (isReducedGB_and_std_of_diagonal _ (dVarEquiv k hk) (dExp k) (dExp_pos hk)
    (fun i ↦ (directed_diag_spec hk ω hm i).1) (fun i ↦ (directed_diag_spec hk ω hm i).2.1)
    (fun i ↦ (directed_diag_spec hk ω hm i).2.2)).2.1

/-- Specialization of `isReducedGroebnerBasis_undirectedCycleIdealFin` to `degRevLex`. -/
theorem isReducedGroebnerBasis_undirectedCycleIdealFin_degRevLex {k : ℕ} (hk : 2 < k)
    {K : Type*} [Field K] (ω : K) :
    (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin k)).IsReducedGroebnerBasis
      (Set.range (undirectedCycleGen hk ω)) (undirectedCycleIdealFin hk ω) :=
  isReducedGroebnerBasis_undirectedCycleIdealFin hk ω fun _ _ hij ↦
    TauCeti.MonomialOrder.degRevLex_single_lt_iff.mpr hij

/-- Specialization of `isReducedGroebnerBasis_directedCycleIdealFin` to `degRevLex`. -/
theorem isReducedGroebnerBasis_directedCycleIdealFin_degRevLex {k : ℕ} (hk : 0 < k)
    {K : Type*} [Field K] (ω : K) :
    (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin k)).IsReducedGroebnerBasis
      (Set.range (directedCycleGen hk ω)) (directedCycleIdealFin hk ω) :=
  isReducedGroebnerBasis_directedCycleIdealFin hk ω fun _ _ hij ↦
    TauCeti.MonomialOrder.degRevLex_single_lt_iff.mpr hij

end CycleGroebner

/-! ### 3. Affine Hilbert Series Corollary -/

section AffineHilbertSeries

/-- Degree-`d` subspace of the affine quotient `K[σ] ⧸ I` (Cox--Little--O'Shea, Ch. 9, §3). -/
noncomputable def affineFiltration {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (d : ℕ) : Submodule K (MvPolynomial σ K ⧸ I) :=
  (restrictTotalDegree σ K d).map (Ideal.Quotient.mkₐ K I).toLinearMap

lemma affineFiltration_def {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    affineFiltration I d =
      (restrictTotalDegree σ K d).map (Ideal.Quotient.mkₐ K I).toLinearMap := by
  delta affineFiltration; rfl

/-- First differences of the affine Hilbert function: `dim_d = HF^a(d) - HF^a(d - 1)`. -/
noncomputable def affineGradedDim {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (d : ℕ) : ℕ :=
  if d = 0 then Module.finrank K (affineFiltration I 0)
  else Module.finrank K (affineFiltration I d) - Module.finrank K (affineFiltration I (d - 1))

lemma affineGradedDim_def {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    affineGradedDim I d = if d = 0 then Module.finrank K (affineFiltration I 0)
      else Module.finrank K (affineFiltration I d) -
        Module.finrank K (affineFiltration I (d - 1)) := by delta affineGradedDim; rfl

/-- Affine Hilbert series `∑ d, (HF^a(d) - HF^a(d - 1)) * X^d` in `PowerSeries ℤ`. -/
noncomputable def affineHilbertSeries {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ (affineGradedDim I d : ℤ)

lemma affineHilbertSeries_def {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    affineHilbertSeries I = PowerSeries.mk fun d ↦ (affineGradedDim I d : ℤ) := by
  delta affineHilbertSeries; rfl

private lemma finite_degree_le_set {σ : Type*} [Finite σ] (d : ℕ) :
    ({α : σ →₀ ℕ | α.degree ≤ d}).Finite := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [show {α : σ →₀ ℕ | α.degree ≤ d} =
      ↑((Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)) from by
    ext α; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]]
  exact Finset.finite_toSet _

/-- **Cox--Little--O'Shea (Ch. 9, §3)**: for any degree-compatible monomial order `m`, the affine
Hilbert function equals the number of standard monomials of `I` of total degree `≤ d`. -/
theorem finrank_affineFiltration_eq_natCard {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Module.finrank K (affineFiltration I d) =
      Nat.card ↥{α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ d} := by
  classical
  let S : Set (σ →₀ ℕ) := {α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ d}
  let W : Submodule K (MvPolynomial σ K) := restrictSupport K S
  have : Finite S := Set.Finite.to_subtype ((finite_degree_le_set d).subset fun _ h ↦ h.2)
  have hsub_deg : ∀ r ∈ W, r ∈ restrictTotalDegree σ K d := fun r hr ↦ by
    rw [restrictTotalDegree_eq_restrictSupport]
    exact (mem_restrictSupport_iff K).mpr fun α hα ↦ ((mem_restrictSupport_iff K).mp hr hα).2
  let φ : W →ₗ[K] affineFiltration I d :=
    { toFun := fun r ↦ ⟨Ideal.Quotient.mk I r.1, ⟨r.1, hsub_deg r.1 r.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun c r ↦ Subtype.ext (map_smul (Ideal.Quotient.mkₐ K I) c r.1) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun r₁ r₂ heq ↦ Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp
        (m.disjoint_restrictSupport_standardMonomials (R := K) (I := I)) _ ?_
        (Ideal.Quotient.eq.mp (congrArg Subtype.val heq)))), fun ⟨_, f, hf, rfl⟩ ↦ ?_⟩
    · exact (mem_restrictSupport_iff K).mpr fun α hα ↦
        (Finset.mem_union.mp (support_sub _ _ _ hα)).elim
          (fun h ↦ ((mem_restrictSupport_iff K).mp r₁.2 h).1)
          (fun h ↦ ((mem_restrictSupport_iff K).mp r₂.2 h).1)
    · obtain ⟨r, hrstd, hrdeg, hfr⟩ := hm.exists_mem_restrictSupport_totalDegree_le I f
      have hrW : r ∈ W := (mem_restrictSupport_iff K).mpr fun α hα ↦
        ⟨(mem_restrictSupport_iff K).mp hrstd hα,
         (Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum fun _ k ↦ k) hα).trans
           (hrdeg.trans ((mem_restrictTotalDegree σ d f).mp hf))⟩
      exact ⟨⟨r, hrW⟩, Subtype.ext (Ideal.Quotient.eq.mpr ((neg_sub f r) ▸ I.neg_mem hfr))⟩
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K S)

/-- Affine Hilbert function invariance under passing to a degree-compatible initial ideal. -/
theorem finrank_affineFiltration_initialIdeal_eq {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Module.finrank K (affineFiltration I d) =
      Module.finrank K (affineFiltration (m.initialIdeal I) d) := by
  rw [finrank_affineFiltration_eq_natCard hm I d,
    finrank_affineFiltration_eq_natCard hm (m.initialIdeal I) d, m.standardMonomials_initialIdeal]

/-- Degree-`d` graded Hilbert coefficient equals the number of degree-`d` standard monomials. -/
theorem affineGradedDim_eq_natCard {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    affineGradedDim I d =
      Nat.card ↥{α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree = d} := by
  rw [affineGradedDim_def]; cases d with
  | zero =>
    simp only [↓reduceIte, finrank_affineFiltration_eq_natCard hm I 0]; congr 2; ext α; simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      finrank_affineFiltration_eq_natCard hm I]
    let A := {α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ n}
    let B := {α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree = n + 1}
    let C := {α : σ →₀ ℕ | α ∈ m.standardMonomials I ∧ α.degree ≤ n + 1}
    have : Finite A := Set.Finite.to_subtype ((finite_degree_le_set n).subset fun _ h ↦ h.2)
    have : Finite B :=
      Set.Finite.to_subtype ((finite_degree_le_set (n + 1)).subset fun _ h ↦ h.2.le)
    let e : A ⊕ B ≃ C :=
      { toFun := Sum.elim (fun a ↦ ⟨a.1, a.2.1, Nat.le_succ_of_le a.2.2⟩)
          (fun b ↦ ⟨b.1, b.2.1, b.2.2.le⟩)
        invFun := fun c ↦ if h : c.1.degree ≤ n then Sum.inl ⟨c.1, c.2.1, h⟩
          else Sum.inr ⟨c.1, c.2.1, by have := c.2.2; omega⟩
        left_inv := by
          rintro (a | b); · simp [a.2.2]
          · simp [show ¬ b.1.degree ≤ n by have := b.2.2; omega]
        right_inv := fun c ↦ by dsimp only; split_ifs <;> rfl }
    have hcard := Nat.card_congr e; rw [Nat.card_sum] at hcard
    change Nat.card C - Nat.card A = Nat.card B; omega

/-- Exponent vector `Finsupp.single (k - 1) b` of a standard monomial of
`directedCycleIdealFin hk ω`. -/
noncomputable def dMon {k : ℕ} (hk : 0 < k) (b : Fin k) : Fin k →₀ ℕ :=
  Finsupp.single ⟨k - 1, Nat.sub_lt hk one_pos⟩ b.val

/-- Definitional unfolding of `dMon`. -/
lemma dMon_def {k : ℕ} (hk : 0 < k) (b : Fin k) :
    dMon hk b = Finsupp.single ⟨k - 1, Nat.sub_lt hk one_pos⟩ b.val := by
  delta dMon; rfl

/-- Injectivity of `dMon hk`. -/
lemma dMon_inj {k : ℕ} (hk : 0 < k) : Function.Injective (dMon hk) := fun _ _ h ↦
  Fin.ext (by simpa [dMon] using congrArg (fun α : Fin k →₀ ℕ ↦ α ⟨k - 1, Nat.sub_lt hk one_pos⟩) h)

/-- The `degLex` standard monomials of `directedCycleIdealFin hk ω` are the range of `dMon hk`.
-/
lemma standardMonomials_directedCycleIdealFin_eq {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (ω : K) :
    (MonomialOrder.degLex : MonomialOrder (Fin k)).standardMonomials
        (directedCycleIdealFin hk ω) = Set.range (dMon hk) := by
  rw [directedCycleIdealFin_def]
  have hs := fun i ↦ directed_diag_spec hk ω
    (fun _ _ hij ↦ MonomialOrder.degLex_single_lt_iff.mpr hij) i
  have hmem := (isReducedGB_and_std_of_diagonal (directedCycleGen hk ω) (dVarEquiv k hk) (dExp k)
    (dExp_pos hk) (fun i ↦ (hs i).1) (fun i ↦ (hs i).2.1) (fun i ↦ (hs i).2.2)).2.2
  ext α; rw [hmem]; constructor
  · intro h; refine ⟨⟨α ⟨k - 1, Nat.sub_lt hk one_pos⟩,
      by simpa [dExp] using h ⟨k - 1, Nat.sub_lt hk one_pos⟩⟩, Finsupp.ext fun j ↦ ?_⟩
    by_cases hj : j = ⟨k - 1, Nat.sub_lt hk one_pos⟩
    · subst hj; simp [dMon]
    · have hlt : j.val < k - 1 := by
        have := j.isLt; have : j.val ≠ k - 1 := fun hh ↦ hj (Fin.ext hh); omega
      have h0 : α j = 0 := by
        suffices α j < 1 by omega
        simpa only [dExp, hlt, ↓reduceIte] using h j
      rw [dMon, Finsupp.single_eq_of_ne hj, h0]
  · rintro ⟨b, rfl⟩ j; unfold dMon dExp; by_cases hj : j = ⟨k - 1, Nat.sub_lt hk one_pos⟩
    · subst hj; simp [b.isLt]
    · rw [Finsupp.single_eq_of_ne hj]; split_ifs <;> [exact one_pos; exact hk]

/-- Exponent vector of a standard monomial of `undirectedCycleIdealFin hk ω`. -/
noncomputable def uMon {k : ℕ} (hk : 2 < k) (p : Fin 2 × Fin k) : Fin k →₀ ℕ :=
  Finsupp.single ⟨k - 2, by omega⟩ p.1.val + Finsupp.single ⟨k - 1, by omega⟩ p.2.val

/-- Definitional unfolding of `uMon`. -/
lemma uMon_def {k : ℕ} (hk : 2 < k) (p : Fin 2 × Fin k) :
    uMon hk p =
      Finsupp.single ⟨k - 2, by omega⟩ p.1.val + Finsupp.single ⟨k - 1, by omega⟩ p.2.val := by
  delta uMon; rfl

/-- Injectivity of `uMon hk`. -/
lemma uMon_inj {k : ℕ} (hk : 2 < k) : Function.Injective (uMon hk) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (fun α : Fin k →₀ ℕ ↦ α ⟨k - 2, by omega⟩) h
  have h2 := congrArg (fun α : Fin k →₀ ℕ ↦ α ⟨k - 1, by omega⟩) h
  simp only [uMon, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff,
    show k - 2 ≠ k - 1 by omega, show k - 1 ≠ k - 2 by omega, ↓reduceIte, add_zero, zero_add]
    at h1 h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The `degLex` standard monomials of `undirectedCycleIdealFin hk ω` are the range of `uMon hk`.
-/
lemma standardMonomials_undirectedCycleIdealFin_eq {k : ℕ} (hk : 2 < k) {K : Type*}
    [Field K] (ω : K) :
    (MonomialOrder.degLex : MonomialOrder (Fin k)).standardMonomials
        (undirectedCycleIdealFin hk ω) = Set.range (uMon hk) := by
  rw [undirectedCycleIdealFin_def]
  have hs := fun i ↦ undirected_diag_spec hk ω
    (fun _ _ hij ↦ MonomialOrder.degLex_single_lt_iff.mpr hij) i
  have hmem := (isReducedGB_and_std_of_diagonal (undirectedCycleGen hk ω) (Equiv.refl _) (uExp k)
    (uExp_pos hk) (fun i ↦ (hs i).1) (fun i ↦ (hs i).2.1) (fun i ↦ (hs i).2.2)).2.2
  have hu_k1 : uExp k ⟨k - 1, by omega⟩ = k := by
    simp [uExp, show ¬ k - 1 < k - 2 by omega, show k - 1 ≠ k - 2 by omega]
  ext α; rw [hmem]; constructor
  · intro h
    refine ⟨(⟨α ⟨k - 2, by omega⟩, by simpa [uExp] using h ⟨k - 2, by omega⟩⟩,
      ⟨α ⟨k - 1, by omega⟩, hu_k1 ▸ h ⟨k - 1, by omega⟩⟩), Finsupp.ext fun j ↦ ?_⟩
    simp only [uMon, Finsupp.coe_add, Pi.add_apply]
    by_cases h1 : j = ⟨k - 2, by omega⟩
    · subst h1; simp [Finsupp.single_eq_of_ne, Fin.ext_iff, show k - 2 ≠ k - 1 by omega]
    · by_cases h2 : j = ⟨k - 1, by omega⟩
      · subst h2; simp [Finsupp.single_eq_of_ne, Fin.ext_iff, show k - 1 ≠ k - 2 by omega]
      · have hjlt : j.val < k - 2 := by
          have := j.isLt; have ha : j.val ≠ k - 2 := fun hh ↦ h1 (Fin.ext hh)
          have hb : j.val ≠ k - 1 := fun hh ↦ h2 (Fin.ext hh); omega
        have h0 : α j = 0 := by
          suffices α j < 1 by omega
          simpa only [uExp, hjlt, ↓reduceIte] using h j
        rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero, h0]
  · rintro ⟨p, rfl⟩ j; unfold uMon uExp
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff]
    split_ifs <;> omega

private lemma natCard_range_degree_eq {ι σ : Type*} [Fintype ι] (f : ι → (σ →₀ ℕ))
    (hf : Function.Injective f) (deg : ι → ℕ) (hdeg : ∀ x, (f x).degree = deg x) (d : ℕ) :
    Nat.card ↥{α : σ →₀ ℕ | α ∈ Set.range f ∧ α.degree = d} =
      (Finset.univ.filter fun x : ι ↦ deg x = d).card := by
  classical
  let F := Finset.univ.filter fun x : ι ↦ deg x = d
  have hset : {α : σ →₀ ℕ | α ∈ Set.range f ∧ α.degree = d} = ↑(F.image f) := by
    ext α; constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdeg x).symm.trans hx⟩, rfl⟩)
    · intro hα; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hα)
      exact ⟨⟨x, rfl⟩, (hdeg x).trans (Finset.mem_filter.mp hx).2⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf]

private lemma card_filter_fin_val_eq (k t : ℕ) :
    (Finset.univ.filter fun j : Fin k ↦ j.val = t).card = if t < k then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    exact ⟨⟨t, h⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl⟩, fun j hj ↦ Fin.ext (Finset.mem_filter.mp hj).2⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ hj ↦ h (hj ▸ j.isLt)

/-- Graded Hilbert coefficient of `directedCycleIdealFin hk ω`: `1` for `d < k`, `0` otherwise. -/
theorem affineGradedDim_directedCycleIdealFin {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] (ω : K)
    (d : ℕ) :
    affineGradedDim (directedCycleIdealFin hk ω) d = if d < k then 1 else 0 := by
  rw [affineGradedDim_eq_natCard MonomialOrder.isDegreeCompatible_degLex,
    standardMonomials_directedCycleIdealFin_eq,
    natCard_range_degree_eq _ (dMon_inj hk) Fin.val (fun b ↦ by simp [dMon, Finsupp.degree_eq_sum]),
    card_filter_fin_val_eq]

/-- Graded Hilbert coefficient of `undirectedCycleIdealFin hk ω`. -/
theorem affineGradedDim_undirectedCycleIdealFin {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (ω : K) (d : ℕ) :
    affineGradedDim (undirectedCycleIdealFin hk ω) d =
      (if d < k then 1 else 0) + (if 1 ≤ d ∧ d ≤ k then 1 else 0) := by
  rw [affineGradedDim_eq_natCard MonomialOrder.isDegreeCompatible_degLex,
    standardMonomials_undirectedCycleIdealFin_eq,
    natCard_range_degree_eq _ (uMon_inj hk) (fun p ↦ p.1.val + p.2.val)
      (fun p ↦ by simp [uMon, map_add, Finsupp.degree_eq_sum])]
  have hsplit : (Finset.univ.filter fun p : Fin 2 × Fin k ↦ p.1.val + p.2.val = d).card =
      (Finset.univ.filter fun j : Fin k ↦ j.val = d).card +
      (Finset.univ.filter fun j : Fin k ↦ 1 + j.val = d).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, zero_add]
  rw [hsplit, card_filter_fin_val_eq]; congr 1
  cases d with
  | zero => simp
  | succ m =>
    have heq : (Finset.univ.filter fun j : Fin k ↦ 1 + j.val = m + 1) =
        Finset.univ.filter fun j : Fin k ↦ j.val = m := by ext j; simp [Nat.add_comm 1]
    rw [heq, card_filter_fin_val_eq]; congr 1; apply propext; omega

/-- **Hilbert Series Corollary (directed, `ejc.tex:667-672`)**: `(1 - T) * H(T) = 1 - T^k`. -/
theorem affineHilbertSeries_directedCycleIdealFin {k : ℕ} (hk : 0 < k) {K : Type*} [Field K]
    (ω : K) :
    affineHilbertSeries (directedCycleIdealFin hk ω) * (1 - PowerSeries.X) =
      1 - PowerSeries.X ^ k := by
  ext n; rw [mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  cases n with
  | zero =>
    have h0 : PowerSeries.coeff 0 (affineHilbertSeries (directedCycleIdealFin hk ω) *
        PowerSeries.X) = 0 := by rw [PowerSeries.coeff_mul]; simp
    rw [h0, sub_zero, affineHilbertSeries_def, PowerSeries.coeff_mk,
      affineGradedDim_directedCycleIdealFin hk ω 0]; simp [hk, hk.ne'.symm]
  | succ m =>
    rw [PowerSeries.coeff_succ_mul_X, affineHilbertSeries_def, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, affineGradedDim_directedCycleIdealFin hk ω (m + 1),
      affineGradedDim_directedCycleIdealFin hk ω m]
    by_cases hm1 : m + 1 < k
    · simp [hm1, show m < k by omega, show m + 1 ≠ k by omega]
    · by_cases hmeq : m + 1 = k
      · simp [show m < k by omega, hmeq, hk.ne']
      · simp [hm1, show ¬ m < k by omega, hmeq]

/-- **Hilbert Series Corollary (undirected, `ejc.tex:667-672`)**:
`(1 - T)^2 * H(T) = (1 - T^2) * (1 - T^k)`. -/
theorem affineHilbertSeries_undirectedCycleIdealFin {k : ℕ} (hk : 2 < k) {K : Type*} [Field K]
    (ω : K) :
    affineHilbertSeries (undirectedCycleIdealFin hk ω) * (1 - PowerSeries.X) ^ 2 =
      (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ k) := by
  have hk0 : 0 < k := by omega
  have hrel : affineHilbertSeries (undirectedCycleIdealFin hk ω) =
      (1 + PowerSeries.X) * affineHilbertSeries (directedCycleIdealFin hk0 ω) := by
    ext n; rw [add_mul, one_mul, map_add, affineHilbertSeries_def, affineHilbertSeries_def,
      PowerSeries.coeff_mk, affineGradedDim_undirectedCycleIdealFin hk ω n]
    cases n with
    | zero =>
      have h0 : PowerSeries.coeff 0 (PowerSeries.X *
          PowerSeries.mk fun d ↦ (affineGradedDim (directedCycleIdealFin hk0 ω) d : ℤ)) = 0 := by
        rw [PowerSeries.coeff_mul]; simp
      rw [h0, add_zero, PowerSeries.coeff_mk, affineGradedDim_directedCycleIdealFin hk0 ω 0]
      simp [hk0]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        affineGradedDim_directedCycleIdealFin hk0 ω (m + 1),
        affineGradedDim_directedCycleIdealFin hk0 ω m]
      by_cases hm : m < k
      · simp [hm, show 1 ≤ m + 1 ∧ m + 1 ≤ k by omega]
      · simp [hm]
  rw [hrel]
  calc ((1 + PowerSeries.X) * affineHilbertSeries (directedCycleIdealFin hk0 ω)) *
        (1 - PowerSeries.X) ^ 2
      = ((1 + PowerSeries.X) * (1 - PowerSeries.X)) *
          (affineHilbertSeries (directedCycleIdealFin hk0 ω) * (1 - PowerSeries.X)) := by ring
    _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ k) := by
        rw [affineHilbertSeries_directedCycleIdealFin hk0 ω]; ring

end AffineHilbertSeries

end Papers.arxiv_1002_4435
