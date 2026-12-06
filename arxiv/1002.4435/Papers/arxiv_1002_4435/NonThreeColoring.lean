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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_1002_4435.Encodings

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Degree-1 3-Colorability Nullstellensatz System (Section 2)

Formalizes the degree-1 Nullstellensatz certificate system over `ZMod 2` and related `ZMod 2` /
monomial helpers from Section 2 of J. A. De Loera, C. Hillar, P. N. Malkin, and M. Omar,
*"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v1`):

1. **`ZMod 2` and monomial-degree helpers**:
   characteristic-2 identities (`zmod2_add_self`, `mvPoly_add_self`, `mvPoly_sub_eq_add`,
   `mvPoly_two_mul`, `mvPoly_neg_one_eq_one`), monomial total degree `mdeg`, arc exponents
   `arcMon`, and finite-sum characterization `mem_span_zmod2_iff_exists_finset_sum`.
2. **Degree-1 Nullstellensatz system (`threeColorSystemF2`, `HasDegOneNullstellensatzCert`)**:
   equivalence between `HasDegOneNullstellensatzCert G` and
   `1 ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G)` via coefficient elimination of `a_{ij}`
   and `b_{ij}`, soundness `not_colorable_of_hasDegOneCert` via `prop_encodings` over
   `AlgebraicClosure (ZMod 2)`, and subgraph monotonicity (`hasDegOneCert_of_hom`,
   `hasDegOneCert_of_copy`, `hasDegOneCert_of_isContained`, `hasDegOneCert_of_embedding`,
   `hasDegOneCert_of_le`).

The cycle-cover system `reducedCycleSystemH`, `HasCycleCoverParityCond`, and `lem_deg1equiv2`
are formalized in `Papers.arxiv_1002_4435.NonThreeColoringCycles`; the three-stage reduction
`lem_deg1equiv` and `thm_non3color` in `Papers.arxiv_1002_4435.NonThreeColoringReduction`;
polynomial-time recognition in `Papers.arxiv_1002_4435.NonThreeColoringComplexity`; and odd
wheel / Grötzsch graph applications in `Papers.arxiv_1002_4435.NonThreeColoringExamples`.

All declarations live in `namespace Papers.arxiv_1002_4435` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Source paper (`arXiv:1002.4435v1`, Section 2, lines 248–392): Definition of `F` and degree-1
  coefficient elimination.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial

/-! ### `ZMod 2` and Monomial-Degree Helpers -/

section Helpers

variable {V : Type*}

/-- Addition of an element with itself in `ZMod 2` vanishes. -/
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- Negation coincides with the identity on `ZMod 2`. -/
lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-- Addition of a polynomial over `ZMod 2` with itself vanishes. -/
lemma mvPoly_add_self (p : MvPolynomial V (ZMod 2)) : p + p = 0 := by
  ext m
  change p.coeff m + p.coeff m = 0
  exact zmod2_add_self _

/-- Negation coincides with the identity on `MvPolynomial V (ZMod 2)`. -/
lemma mvPoly_neg_eq (p : MvPolynomial V (ZMod 2)) : -p = p := by
  ext m
  change -(p.coeff m) = p.coeff m
  exact zmod2_neg_eq _

/-- Subtraction coincides with addition on `MvPolynomial V (ZMod 2)`. -/
lemma mvPoly_sub_eq_add (p q : MvPolynomial V (ZMod 2)) : p - q = p + q := by
  rw [sub_eq_add_neg, mvPoly_neg_eq]

/-- Multiplying a polynomial over `ZMod 2` by `2` gives `0`. -/
lemma mvPoly_two_mul (p : MvPolynomial V (ZMod 2)) : 2 * p = 0 := by
  rw [two_mul, mvPoly_add_self]

/-- `-1` equals `1` in `MvPolynomial V (ZMod 2)`. -/
lemma mvPoly_neg_one_eq_one : (-1 : MvPolynomial V (ZMod 2)) = 1 :=
  mvPoly_neg_eq 1

/-- Total degree of a monomial exponent `m : V →₀ ℕ`. -/
noncomputable def mdeg (m : V →₀ ℕ) : ℕ :=
  m.sum fun _ e ↦ e

/-- Definitional unfolding of `mdeg`. -/
lemma mdeg_def (m : V →₀ ℕ) : mdeg m = m.sum fun _ e ↦ e := by
  delta mdeg; rfl

/-- The total degree of the zero exponent `0` is `0`. -/
lemma mdeg_zero : mdeg (0 : V →₀ ℕ) = 0 := by
  simp [mdeg_def]

/-- The total degree of `Finsupp.single v k` is `k`. -/
lemma mdeg_single (v : V) (k : ℕ) : mdeg (Finsupp.single v k) = k := by
  classical
  simp [mdeg_def]

/-- Total degree is additive under addition of monomial exponents. -/
lemma mdeg_add (m₁ m₂ : V →₀ ℕ) : mdeg (m₁ + m₂) = mdeg m₁ + mdeg m₂ := by
  classical
  simpa [mdeg_def] using Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- A monomial exponent has total degree `0` if and only if it is `0`. -/
lemma mdeg_eq_zero_iff (m : V →₀ ℕ) : mdeg m = 0 ↔ m = 0 := by
  classical
  constructor
  · intro h
    ext v
    change m v = 0
    have hle : m v ≤ mdeg m := by
      by_cases hv : v ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
      · calc
          m v = 0 := Finsupp.notMem_support_iff.mp hv
          _ ≤ mdeg m := Nat.zero_le _
    omega
  · rintro rfl
    exact mdeg_zero

/-- Monomial exponent `Finsupp.single u 1 + Finsupp.single v 2` associated to `X u * X v ^ 2`. -/
noncomputable def arcMon (u v : V) : V →₀ ℕ :=
  Finsupp.single u 1 + Finsupp.single v 2

/-- Definitional unfolding of `arcMon`. -/
lemma arcMon_def (u v : V) : arcMon u v = Finsupp.single u 1 + Finsupp.single v 2 := by
  delta arcMon; rfl

/-- Every arc exponent `arcMon u v` is nonzero. -/
lemma arcMon_ne_zero (u v : V) : arcMon u v ≠ 0 := by
  intro h
  have hd : mdeg (arcMon u v) = 0 := by rw [h, mdeg_zero]
  rw [arcMon_def, mdeg_add, mdeg_single, mdeg_single] at hd
  omega

/-- For distinct `u ≠ v`, `arcMon u v` assigns exponent `1` to `u`. -/
lemma arcMon_apply_fst_of_ne {u v : V} (huv : u ≠ v) : arcMon u v u = 1 := by
  simp [arcMon_def, huv]

/-- For distinct `u ≠ v`, `arcMon u v` assigns exponent `2` to `v`. -/
lemma arcMon_apply_snd_of_ne {u v : V} (huv : u ≠ v) : arcMon u v v = 2 := by
  simp [arcMon_def, huv.symm]

/-- `arcMon u v` evaluates to `0` at any variable distinct from `u` and `v`. -/
lemma arcMon_apply_of_ne {u v w : V} (huw : u ≠ w) (hvw : v ≠ w) :
    arcMon u v w = 0 := by
  simp [arcMon_def, huw, hvw]

/-- Injectivity of `arcMon` on ordered pairs of distinct vertices. -/
lemma arcMon_inj_of_ne {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (heq : arcMon u₁ v₁ = arcMon u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hu := congrArg (fun f : V →₀ ℕ ↦ f u₁) heq
  rw [arcMon_apply_fst_of_ne h₁] at hu
  have hv := congrArg (fun f : V →₀ ℕ ↦ f v₁) heq
  rw [arcMon_apply_snd_of_ne h₁] at hv
  have hu_mem : u₁ = u₂ := by
    by_contra hne
    by_cases hv2 : v₂ = u₁
    · subst hv2
      rw [arcMon_apply_snd_of_ne h₂] at hu
      omega
    · rw [arcMon_apply_of_ne (Ne.symm hne) hv2] at hu
      omega
  have hv_mem : v₁ = v₂ := by
    by_contra hne
    by_cases hu2 : u₂ = v₁
    · subst hu2
      rw [arcMon_apply_fst_of_ne h₂] at hv
      omega
    · rw [arcMon_apply_of_ne hu2 (Ne.symm hne)] at hv
      omega
  exact ⟨hu_mem, hv_mem⟩

private lemma single_three_add_one_inj {i₁ j₁ i₂ j₂ : V}
    (h : Finsupp.single i₁ 3 + Finsupp.single j₁ 1 =
      Finsupp.single i₂ 3 + Finsupp.single j₂ 1) : i₁ = i₂ ∧ j₁ = j₂ := by
  classical
  by_cases h1 : i₁ = j₁
  · subst h1
    have hi : (Finsupp.single i₁ 3 + Finsupp.single i₁ 1 : V →₀ ℕ) i₁ = 4 := by simp
    rw [h] at hi
    by_cases h2 : i₂ = j₂
    · subst h2
      by_cases heq : i₁ = i₂
      · exact ⟨heq, heq⟩
      · simp [heq] at hi
    · have hle : (Finsupp.single i₂ 3 + Finsupp.single j₂ 1 : V →₀ ℕ) i₁ ≤ 3 := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs with ha hb <;> try omega
        exfalso
        exact h2 (ha.trans hb.symm)
      omega
  · have hi : (Finsupp.single i₁ 3 + Finsupp.single j₁ 1 : V →₀ ℕ) i₁ = 3 := by
      simp [h1]
    have hj : (Finsupp.single i₁ 3 + Finsupp.single j₁ 1 : V →₀ ℕ) j₁ = 1 := by
      simp [Ne.symm h1]
    rw [h] at hi hj
    have hi2 : i₁ = i₂ := by
      by_contra hne
      by_cases hj2 : j₂ = i₁
      · subst hj2
        simp [Ne.symm hne] at hi
      · simp [Ne.symm hne, hj2] at hi
    subst hi2
    have h2 : i₁ ≠ j₂ := by
      intro h2eq
      subst h2eq
      simp at hi
    have hj2 : j₁ = j₂ := by
      by_contra hne
      by_cases hi1 : i₁ = j₁
      · exact h1 hi1
      · simp [hi1, Ne.symm hne] at hj
    exact ⟨rfl, hj2⟩

/-- Membership in `Submodule.span (ZMod 2) S` is equivalent to being a finite sum of elements of
`S`. -/
lemma mem_span_zmod2_iff_exists_finset_sum {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {S : Set M} {x : M} :
    x ∈ Submodule.span (ZMod 2) S ↔ ∃ T : Finset M, (↑T : Set M) ⊆ S ∧ ∑ p ∈ T, p = x := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨{y}, by simpa, by simp⟩
    | zero => exact ⟨∅, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨T₁, hT₁, hs₁⟩ := ha
      obtain ⟨T₂, hT₂, hs₂⟩ := hb
      refine ⟨symmDiff T₁ T₂, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_symmDiff] at hp
        rcases hp with h1 | h2
        · exact hT₁ h1.1
        · exact hT₂ h2.1
      · have hsum_diff : ∀ (A B : Finset M),
            (∑ p ∈ A \ B, p) + (∑ p ∈ A ∩ B, p) = ∑ p ∈ A, p := fun A B ↦ by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
        have heq1 : (∑ p ∈ symmDiff T₁ T₂, p) = (∑ p ∈ T₁ \ T₂, p) + ∑ p ∈ T₂ \ T₁, p := by
          rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
        have htwice : (∑ p ∈ T₁ ∩ T₂, p) + ∑ p ∈ T₁ ∩ T₂, p = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [← two_smul (ZMod 2) p, show (2 : ZMod 2) = 0 from rfl, zero_smul]
        calc
          ∑ p ∈ symmDiff T₁ T₂, p
              = (∑ p ∈ T₁ \ T₂, p) + (∑ p ∈ T₂ \ T₁, p) := heq1
          _ = (∑ p ∈ T₁ \ T₂, p) + (∑ p ∈ T₂ \ T₁, p) +
                ((∑ p ∈ T₁ ∩ T₂, p) + ∑ p ∈ T₁ ∩ T₂, p) := by rw [htwice, add_zero]
          _ = ((∑ p ∈ T₁ \ T₂, p) + ∑ p ∈ T₁ ∩ T₂, p) +
                ((∑ p ∈ T₂ \ T₁, p) + ∑ p ∈ T₂ ∩ T₁, p) := by
                rw [Finset.inter_comm T₂ T₁]; abel
          _ = (∑ p ∈ T₁, p) + ∑ p ∈ T₂, p := by rw [hsum_diff T₁ T₂, hsum_diff T₂ T₁]
          _ = a + b := by rw [hs₁, hs₂]
    | smul r y _ hy =>
      rcases (by fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl] : r = 0 ∨ r = 1) with
        rfl | rfl
      · exact ⟨∅, by simp, by simp⟩
      · simpa using hy
  · rintro ⟨T, hT, rfl⟩
    exact Submodule.sum_mem _ fun p hp ↦ Submodule.subset_span (hT hp)

private lemma coeff_X_pow_three_add_one [DecidableEq V] {i : V} {m : V →₀ ℕ} :
    ((X i ^ 3 + 1 : MvPolynomial V (ZMod 2)).coeff m) =
      (if m = Finsupp.single i 3 then 1 else 0) + (if m = 0 then 1 else 0) := by
  have h : (X i ^ 3 + 1 : MvPolynomial V (ZMod 2)) =
      monomial (Finsupp.single i 3) 1 + monomial 0 1 := by
    rw [X_pow_eq_monomial, monomial_zero', C_1]
  rw [h]
  simp [coeff_monomial, coeff_one, eq_comm]

private lemma coeff_X_mul_X_pow_three_add_one [DecidableEq V] {i j : V} {m : V →₀ ℕ} :
    ((X j * (X i ^ 3 + 1) : MvPolynomial V (ZMod 2)).coeff m) =
      (if m = Finsupp.single i 3 + Finsupp.single j 1 then 1 else 0) +
        (if m = Finsupp.single j 1 then 1 else 0) := by
  have h : X j * (X i ^ 3 + 1 : MvPolynomial V (ZMod 2)) =
      monomial (Finsupp.single i 3 + Finsupp.single j 1) 1 +
        monomial (Finsupp.single j 1) 1 := by
    rw [mul_add, mul_one, X, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      add_comm (Finsupp.single j 1)]
  rw [h]
  simp [coeff_monomial, eq_comm]

end Helpers

/-! ### 1. Degree-1 Nullstellensatz System and Elimination (`ejc.tex:250–262`, `375–392`) -/

section DegOneCert

variable {V : Type*}

/-- The quadratic edge polynomial `X u ^ 2 + X u * X v + X v ^ 2` in `MvPolynomial V (ZMod 2)`
associated to an unordered pair `e : Sym2 V`. -/
noncomputable def sym2EdgePoly (e : Sym2 V) : MvPolynomial V (ZMod 2) :=
  Sym2.lift ⟨fun u v ↦ X u ^ 2 + X u * X v + X v ^ 2, fun u v ↦ by ring⟩ e

/-- Definitional unfolding of `sym2EdgePoly`. -/
lemma sym2EdgePoly_def (e : Sym2 V) :
    sym2EdgePoly e = Sym2.lift ⟨fun u v ↦ X u ^ 2 + X u * X v + X v ^ 2, fun u v ↦ by ring⟩ e := by
  delta sym2EdgePoly; rfl

/-- Evaluation of `sym2EdgePoly` on a pair `s(u, v)`. -/
@[simp]
theorem sym2EdgePoly_mk (u v : V) :
    sym2EdgePoly s(u, v) = X u ^ 2 + X u * X v + X v ^ 2 := by
  rw [sym2EdgePoly_def]; rfl

/-- Compatibility of `sym2EdgePoly s(u, v)` with `coloringEdgePoly (ZMod 2) u v 3` from
`Encodings`. -/
theorem sym2EdgePoly_mk_eq_coloringEdgePoly (u v : V) :
    sym2EdgePoly s(u, v) = coloringEdgePoly (ZMod 2) u v 3 := by
  rw [sym2EdgePoly_mk, coloringEdgePoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private lemma coeff_sym2EdgePoly [DecidableEq V] {u v : V} {m : V →₀ ℕ} :
    (sym2EdgePoly s(u, v)).coeff m =
      (if m = Finsupp.single u 2 then 1 else 0) +
        (if m = Finsupp.single u 1 + Finsupp.single v 1 then 1 else 0) +
        (if m = Finsupp.single v 2 then 1 else 0) := by
  have h : sym2EdgePoly s(u, v) =
      monomial (Finsupp.single u 2) 1 +
        monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 +
        monomial (Finsupp.single v 2) 1 := by
    rw [sym2EdgePoly_mk, X_pow_eq_monomial, X_pow_eq_monomial, X, X, monomial_mul_monomial, mul_one]
  rw [h]
  simp [coeff_monomial, eq_comm]

private lemma coeff_X_mul_sym2EdgePoly [DecidableEq V] {u v k : V} {m : V →₀ ℕ} :
    (X k * sym2EdgePoly s(u, v)).coeff m =
      (if m = Finsupp.single u 2 + Finsupp.single k 1 then 1 else 0) +
        (if m = Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single k 1 then 1 else 0) +
        (if m = Finsupp.single v 2 + Finsupp.single k 1 then 1 else 0) := by
  have h : X k * sym2EdgePoly s(u, v) =
      monomial (Finsupp.single u 2 + Finsupp.single k 1) 1 +
        monomial (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single k 1) 1 +
        monomial (Finsupp.single v 2 + Finsupp.single k 1) 1 := by
    rw [sym2EdgePoly_mk, mul_add, mul_add]
    have h1 : X k * (X u ^ 2 : MvPolynomial V (ZMod 2)) =
        monomial (Finsupp.single u 2 + Finsupp.single k 1) 1 := by
      rw [mul_comm, X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
    have h2 : X k * (X u * X v : MvPolynomial V (ZMod 2)) =
        monomial (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single k 1) 1 := by
      rw [mul_comm (X k), X, X, X, monomial_mul_monomial, mul_one, monomial_mul_monomial, mul_one]
    have h3 : X k * (X v ^ 2 : MvPolynomial V (ZMod 2)) =
        monomial (Finsupp.single v 2 + Finsupp.single k 1) 1 := by
      rw [mul_comm, X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
    rw [h1, h2, h3]
  rw [h]
  simp [coeff_monomial, eq_comm]

/-- The simplified generator set `F` over `ZMod 2` appearing in degree-1 Nullstellensatz
certificates for 3-colorability of `G`: vertex polynomials `X i ^ 3 + 1` for `i : V`, and
edge-variable products `X k * (X i ^ 2 + X i * X j + X j ^ 2)` for `s(i, j) ∈ G.edgeSet`
and `k : V`. -/
def threeColorSystemF2 (G : SimpleGraph V) : Set (MvPolynomial V (ZMod 2)) :=
  {p | ∃ i : V, p = X i ^ 3 + 1} ∪
    {p | ∃ e ∈ G.edgeSet, ∃ k : V, p = X k * sym2EdgePoly e}

/-- Definitional unfolding of `threeColorSystemF2`. -/
lemma threeColorSystemF2_def (G : SimpleGraph V) :
    threeColorSystemF2 G =
      {p | ∃ i : V, p = X i ^ 3 + 1} ∪
        {p | ∃ e ∈ G.edgeSet, ∃ k : V, p = X k * sym2EdgePoly e} := by
  delta threeColorSystemF2; rfl

/-- Membership characterization for `threeColorSystemF2`. -/
@[simp]
theorem mem_threeColorSystemF2_iff {G : SimpleGraph V} {p : MvPolynomial V (ZMod 2)} :
    p ∈ threeColorSystemF2 G ↔
      (∃ i : V, p = X i ^ 3 + 1) ∨
        (∃ e ∈ G.edgeSet, ∃ k : V, p = X k * sym2EdgePoly e) := by
  rw [threeColorSystemF2_def]
  rfl

/-- Every element of `Submodule.span (ZMod 2) (threeColorSystemF2 G)` belongs to the 3-coloring
ideal `coloringIdeal G 3 (ZMod 2)`. -/
theorem span_threeColorSystemF2_le_coloringIdeal (G : SimpleGraph V) :
    Submodule.span (ZMod 2) (threeColorSystemF2 G) ≤
      (coloringIdeal G 3 (ZMod 2)).restrictScalars (ZMod 2) := by
  rw [Submodule.span_le]
  intro p hp
  change p ∈ coloringIdeal G 3 (ZMod 2)
  rw [coloringIdeal_def]
  rcases mem_threeColorSystemF2_iff.mp hp with ⟨i, rfl⟩ | ⟨e, he, k, rfl⟩
  · have heq : (X i ^ 3 + 1 : MvPolynomial V (ZMod 2)) = X i ^ 3 - 1 := by
      rw [mvPoly_sub_eq_add]
    rw [heq]
    exact Ideal.subset_span (.inl ⟨i, rfl⟩)
  · induction e using Sym2.ind with
    | _ u v =>
      rw [sym2EdgePoly_mk_eq_coloringEdgePoly]
      exact Ideal.mul_mem_left _ (X k) (Ideal.subset_span (.inr ⟨u, v, he, rfl⟩))

/-- Degree-1 Nullstellensatz certificate of non-3-colorability for a finite simple graph `G`
over `ZMod 2`: existence of coefficients `a₀`, `a₁`, `b₀`, `b₁` satisfying
`∑ i, (a₀ i + ∑ j, a₁ i j * X j) * (X i ^ 3 + 1) +
 ∑ e ∈ G.edgeFinset, (b₀ e + ∑ k, b₁ e k * X k) * sym2EdgePoly e = 1`. -/
def HasDegOneNullstellensatzCert [Fintype V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  ∃ (a₀ : V → ZMod 2) (a₁ : V → V → ZMod 2)
    (b₀ : Sym2 V → ZMod 2) (b₁ : Sym2 V → V → ZMod 2),
    (∑ i : V, (C (a₀ i) + ∑ j : V, C (a₁ i j) * X j) * (X i ^ 3 + 1)) +
      ∑ e ∈ G.edgeFinset, (C (b₀ e) + ∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e = 1

/-- Definitional unfolding of `HasDegOneNullstellensatzCert`. -/
lemma hasDegOneNullstellensatzCert_def [Fintype V] (G : SimpleGraph V) :
    HasDegOneNullstellensatzCert G =
      (let _ := Classical.decEq V
       let _ := Classical.decRel G.Adj
       ∃ (a₀ : V → ZMod 2) (a₁ : V → V → ZMod 2)
         (b₀ : Sym2 V → ZMod 2) (b₁ : Sym2 V → V → ZMod 2),
         (∑ i : V, (C (a₀ i) + ∑ j : V, C (a₁ i j) * X j) * (X i ^ 3 + 1)) +
           ∑ e ∈ G.edgeFinset,
             (C (b₀ e) + ∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e = 1) := by
  delta HasDegOneNullstellensatzCert; rfl

/-- Characterization of `HasDegOneNullstellensatzCert G` for any decidable edge finset instance. -/
theorem hasDegOneNullstellensatzCert_iff [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] :
    HasDegOneNullstellensatzCert G ↔
      ∃ (a₀ : V → ZMod 2) (a₁ : V → V → ZMod 2)
        (b₀ : Sym2 V → ZMod 2) (b₁ : Sym2 V → V → ZMod 2),
        (∑ i : V, (C (a₀ i) + ∑ j : V, C (a₁ i j) * X j) * (X i ^ 3 + 1)) +
          ∑ e ∈ G.edgeFinset,
            (C (b₀ e) + ∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e = 1 := by
  classical
  rw [hasDegOneNullstellensatzCert_def]
  have hfin : @SimpleGraph.edgeFinset V G (Fintype.ofFinite _) = G.edgeFinset := by
    ext e
    simp
  convert Iff.rfl

/-- A finite simple graph `G` admits a degree-1 Nullstellensatz certificate over `ZMod 2` if and
only if `1 ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G)` (the coefficients `a_{ij}` and
`b_{ij}` necessarily vanish). -/
theorem mem_span_threeColorSystemF2_iff_hasDegOneCert [Fintype V] (G : SimpleGraph V) :
    (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G) ↔
      HasDegOneNullstellensatzCert G := by
  classical
  rw [hasDegOneNullstellensatzCert_iff]
  constructor
  · intro hmem
    suffices h : ∀ p ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G),
        ∃ (a₀ : V → ZMod 2) (b₁ : Sym2 V → V → ZMod 2),
          (∑ i : V, C (a₀ i) * (X i ^ 3 + 1)) +
            ∑ e ∈ G.edgeFinset, (∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e = p by
      obtain ⟨a₀, b₁, hsum⟩ := h 1 hmem
      refine ⟨a₀, fun _ _ ↦ 0, fun _ ↦ 0, b₁, ?_⟩
      simpa only [C_0, zero_mul, Finset.sum_const_zero, add_zero, zero_add] using hsum
    intro p hp_mem
    induction hp_mem using Submodule.span_induction with
    | mem q hq =>
      rcases mem_threeColorSystemF2_iff.mp hq with ⟨i, rfl⟩ | ⟨e, he, k, rfl⟩
      · refine ⟨fun i' ↦ if i' = i then 1 else 0, fun _ _ ↦ 0, ?_⟩
        simp only [C_0, zero_mul, Finset.sum_const_zero, add_zero]
        have hterm : ∀ i' : V,
            C (if i' = i then (1 : ZMod 2) else 0) * (X i' ^ 3 + 1) =
              if i' = i then X i ^ 3 + 1 else 0 := fun i' ↦ by
          split_ifs with h
          · subst h; simp
          · simp
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · refine ⟨fun _ ↦ 0, fun e' k' ↦ if e' = e ∧ k' = k then 1 else 0, ?_⟩
        simp only [C_0, zero_mul, Finset.sum_const_zero, zero_add]
        have he_fin : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
        have hterm : ∀ e' ∈ G.edgeFinset,
            (∑ k' : V, C (if e' = e ∧ k' = k then (1 : ZMod 2) else 0) * X k') *
                sym2EdgePoly e' =
              if e' = e then X k * sym2EdgePoly e else 0 := by
          intro e' _
          split_ifs with h
          · subst h
            have hkt : ∀ k' : V,
                C (if k' = k then (1 : ZMod 2) else 0) * X k' =
                  if k' = k then X k else 0 := fun k' ↦ by
              split_ifs with hk
              · subst hk; simp
              · simp
            simp_rw [true_and, hkt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          · simp [h]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [he_fin]
    | zero =>
      exact ⟨fun _ ↦ 0, fun _ _ ↦ 0, by simp⟩
    | add p q _ _ ihp ihq =>
      obtain ⟨a₀, b₁, hp⟩ := ihp
      obtain ⟨a₀', b₁', hq⟩ := ihq
      refine ⟨a₀ + a₀', b₁ + b₁', ?_⟩
      calc
        (∑ i : V, C ((a₀ + a₀') i) * (X i ^ 3 + 1)) +
            ∑ e ∈ G.edgeFinset, (∑ k : V, C ((b₁ + b₁') e k) * X k) * sym2EdgePoly e
            = ((∑ i : V, C (a₀ i) * (X i ^ 3 + 1)) +
                ∑ e ∈ G.edgeFinset, (∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e) +
              ((∑ i : V, C (a₀' i) * (X i ^ 3 + 1)) +
                ∑ e ∈ G.edgeFinset, (∑ k : V, C (b₁' e k) * X k) * sym2EdgePoly e) := by
              simp only [Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
              ring
        _ = p + q := by rw [hp, hq]
    | smul r p _ ihp =>
      obtain ⟨a₀, b₁, hp⟩ := ihp
      refine ⟨fun i ↦ r * a₀ i, fun e k ↦ r * b₁ e k, ?_⟩
      calc
        (∑ i : V, C (r * a₀ i) * (X i ^ 3 + 1)) +
            ∑ e ∈ G.edgeFinset, (∑ k : V, C (r * b₁ e k) * X k) * sym2EdgePoly e
            = C r * ((∑ i : V, C (a₀ i) * (X i ^ 3 + 1)) +
                ∑ e ∈ G.edgeFinset, (∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ by simp [C_mul, mul_assoc]
              · refine Finset.sum_congr rfl fun e _ ↦ ?_
                have hk : (∑ k : V, C (r * b₁ e k) * X k) =
                    C r * ∑ k : V, C (b₁ e k) * X k := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by simp [C_mul, mul_assoc]
                rw [hk, mul_assoc]
        _ = r • p := by rw [hp, smul_eq_C_mul]
  · rintro ⟨a₀, a₁, b₀, b₁, heq⟩
    have ha1 : ∀ i j : V, a₁ i j = 0 := by
      intro i j
      have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦
        p.coeff (Finsupp.single i 3 + Finsupp.single j 1)) heq
      change ((∑ i' : V, (C (a₀ i') + ∑ j' : V, C (a₁ i' j') * X j') * (X i' ^ 3 + 1)).coeff _) +
          ((∑ e ∈ G.edgeFinset, (C (b₀ e) + ∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e).coeff _) =
          (1 : MvPolynomial V (ZMod 2)).coeff _ at hc
      rw [coeff_sum, coeff_sum] at hc
      have h1 : (1 : MvPolynomial V (ZMod 2)).coeff (Finsupp.single i 3 + Finsupp.single j 1) =
          0 := by
        rw [coeff_one, ite_eq_right_iff]
        intro h0
        have hd : mdeg (0 : V →₀ ℕ) = mdeg (Finsupp.single i 3 + Finsupp.single j 1) :=
          congrArg mdeg h0
        rw [mdeg_zero, mdeg_add, mdeg_single, mdeg_single] at hd
        omega
      have he_zero : ∑ e ∈ G.edgeFinset,
          ((C (b₀ e) + ∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e).coeff
            (Finsupp.single i 3 + Finsupp.single j 1) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          rw [add_mul, Finset.sum_mul]
          change ((C (b₀ s(u, v)) * sym2EdgePoly s(u, v)).coeff _) +
              ((∑ k : V, C (b₁ s(u, v) k) * X k * sym2EdgePoly s(u, v)).coeff _) = 0
          rw [coeff_C_mul, coeff_sym2EdgePoly, coeff_sum]
          have h0a : (if Finsupp.single i 3 + Finsupp.single j 1 = Finsupp.single u 2
              then (1 : ZMod 2) else 0) = 0 := by
            split_ifs with hs
            · exfalso
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_single, mdeg_single, mdeg_single] at hd
              omega
            · rfl
          have h0b : (if Finsupp.single i 3 + Finsupp.single j 1 =
              Finsupp.single u 1 + Finsupp.single v 1 then (1 : ZMod 2) else 0) = 0 := by
            split_ifs with hs
            · exfalso
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_single, mdeg_single, mdeg_add, mdeg_single, mdeg_single] at hd
              omega
            · rfl
          have h0c : (if Finsupp.single i 3 + Finsupp.single j 1 = Finsupp.single v 2
              then (1 : ZMod 2) else 0) = 0 := by
            split_ifs with hs
            · exfalso
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_single, mdeg_single, mdeg_single] at hd
              omega
            · rfl
          have hks : ∑ k : V, ((C (b₁ s(u, v) k) * X k) * sym2EdgePoly s(u, v)).coeff
              (Finsupp.single i 3 + Finsupp.single j 1) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [mul_assoc, coeff_C_mul, coeff_X_mul_sym2EdgePoly]
            have hm3 : ∀ a b c : V,
                Finsupp.single i 3 + Finsupp.single j 1 ≠
                  Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by
              intro a b c hs
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_add, mdeg_add, mdeg_single, mdeg_single, mdeg_single,
                mdeg_single, mdeg_single] at hd
              omega
            have hm3' : ∀ a b : V,
                Finsupp.single i 3 + Finsupp.single j 1 ≠
                  Finsupp.single a 2 + Finsupp.single b 1 := by
              intro a b hs
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_add, mdeg_single, mdeg_single, mdeg_single, mdeg_single] at hd
              omega
            simp [hm3, hm3']
          rw [h0a, h0b, h0c, hks]
          simp
      have hv_eq : ∑ i' : V,
          ((C (a₀ i') + ∑ j' : V, C (a₁ i' j') * X j') * (X i' ^ 3 + 1)).coeff
            (Finsupp.single i 3 + Finsupp.single j 1) = a₁ i j := by
        have hterm : ∀ i' : V,
            ((C (a₀ i') + ∑ j' : V, C (a₁ i' j') * X j') * (X i' ^ 3 + 1)).coeff
              (Finsupp.single i 3 + Finsupp.single j 1) =
              if i' = i then a₁ i j else 0 := by
          intro i'
          rw [add_mul, Finset.sum_mul]
          change ((C (a₀ i') * (X i' ^ 3 + 1)).coeff _) +
              ((∑ j' : V, C (a₁ i' j') * X j' * (X i' ^ 3 + 1)).coeff _) = _
          rw [coeff_C_mul, coeff_X_pow_three_add_one, coeff_sum]
          have h0a : (if Finsupp.single i 3 + Finsupp.single j 1 = Finsupp.single i' 3
              then (1 : ZMod 2) else 0) = 0 := by
            split_ifs with hs
            · exfalso
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_single, mdeg_single, mdeg_single] at hd
              omega
            · rfl
          have h0b : (if Finsupp.single i 3 + Finsupp.single j 1 = (0 : V →₀ ℕ)
              then (1 : ZMod 2) else 0) = 0 := by
            split_ifs with hs
            · exfalso
              have hd := congrArg mdeg hs
              rw [mdeg_add, mdeg_single, mdeg_single, mdeg_zero] at hd
              omega
            · rfl
          have hjs : ∑ j' : V, ((C (a₁ i' j') * X j') * (X i' ^ 3 + 1)).coeff
              (Finsupp.single i 3 + Finsupp.single j 1) = if i' = i then a₁ i j else 0 := by
            have hjterm : ∀ j' : V,
                ((C (a₁ i' j') * X j') * (X i' ^ 3 + 1)).coeff
                  (Finsupp.single i 3 + Finsupp.single j 1) =
                  if i' = i ∧ j' = j then a₁ i j else 0 := by
              intro j'
              rw [mul_assoc, coeff_C_mul, coeff_X_mul_X_pow_three_add_one]
              have h1ne : Finsupp.single i 3 + Finsupp.single j 1 ≠ Finsupp.single j' 1 := by
                intro hs
                have hd := congrArg mdeg hs
                rw [mdeg_add, mdeg_single, mdeg_single, mdeg_single] at hd
                omega
              simp only [h1ne, ite_false, add_zero]
              by_cases hpair : Finsupp.single i 3 + Finsupp.single j 1 =
                  Finsupp.single i' 3 + Finsupp.single j' 1
              · obtain ⟨rfl, rfl⟩ := single_three_add_one_inj hpair
                simp
              · have hnot : ¬ (i' = i ∧ j' = j) := by
                  rintro ⟨rfl, rfl⟩
                  exact hpair rfl
                simp [hpair, hnot]
            simp_rw [hjterm]
            by_cases hi' : i' = i
            · subst hi'
              simp
            · simp [hi']
          rw [h0a, h0b, hjs]
          simp
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h1, he_zero, hv_eq, add_zero] at hc
      exact hc
    have hb0 : ∀ e ∈ G.edgeFinset, b₀ e = 0 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦
          p.coeff (Finsupp.single u 1 + Finsupp.single v 1)) heq
        simp only [ha1, C_0, zero_mul, Finset.sum_const_zero, add_zero] at hc
        change ((∑ i : V, C (a₀ i) * (X i ^ 3 + 1)).coeff _) +
            ((∑ e' ∈ G.edgeFinset,
              (C (b₀ e') + ∑ k : V, C (b₁ e' k) * X k) * sym2EdgePoly e').coeff _) =
            (1 : MvPolynomial V (ZMod 2)).coeff _ at hc
        rw [coeff_sum, coeff_sum] at hc
        have h1 : (1 : MvPolynomial V (ZMod 2)).coeff
            (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
          rw [coeff_one, ite_eq_right_iff]
          intro h0
          have hd := congrArg mdeg h0
          rw [mdeg_zero, mdeg_add, mdeg_single, mdeg_single] at hd
          omega
        have hv_zero : ∑ i : V, (C (a₀ i) * (X i ^ 3 + 1)).coeff
            (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [coeff_C_mul, coeff_X_pow_three_add_one]
          have ha : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single i 3 := by
            intro hs
            have hd := congrArg mdeg hs
            rw [mdeg_add, mdeg_single, mdeg_single, mdeg_single] at hd
            omega
          have hb : Finsupp.single u 1 + Finsupp.single v 1 ≠ (0 : V →₀ ℕ) := by
            intro hs
            have hd := congrArg mdeg hs
            rw [mdeg_add, mdeg_single, mdeg_single, mdeg_zero] at hd
            omega
          simp [ha, hb]
        have he_eq : ∑ e' ∈ G.edgeFinset,
            ((C (b₀ e') + ∑ k : V, C (b₁ e' k) * X k) * sym2EdgePoly e').coeff
              (Finsupp.single u 1 + Finsupp.single v 1) = b₀ s(u, v) := by
          have hterm : ∀ e' ∈ G.edgeFinset,
              ((C (b₀ e') + ∑ k : V, C (b₁ e' k) * X k) * sym2EdgePoly e').coeff
                (Finsupp.single u 1 + Finsupp.single v 1) =
                if e' = s(u, v) then b₀ s(u, v) else 0 := by
            intro e' he'
            induction e' using Sym2.ind with
            | _ u' v' =>
              have hu'v' : u' ≠ v' := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he')
              rw [add_mul, Finset.sum_mul]
              change ((C (b₀ s(u', v')) * sym2EdgePoly s(u', v')).coeff _) +
                  ((∑ k : V, C (b₁ s(u', v') k) * X k * sym2EdgePoly s(u', v')).coeff _) = _
              rw [coeff_C_mul, coeff_sym2EdgePoly, coeff_sum]
              have hks : ∑ k : V, ((C (b₁ s(u', v') k) * X k) * sym2EdgePoly s(u', v')).coeff
                  (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                rw [mul_assoc, coeff_C_mul, coeff_X_mul_sym2EdgePoly]
                have hm3 : ∀ a b c : V,
                    Finsupp.single u 1 + Finsupp.single v 1 ≠
                      Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by
                  intro a b c hs
                  have hd := congrArg mdeg hs
                  rw [mdeg_add, mdeg_add, mdeg_add, mdeg_single, mdeg_single, mdeg_single,
                    mdeg_single, mdeg_single] at hd
                  omega
                have hm3' : ∀ a b : V,
                    Finsupp.single u 1 + Finsupp.single v 1 ≠
                      Finsupp.single a 2 + Finsupp.single b 1 := by
                  intro a b hs
                  have hd := congrArg mdeg hs
                  rw [mdeg_add, mdeg_add, mdeg_single, mdeg_single, mdeg_single,
                    mdeg_single] at hd
                  omega
                simp [hm3, hm3']
              have hu2 : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single u' 2 := by
                intro hs
                have hval := congrArg (fun f : V →₀ ℕ ↦ f u') hs
                by_cases h1u : u = u' <;> by_cases h1v : v = u'
                · exact huv (h1u.trans h1v.symm)
                · simp [h1u, h1v] at hval
                · simp [h1u, h1v] at hval
                · simp [h1u, h1v] at hval
              have hv2 : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single v' 2 := by
                intro hs
                have hval := congrArg (fun f : V →₀ ℕ ↦ f v') hs
                by_cases h1u : u = v' <;> by_cases h1v : v = v'
                · exact huv (h1u.trans h1v.symm)
                · simp [h1u, h1v] at hval
                · simp [h1u, h1v] at hval
                · simp [h1u, h1v] at hval
              have he_iff :
                  Finsupp.single u 1 + Finsupp.single v 1 =
                    Finsupp.single u' 1 + Finsupp.single v' 1 ↔ s(u', v') = s(u, v) := by
                rw [Sym2.eq_iff]
                constructor
                · intro hs
                  have hval_u : 1 = (Finsupp.single u' 1 + Finsupp.single v' 1 : V →₀ ℕ) u := by
                    have h := congrArg (fun f : V →₀ ℕ ↦ f u) hs
                    simpa [huv] using h
                  have hval_v : 1 = (Finsupp.single u' 1 + Finsupp.single v' 1 : V →₀ ℕ) v := by
                    have h := congrArg (fun f : V →₀ ℕ ↦ f v) hs
                    simpa [huv.symm] using h
                  by_cases huu' : u' = u
                  · subst huu'
                    left
                    refine ⟨rfl, ?_⟩
                    by_contra hvv'
                    simp [huv, hvv'] at hval_v
                  · right
                    have huv' : v' = u := by
                      by_contra hnuv'
                      simp [huu', hnuv'] at hval_u
                    subst huv'
                    refine ⟨?_, rfl⟩
                    by_contra hvu'
                    simp [huv, hvu'] at hval_v
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · rfl
                  · exact add_comm _ _
              simp only [hu2, hv2, ite_false, zero_add, add_zero, hks, he_iff]
              split_ifs with hsym <;> simp [hsym]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [he]
        rw [h1, hv_zero, he_eq, zero_add] at hc
        exact hc
    have heq' : (∑ i : V, C (a₀ i) * (X i ^ 3 + 1)) +
        ∑ e ∈ G.edgeFinset, ∑ k : V, C (b₁ e k) * (X k * sym2EdgePoly e) = 1 := by
      calc
        (∑ i : V, C (a₀ i) * (X i ^ 3 + 1)) +
            ∑ e ∈ G.edgeFinset, ∑ k : V, C (b₁ e k) * (X k * sym2EdgePoly e)
            = (∑ i : V, (C (a₀ i) + ∑ j : V, C (a₁ i j) * X j) * (X i ^ 3 + 1)) +
                ∑ e ∈ G.edgeFinset,
                  (C (b₀ e) + ∑ k : V, C (b₁ e k) * X k) * sym2EdgePoly e := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [ha1]
              · refine Finset.sum_congr rfl fun e he ↦ ?_
                rw [hb0 e he, C_0, zero_add, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 1 := heq
    rw [← heq']
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      (Submodule.sum_mem _ fun e he ↦ Submodule.sum_mem _ fun k _ ↦ ?_)
    · rw [C_mul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨i, rfl⟩))
    · rw [C_mul']
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (.inr ⟨e, SimpleGraph.mem_edgeFinset.mp he, k, rfl⟩))

/-- **Soundness of degree-1 Nullstellensatz certificates**: if a finite simple graph `G` admits a
degree-1 certificate over `ZMod 2`, then `G` is not 3-colorable. -/
theorem not_colorable_of_hasDegOneCert [Fintype V] {G : SimpleGraph V}
    (hcert : HasDegOneNullstellensatzCert G) : ¬ G.Colorable 3 := by
  classical
  rintro ⟨C⟩
  have hmem : (1 : MvPolynomial V (ZMod 2)) ∈ coloringIdeal G 3 (ZMod 2) :=
    span_threeColorSystemF2_le_coloringIdeal G
      ((mem_span_threeColorSystemF2_iff_hasDegOneCert G).mpr hcert)
  have hne : (MvPolynomial.zeroLocus (AlgebraicClosure (ZMod 2))
      (coloringIdeal G 3 (ZMod 2))).Nonempty :=
    (prop_encodings G (by decide : 0 < 3) (ZMod 2) (AlgebraicClosure (ZMod 2))
      (by decide : (3 : ZMod 2) ≠ 0)).mpr ⟨C⟩
  obtain ⟨x, hx⟩ := hne
  have hz := hx 1 hmem
  rw [map_one] at hz
  exact one_ne_zero hz

/-- Graph homomorphisms preserve membership of `1` in
`Submodule.span (ZMod 2) (threeColorSystemF2 _)`. -/
theorem mem_span_threeColorSystemF2_of_hom {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G)
    (h : (1 : MvPolynomial W (ZMod 2)) ∈ Submodule.span (ZMod 2) (threeColorSystemF2 H)) :
    (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G) := by
  have hsub :
      Submodule.map (rename f).toLinearMap (Submodule.span (ZMod 2) (threeColorSystemF2 H)) ≤
        Submodule.span (ZMod 2) (threeColorSystemF2 G) := by
    rw [Submodule.map_span_le]
    intro p hp
    change (rename f) p ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G)
    apply Submodule.subset_span
    rcases mem_threeColorSystemF2_iff.mp hp with ⟨i, rfl⟩ | ⟨e, he, k, rfl⟩
    · exact mem_threeColorSystemF2_iff.mpr (.inl ⟨f i, by simp⟩)
    · induction e using Sym2.ind with
      | _ u v =>
        refine mem_threeColorSystemF2_iff.mpr (.inr ⟨s(f u, f v), f.map_adj he, f k, ?_⟩)
        simp [sym2EdgePoly_mk]
  have hmem : rename f (1 : MvPolynomial W (ZMod 2)) ∈
      Submodule.span (ZMod 2) (threeColorSystemF2 G) :=
    hsub ⟨1, h, rfl⟩
  simpa only [map_one] using hmem

/-- Existence of a degree-1 Nullstellensatz certificate is monotone under graph homomorphisms. -/
theorem hasDegOneCert_of_hom {W : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H →g G) (h : HasDegOneNullstellensatzCert H) :
    HasDegOneNullstellensatzCert G :=
  (mem_span_threeColorSystemF2_iff_hasDegOneCert G).mp
    (mem_span_threeColorSystemF2_of_hom f
      ((mem_span_threeColorSystemF2_iff_hasDegOneCert H).mpr h))

/-- If `G` contains a copy of `H` (`SimpleGraph.Copy H G`) having a degree-1 certificate, then `G`
also has a degree-1 certificate. -/
theorem hasDegOneCert_of_copy {W : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : SimpleGraph.Copy H G) (h : HasDegOneNullstellensatzCert H) :
    HasDegOneNullstellensatzCert G :=
  hasDegOneCert_of_hom f.toHom h

/-- If `SimpleGraph.IsContained H G` and `H` has a degree-1 certificate, then `G` also has a
degree-1 certificate. -/
theorem hasDegOneCert_of_isContained {W : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hcont : SimpleGraph.IsContained H G)
    (h : HasDegOneNullstellensatzCert H) : HasDegOneNullstellensatzCert G := by
  obtain ⟨f⟩ := hcont
  exact hasDegOneCert_of_copy f h

/-- If `H ↪g G` and `H` has a degree-1 certificate, then `G` also has a degree-1 certificate. -/
theorem hasDegOneCert_of_embedding {W : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) (h : HasDegOneNullstellensatzCert H) :
    HasDegOneNullstellensatzCert G :=
  hasDegOneCert_of_hom f.toHom h

/-- If `H ≤ G` and `H` has a degree-1 certificate, then `G` also has a degree-1 certificate. -/
theorem hasDegOneCert_of_le [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G)
    (h : HasDegOneNullstellensatzCert H) : HasDegOneNullstellensatzCert G :=
  hasDegOneCert_of_hom ⟨id, fun hadj ↦ hle hadj⟩ h

end DegOneCert

end Papers.arxiv_1002_4435
