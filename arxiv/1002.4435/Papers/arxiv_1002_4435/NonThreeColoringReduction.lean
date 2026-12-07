module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435 (v3),
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1002_4435.NonThreeColoringCycles

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Three-Stage Reduction and Main Cycle-Cover Equivalence for 3-Colorability (Section 2)

Formalizes the three-stage polynomial elimination (`lem_deg1equiv`) and the full combinatorial
characterization (`thm_non3color`, `not_colorable_of_hasCycleCoverParityCond`) from Section 2 of
J. A. De Loera, C. Hillar, P. N. Malkin, and M. Omar, *"Recognizing Graph Theoretic Properties with
Polynomial Ideals"* (`arXiv:1002.4435v3`):

1. **Three-stage reduction (`lem_deg1equiv`, `lem:deg1equiv`)**: equivalence between
   `1 ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G)` and
   `1 ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G)` via eliminating `X i ^ 3 + 1`, cubic
   squarefree monomials `X i * X j * X k`, and auxiliary non-edge polynomials `pathTwoPoly i j k`.
2. **Main theorem (`thm_non3color`, `thm:non3color`)**: equivalence between
   `HasDegOneNullstellensatzCert G` and `HasCycleCoverParityCond G`, together with soundness
   `not_colorable_of_hasCycleCoverParityCond`.

Polynomial-time recognition (`inP_hasDegOneNullstellensatzCert` and
`inP_hasCycleCoverParityCond`) is formalized in
`Papers.arxiv_1002_4435.NonThreeColoringComplexity`.

All declarations live in `namespace Papers.arxiv_1002_4435` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Source paper (`arXiv:1002.4435v3`, Section 2, lines 284–299, 403–513): Theorem `thm:non3color`
  and Lemma `lem:deg1equiv`.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial

/-! ### 1. Monomial Coefficient and Stage-Reduction Helpers (Private) -/

section Helpers

variable {V : Type*}

private lemma x_mul_x_sq_eq_monomial (a b : V) :
    (X a * X b ^ 2 : MvPolynomial V (ZMod 2)) = monomial (arcMon a b) 1 := by
  rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, arcMon_def]

private lemma coeff_x_pow_three_add_one [DecidableEq V] {i : V} {m : V →₀ ℕ} :
    (X i ^ 3 + 1 : MvPolynomial V (ZMod 2)).coeff m =
      (if m = Finsupp.single i 3 then 1 else 0) + (if m = 0 then 1 else 0) := by
  have h : (X i ^ 3 + 1 : MvPolynomial V (ZMod 2)) =
      monomial (Finsupp.single i 3) 1 + monomial 0 1 := by
    rw [X_pow_eq_monomial, monomial_zero', C_1]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private lemma coeff_edgeParityPoly_local [DecidableEq V] {i j : V} {m : V →₀ ℕ} :
    (edgeParityPoly i j).coeff m =
      (if m = arcMon j i then 1 else 0) +
        (if m = arcMon i j then 1 else 0) +
        (if m = 0 then 1 else 0) := by
  have h : edgeParityPoly i j =
      monomial (arcMon j i) 1 + monomial (arcMon i j) 1 + monomial 0 1 := by
    rw [edgeParityPoly_def, mul_comm (X i ^ 2), x_mul_x_sq_eq_monomial,
      x_mul_x_sq_eq_monomial, monomial_zero', C_1]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private lemma coeff_x_mul_sym2EdgePoly_local [DecidableEq V] {i j k : V} {m : V →₀ ℕ} :
    (X k * sym2EdgePoly s(i, j)).coeff m =
      (if m = arcMon k i then 1 else 0) +
        (if m = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 then 1 else 0) +
        (if m = arcMon k j then 1 else 0) := by
  have h : X k * sym2EdgePoly s(i, j) =
      monomial (arcMon k i) 1 +
        monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 +
        monomial (arcMon k j) 1 := by
    rw [sym2EdgePoly_mk, mul_add, mul_add]
    have h1 : X k * (X i ^ 2 : MvPolynomial V (ZMod 2)) = monomial (arcMon k i) 1 :=
      x_mul_x_sq_eq_monomial k i
    have h2 : X k * (X i * X j : MvPolynomial V (ZMod 2)) =
        monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
      rw [mul_comm (X k), X, X, X, monomial_mul_monomial, mul_one, monomial_mul_monomial, mul_one]
    have h3 : X k * (X j ^ 2 : MvPolynomial V (ZMod 2)) = monomial (arcMon k j) 1 :=
      x_mul_x_sq_eq_monomial k j
    rw [h1, h2, h3]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private lemma coeff_partialThreePoly [DecidableEq V] {i j k : V} {m : V →₀ ℕ} :
    (X i * X j ^ 2 + X j * X k ^ 2 : MvPolynomial V (ZMod 2)).coeff m =
      (if m = arcMon i j then 1 else 0) + (if m = arcMon j k then 1 else 0) := by
  rw [x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private lemma coeff_chordlessFourPoly [DecidableEq V] {i j k l : V} {m : V →₀ ℕ} :
    (X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2 :
        MvPolynomial V (ZMod 2)).coeff m =
      (if m = arcMon i j then 1 else 0) + (if m = arcMon j k then 1 else 0) +
        (if m = arcMon k l then 1 else 0) + (if m = arcMon l i then 1 else 0) := by
  rw [x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial,
    x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private noncomputable def pathTwoPoly (i j k : V) : MvPolynomial V (ZMod 2) :=
  X i * X j ^ 2 + X j * X k ^ 2 + edgeParityPoly i k

private lemma pathTwoPoly_def (i j k : V) :
    pathTwoPoly i j k = X i * X j ^ 2 + X j * X k ^ 2 + edgeParityPoly i k := rfl

private lemma coeff_pathTwoPoly [DecidableEq V] {i j k : V} {m : V →₀ ℕ} :
    (pathTwoPoly i j k).coeff m =
      (if m = arcMon i j then 1 else 0) + (if m = arcMon j k then 1 else 0) +
        ((if m = arcMon k i then 1 else 0) + (if m = arcMon i k then 1 else 0) +
          (if m = 0 then 1 else 0)) := by
  rw [pathTwoPoly_def, x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    coeff_edgeParityPoly_local, eq_comm (a := arcMon i j) (b := m),
    eq_comm (a := arcMon j k) (b := m)]

private lemma pathTwoPoly_eq_sym2 (i j k : V) :
    pathTwoPoly i j k =
      X i * sym2EdgePoly s(j, k) + X k * sym2EdgePoly s(i, j) + edgeParityPoly j k := by
  rw [pathTwoPoly_def, sym2EdgePoly_mk, sym2EdgePoly_mk, edgeParityPoly_def, edgeParityPoly_def]
  calc
    X i * X j ^ 2 + X j * X k ^ 2 + (X i ^ 2 * X k + X i * X k ^ 2 + 1)
        = X i * X j ^ 2 + X j * X k ^ 2 + (X i ^ 2 * X k + X i * X k ^ 2 + 1) +
            2 * (X i * X j * X k + X j ^ 2 * X k) := by rw [mvPoly_two_mul, add_zero]
    _ = X i * (X j ^ 2 + X j * X k + X k ^ 2) + X k * (X i ^ 2 + X i * X j + X j ^ 2) +
          (X j ^ 2 * X k + X j * X k ^ 2 + 1) := by ring

private lemma pathTwoPoly_add_reverse (i j k : V) :
    pathTwoPoly i j k + pathTwoPoly k j i = edgeParityPoly i j + edgeParityPoly j k := by
  rw [pathTwoPoly_def, pathTwoPoly_def, edgeParityPoly_def, edgeParityPoly_def,
    edgeParityPoly_def, edgeParityPoly_def]
  calc
    X i * X j ^ 2 + X j * X k ^ 2 + (X i ^ 2 * X k + X i * X k ^ 2 + 1) +
        (X k * X j ^ 2 + X j * X i ^ 2 + (X k ^ 2 * X i + X k * X i ^ 2 + 1))
        = (X i ^ 2 * X j + X i * X j ^ 2 + 1) + (X j ^ 2 * X k + X j * X k ^ 2 + 1) +
            2 * (X i ^ 2 * X k + X i * X k ^ 2) := by ring
    _ = (X i ^ 2 * X j + X i * X j ^ 2 + 1) + (X j ^ 2 * X k + X j * X k ^ 2 + 1) := by
        rw [mvPoly_two_mul, add_zero]

private lemma single_three_ne_zero (v : V) : Finsupp.single v 3 ≠ (0 : V →₀ ℕ) := by
  intro h
  have := congrArg (fun f : V →₀ ℕ ↦ f v) h
  simp at this

private lemma single_three_ne_arcMon {v i j : V} (hij : i ≠ j) :
    Finsupp.single v 3 ≠ arcMon i j := by
  intro h
  have hv := congrArg (fun f : V →₀ ℕ ↦ f v) h
  rw [Finsupp.single_eq_same] at hv
  by_cases hvi : v = i
  · subst hvi; rw [arcMon_apply_fst_of_ne hij] at hv; omega
  · by_cases hvj : v = j
    · subst hvj; rw [arcMon_apply_snd_of_ne hij] at hv; omega
    · rw [arcMon_apply_of_ne (Ne.symm hvi) (Ne.symm hvj)] at hv; omega

private lemma single_three_ne_triple {v i j k : V} (hij : i ≠ j) :
    Finsupp.single v 3 ≠ Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 := by
  classical
  intro h
  have hv := congrArg (fun f : V →₀ ℕ ↦ f i) h
  by_cases hvi : v = i
  · subst hvi
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hv
    by_cases hkv : k = v <;> simp [hij.symm, hkv] at hv
  · rw [Finsupp.single_eq_of_ne (Ne.symm hvi)] at hv
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hv
    omega

private noncomputable def tripleMon (S : Finset V) : V →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v 1

private lemma tripleMon_apply [DecidableEq V] (S : Finset V) (v : V) :
    tripleMon S v = if v ∈ S then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp [tripleMon]
  | insert a S ha ih =>
    rw [tripleMon, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply]
    change (if a = v then 1 else 0) + tripleMon S v = if v ∈ insert a S then 1 else 0
    rw [ih]
    by_cases hav : a = v
    · subst hav; simp [ha]
    · simp [hav, Ne.symm hav]

private lemma tripleMon_ne_zero {S : Finset V} (hne : S.Nonempty) : tripleMon S ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := hne
  intro h
  have := congrArg (fun f : V →₀ ℕ ↦ f v) h
  rw [tripleMon_apply] at this
  simp [hv] at this

private lemma tripleMon_ne_arcMon {S : Finset V} {u v : V} (huv : u ≠ v) :
    tripleMon S ≠ arcMon u v := by
  classical
  intro h
  have hv := congrArg (fun f : V →₀ ℕ ↦ f v) h
  rw [tripleMon_apply, arcMon_apply_snd_of_ne huv] at hv
  by_cases hvS : v ∈ S <;> simp [hvS] at hv

private lemma tripleMon_eq_sum_three [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tripleMon ({i, j, k} : Finset V) =
      Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 := by
  rw [tripleMon, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

private lemma tripleMon_inj {S₁ S₂ : Finset V} (h : tripleMon S₁ = tripleMon S₂) : S₁ = S₂ := by
  classical
  ext v
  have hv := congrArg (fun f : V →₀ ℕ ↦ f v) h
  rw [tripleMon_apply, tripleMon_apply] at hv
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;> simp [h1, h2] at hv ⊢

private lemma finset_pair_eq_iff [DecidableEq V] {a b c d : V} (hab : a ≠ b) :
    ({a, b} : Finset V) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro heq
    have ha : a ∈ ({c, d} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b

private lemma finset_triple_erase [DecidableEq V] {a b c : V} {S : Finset V}
    (hca : c ≠ a) (hcb : c ≠ b) (hS : ({a, b, c} : Finset V) = S) :
    ({a, b} : Finset V) = S.erase c := by
  rw [← hS, show ({a, b, c} : Finset V) = insert c {a, b} by ext v; simp; tauto]
  exact (Finset.erase_insert (by simp [hca, hcb])).symm

end Helpers

/-! ### 2. Three-Stage Reduction `lem:deg1equiv` (`ejc.tex:403–513`) -/

section LemDeg1Equiv

variable {V : Type*}

private lemma edgeParityPoly_mem_span_F {G : SimpleGraph V} {i j : V} (hij : G.Adj i j) :
    edgeParityPoly i j ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G) := by
  have hid : X i * sym2EdgePoly s(i, j) + (X i ^ 3 + 1) = edgeParityPoly i j := by
    rw [sym2EdgePoly_mk, edgeParityPoly_def]
    calc
      X i * (X i ^ 2 + X i * X j + X j ^ 2) + (X i ^ 3 + 1)
          = 2 * (X i ^ 3) + (X i ^ 2 * X j + X i * X j ^ 2 + 1) := by ring
      _ = X i ^ 2 * X j + X i * X j ^ 2 + 1 := by rw [mvPoly_two_mul, zero_add]
  rw [← hid]
  refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
  · exact mem_threeColorSystemF2_iff.mpr (.inr ⟨s(i, j), hij, i, rfl⟩)
  · exact mem_threeColorSystemF2_iff.mpr (.inl ⟨i, rfl⟩)

private lemma partialThree_mem_span_F {G : SimpleGraph V} {i j k : V}
    (hij : G.Adj i j) (hjk : G.Adj j k) (hki : G.Adj k i) :
    (X i * X j ^ 2 + X j * X k ^ 2 : MvPolynomial V (ZMod 2)) ∈
      Submodule.span (ZMod 2) (threeColorSystemF2 G) := by
  have hid : X i * sym2EdgePoly s(j, k) + X k * sym2EdgePoly s(i, j) +
      edgeParityPoly j k + edgeParityPoly i k = X i * X j ^ 2 + X j * X k ^ 2 := by
    rw [← pathTwoPoly_eq_sym2, pathTwoPoly_def, edgeParityPoly_def]
    calc
      X i * X j ^ 2 + X j * X k ^ 2 + (X i ^ 2 * X k + X i * X k ^ 2 + 1) +
          (X i ^ 2 * X k + X i * X k ^ 2 + 1)
          = (X i * X j ^ 2 + X j * X k ^ 2) +
              2 * (X i ^ 2 * X k + X i * X k ^ 2 + 1) := by ring
      _ = X i * X j ^ 2 + X j * X k ^ 2 := by rw [mvPoly_two_mul, add_zero]
  rw [← hid]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.subset_span (mem_threeColorSystemF2_iff.mpr (.inr ⟨s(j, k), hjk, i, rfl⟩))
  · exact Submodule.subset_span (mem_threeColorSystemF2_iff.mpr (.inr ⟨s(i, j), hij, k, rfl⟩))
  · exact edgeParityPoly_mem_span_F hjk
  · exact edgeParityPoly_mem_span_F hki.symm

private lemma pathTwoPoly_mem_span_F {G : SimpleGraph V} {i j k : V}
    (hij : G.Adj i j) (hjk : G.Adj j k) :
    pathTwoPoly i j k ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G) := by
  rw [pathTwoPoly_eq_sym2]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (edgeParityPoly_mem_span_F hjk)
  · exact Submodule.subset_span (mem_threeColorSystemF2_iff.mpr (.inr ⟨s(j, k), hjk, i, rfl⟩))
  · exact Submodule.subset_span (mem_threeColorSystemF2_iff.mpr (.inr ⟨s(i, j), hij, k, rfl⟩))

private lemma reducedCycleSystemH_le_span_F (G : SimpleGraph V) :
    Submodule.span (ZMod 2) (reducedCycleSystemH G) ≤
      Submodule.span (ZMod 2) (threeColorSystemF2 G) := by
  rw [Submodule.span_le]
  intro p hp
  rcases mem_reducedCycleSystemH_iff.mp hp with
      ⟨i, j, hij, rfl⟩ | ⟨i, j, k, h3, rfl⟩ | ⟨i, j, k, l, h4, rfl⟩
  · rw [← edgeParityPoly_def]
    exact edgeParityPoly_mem_span_F hij
  · have h3' := isOrientedPartialThreeCycle_iff.mp h3
    exact partialThree_mem_span_F h3'.1 h3'.2.1 h3'.2.2
  · have h4' := isOrientedChordlessFourCycle_iff.mp h4
    have hid : pathTwoPoly i j k + pathTwoPoly k l i =
        X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2 := by
      rw [pathTwoPoly_def, pathTwoPoly_def, edgeParityPoly_comm k i]
      calc
        X i * X j ^ 2 + X j * X k ^ 2 + edgeParityPoly i k +
            (X k * X l ^ 2 + X l * X i ^ 2 + edgeParityPoly i k)
            = (X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2) +
                2 * edgeParityPoly i k := by ring
        _ = X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2 := by
            rw [mvPoly_two_mul, add_zero]
    rw [← hid]
    exact Submodule.add_mem _ (pathTwoPoly_mem_span_F h4'.1 h4'.2.1)
      (pathTwoPoly_mem_span_F h4'.2.2.1 h4'.2.2.2.1)

private def systemFPrime (G : SimpleGraph V) : Set (MvPolynomial V (ZMod 2)) :=
  {p | ∃ v : V, p = X v ^ 3 + 1} ∪
    {p | ∃ i j : V, G.Adj i j ∧ p = edgeParityPoly i j} ∪
    {p | ∃ i j k : V, G.Adj i j ∧ k ≠ i ∧ k ≠ j ∧ p = X k * sym2EdgePoly s(i, j)}

private lemma threeColorSystemF2_le_span_FPrime (G : SimpleGraph V) :
    Submodule.span (ZMod 2) (threeColorSystemF2 G) ≤
      Submodule.span (ZMod 2) (systemFPrime G) := by
  rw [Submodule.span_le]
  intro p hp
  rcases mem_threeColorSystemF2_iff.mp hp with ⟨v, rfl⟩ | ⟨e, he, k, rfl⟩
  · exact Submodule.subset_span (.inl (.inl ⟨v, rfl⟩))
  · induction e using Sym2.ind with
    | _ i j =>
      by_cases hki : k = i
      · subst hki
        have hid : X k * sym2EdgePoly s(k, j) = edgeParityPoly k j + (X k ^ 3 + 1) := by
          rw [sym2EdgePoly_mk, edgeParityPoly_def]
          calc
            X k * (X k ^ 2 + X k * X j + X j ^ 2)
                = X k * (X k ^ 2 + X k * X j + X j ^ 2) + 2 * 1 := by rw [mvPoly_two_mul, add_zero]
            _ = (X k ^ 2 * X j + X k * X j ^ 2 + 1) + (X k ^ 3 + 1) := by ring
        rw [hid]
        exact Submodule.add_mem _
          (Submodule.subset_span (.inl (.inr ⟨k, j, he, rfl⟩)))
          (Submodule.subset_span (.inl (.inl ⟨k, rfl⟩)))
      · by_cases hkj : k = j
        · subst hkj
          have hid : X k * sym2EdgePoly s(i, k) = edgeParityPoly i k + (X k ^ 3 + 1) := by
            rw [sym2EdgePoly_mk, edgeParityPoly_def]
            calc
              X k * (X i ^ 2 + X i * X k + X k ^ 2)
                  = X k * (X i ^ 2 + X i * X k + X k ^ 2) + 2 * 1 := by
                    rw [mvPoly_two_mul, add_zero]
              _ = (X i ^ 2 * X k + X i * X k ^ 2 + 1) + (X k ^ 3 + 1) := by ring
          rw [hid]
          exact Submodule.add_mem _
            (Submodule.subset_span (.inl (.inr ⟨i, k, he, rfl⟩)))
            (Submodule.subset_span (.inl (.inl ⟨k, rfl⟩)))
        · exact Submodule.subset_span (.inr ⟨i, j, k, he, hki, hkj, rfl⟩)

private def pathTwoSet (G : SimpleGraph V) : Set (MvPolynomial V (ZMod 2)) :=
  {p | ∃ i j k : V, G.Adj i j ∧ G.Adj j k ∧ i ≠ k ∧ ¬ G.Adj i k ∧ p = pathTwoPoly i j k}

private lemma span_H_union_pathTwo_of_span_F (G : SimpleGraph V)
    (hF : (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G)) :
    (1 : MvPolynomial V (ZMod 2)) ∈
      Submodule.span (ZMod 2) (reducedCycleSystemH G ∪ pathTwoSet G) := by
  classical
  have hF' := threeColorSystemF2_le_span_FPrime G hF
  obtain ⟨T₁, hT₁, hsum₁⟩ := mem_span_zmod2_iff_exists_finset_sum.mp hF'
  have hno_vert : ∀ p ∈ T₁, ¬ ∃ v : V, p = X v ^ 3 + 1 := by
    rintro p hp ⟨v, rfl⟩
    have hc := congrArg (fun q : MvPolynomial V (ZMod 2) ↦ q.coeff (Finsupp.single v 3)) hsum₁
    change (∑ q ∈ T₁, q).coeff (Finsupp.single v 3) =
        (1 : MvPolynomial V (ZMod 2)).coeff (Finsupp.single v 3) at hc
    rw [coeff_sum, coeff_one] at hc
    simp only [Ne.symm (single_three_ne_zero v), ite_false] at hc
    have hne_of0 : ∀ {q : MvPolynomial V (ZMod 2)},
        q.coeff (Finsupp.single v 3) = 0 → q ≠ X v ^ 3 + 1 := fun hq0 hp' ↦ by
      have hc' := congrArg (fun f : MvPolynomial V (ZMod 2) ↦ f.coeff (Finsupp.single v 3)) hp'
      rw [hq0, coeff_x_pow_three_add_one] at hc'
      simp [single_three_ne_zero v] at hc'
    have hterm : ∀ q ∈ T₁, q.coeff (Finsupp.single v 3) =
        if q = X v ^ 3 + 1 then (1 : ZMod 2) else 0 := by
      intro q hq
      rcases hT₁ hq with (⟨v', rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, k, hij, hki, hkj, rfl⟩
      · by_cases hvv' : v = v'
        · subst hvv'
          rw [coeff_x_pow_three_add_one]
          simp [single_three_ne_zero v]
        · have hne : Finsupp.single v 3 ≠ Finsupp.single v' 3 := fun hs ↦ by
            have := congrArg (fun f : V →₀ ℕ ↦ f v) hs
            simp [hvv'] at this
          have hq0 : (X v' ^ 3 + 1 : MvPolynomial V (ZMod 2)).coeff (Finsupp.single v 3) = 0 := by
            rw [coeff_x_pow_three_add_one]; simp [hne, single_three_ne_zero v]
          rw [hq0, ite_eq_right_iff.mpr fun h ↦ absurd h (hne_of0 hq0)]
      · have hq0 : (edgeParityPoly i j).coeff (Finsupp.single v 3) = 0 := by
          rw [coeff_edgeParityPoly_local]
          simp [single_three_ne_arcMon (G.ne_of_adj hij).symm,
            single_three_ne_arcMon (G.ne_of_adj hij), single_three_ne_zero v]
        rw [hq0, ite_eq_right_iff.mpr fun h ↦ absurd h (hne_of0 hq0)]
      · have hq0 : (X k * sym2EdgePoly s(i, j)).coeff (Finsupp.single v 3) = 0 := by
          rw [coeff_x_mul_sym2EdgePoly_local]
          simp [single_three_ne_arcMon hki, single_three_ne_arcMon hkj,
            single_three_ne_triple (G.ne_of_adj hij)]
        rw [hq0, ite_eq_right_iff.mpr fun h ↦ absurd h (hne_of0 hq0)]
    rw [Finset.sum_congr rfl hterm] at hc
    simp [hp] at hc
  let TE := T₁.filter (fun p ↦ p.coeff 0 ≠ 0)
  let TM := T₁.filter (fun p ↦ p.coeff 0 = 0)
  have hsplit : ∑ p ∈ T₁, p = (∑ p ∈ TE, p) + ∑ p ∈ TM, p := by
    have hTM_eq : TM = T₁.filter (fun p ↦ ¬ p.coeff 0 ≠ 0) := by ext p; simp [TM]
    rw [hTM_eq]
    exact (Finset.sum_filter_add_sum_filter_not T₁ (fun p ↦ p.coeff 0 ≠ 0) (fun p ↦ p)).symm
  have hTE_sub : ∀ p ∈ TE, ∃ i j : V, G.Adj i j ∧ p = edgeParityPoly i j := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp hp).1
    have hc0 := (Finset.mem_filter.mp hp).2
    rcases hT₁ hp1 with (⟨v, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, k, hij, _, _, rfl⟩
    · exact absurd ⟨v, rfl⟩ (hno_vert _ hp1)
    · exact ⟨i, j, hij, rfl⟩
    · exfalso; apply hc0
      rw [coeff_x_mul_sym2EdgePoly_local]
      have h0t : (0 : V →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 := by
        intro h0
        have := congrArg (fun f : V →₀ ℕ ↦ f i) h0
        simp at this; omega
      simp [Ne.symm (arcMon_ne_zero k i), Ne.symm (arcMon_ne_zero k j), h0t]
  have hTM_sub : ∀ p ∈ TM,
      ∃ i j k : V, G.Adj i j ∧ k ≠ i ∧ k ≠ j ∧ p = X k * sym2EdgePoly s(i, j) := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp hp).1
    have hc0 := (Finset.mem_filter.mp hp).2
    rcases hT₁ hp1 with (⟨v, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, k, hij, hki, hkj, rfl⟩
    · exact absurd ⟨v, rfl⟩ (hno_vert _ hp1)
    · exfalso
      rw [coeff_edgeParityPoly_local] at hc0
      simp [Ne.symm (arcMon_ne_zero j i), Ne.symm (arcMon_ne_zero i j)] at hc0
    · exact ⟨i, j, k, hij, hki, hkj, rfl⟩
  have hTE_mem : ∑ p ∈ TE, p ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G ∪ pathTwoSet G) :=
    Submodule.sum_mem _ fun p hp ↦ by
      obtain ⟨i, j, hij, rfl⟩ := hTE_sub p hp
      exact Submodule.subset_span (.inl (mem_reducedCycleSystemH_iff.mpr
        (.inl ⟨i, j, hij, edgeParityPoly_def i j⟩)))
  let tripleVars : MvPolynomial V (ZMod 2) → Finset V := fun p ↦
    p.support.biUnion Finsupp.support
  have htripleVars : ∀ {i j k : V}, i ≠ j → k ≠ i → k ≠ j →
      tripleVars (X k * sym2EdgePoly s(i, j)) = ({i, j, k} : Finset V) := by
    intro i j k hij hki hkj
    ext v
    simp only [tripleVars, Finset.mem_biUnion, MvPolynomial.mem_support_iff,
      Finsupp.mem_support_iff, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, hm0, hmv⟩
      rw [coeff_x_mul_sym2EdgePoly_local] at hm0
      by_cases hm : m = arcMon k i ∨
          m = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 ∨ m = arcMon k j
      · rcases hm with rfl | rfl | rfl
        · have : v = k ∨ v = i := by
            by_contra hne; push Not at hne
            exact hmv (arcMon_apply_of_ne hne.1.symm hne.2.symm)
          tauto
        · by_contra hne; push Not at hne
          simp [hne.1.symm, hne.2.1.symm, hne.2.2.symm] at hmv
        · have : v = k ∨ v = j := by
            by_contra hne; push Not at hne
            exact hmv (arcMon_apply_of_ne hne.1.symm hne.2.symm)
          tauto
      · push Not at hm; simp [hm.1, hm.2.1, hm.2.2] at hm0
    · have harc : ∀ {a b : V}, a ≠ b → k ≠ a → k ≠ b → s(i, j) = s(a, b) →
          (X k * sym2EdgePoly s(i, j)).coeff (arcMon k a) ≠ 0 :=
        fun {a b} hab hka hkb hsym ↦ by
          rw [hsym, coeff_x_mul_sym2EdgePoly_local]
          have h1 : arcMon k a ≠ Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single k 1 := by
            rw [← tripleMon_eq_sum_three hab hka.symm hkb.symm]
            exact (tripleMon_ne_arcMon hka).symm
          have h2 : arcMon k a ≠ arcMon k b := fun h ↦ hab (arcMon_inj_of_ne hka hkb h).2
          simp [h1, h2]
      rintro (hvi | hvj | hvk)
      · rw [hvi]
        exact ⟨arcMon k i, harc hij hki hkj rfl, by rw [arcMon_apply_snd_of_ne hki]; omega⟩
      · rw [hvj]; exact ⟨arcMon k j, harc hij.symm hkj hki Sym2.eq_swap,
          by rw [arcMon_apply_snd_of_ne hkj]; omega⟩
      · rw [hvk]
        exact ⟨arcMon k i, harc hij hki hkj rfl, by rw [arcMon_apply_fst_of_ne hki]; omega⟩
  rw [← hsum₁, hsplit, ← Finset.sum_fiberwise_of_maps_to
    (s := TM) (t := TM.image tripleVars)
    (fun _ hp ↦ Finset.mem_image_of_mem tripleVars hp) (fun p ↦ p)]
  refine Submodule.add_mem _ hTE_mem (Submodule.sum_mem _ fun S hS ↦ ?_)
  let TS := TM.filter (fun p ↦ tripleVars p = S)
  change ∑ p ∈ TS, p ∈ _
  obtain ⟨p₀, hp₀M, hp₀V⟩ := Finset.mem_image.mp hS
  have hp₀S : p₀ ∈ TS := Finset.mem_filter.mpr ⟨hp₀M, hp₀V⟩
  obtain ⟨i₀, j₀, k₀, hij₀, hki₀, hkj₀, rfl⟩ := hTM_sub p₀ hp₀M
  have hS_eq : ({i₀, j₀, k₀} : Finset V) = S := by
    rw [← hp₀V, htripleVars (G.ne_of_adj hij₀) hki₀ hkj₀]
  have hS_card : S.card = 3 := by
    rw [← hS_eq, Finset.card_insert_of_notMem, Finset.card_pair hkj₀.symm]
    simp [G.ne_of_adj hij₀, hki₀.symm]
  have hTS_even : (TS.card : ZMod 2) = 0 := by
    have hc := congrArg (fun q : MvPolynomial V (ZMod 2) ↦ q.coeff (tripleMon S))
      (hsplit.symm.trans hsum₁)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum, coeff_one] at hc
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h1_0 : (if (0 : V →₀ ℕ) = tripleMon S then (1 : ZMod 2) else 0) = 0 := by
      simp [Ne.symm (tripleMon_ne_zero hSne)]
    have hTE_0 : ∑ p ∈ TE, p.coeff (tripleMon S) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      obtain ⟨i, j, hij, rfl⟩ := hTE_sub p hp
      rw [coeff_edgeParityPoly_local]
      simp [tripleMon_ne_arcMon (G.ne_of_adj hij).symm,
        tripleMon_ne_arcMon (G.ne_of_adj hij), tripleMon_ne_zero hSne]
    have hTM_eq : ∑ p ∈ TM, p.coeff (tripleMon S) = (TS.card : ZMod 2) := by
      have hterm : ∀ p ∈ TM, p.coeff (tripleMon S) = if p ∈ TS then (1 : ZMod 2) else 0 := by
        intro p hp
        obtain ⟨i, j, k, hij, hki, hkj, rfl⟩ := hTM_sub p hp
        rw [coeff_x_mul_sym2EdgePoly_local]
        have h1 : tripleMon S ≠ arcMon k i := tripleMon_ne_arcMon hki
        have h2 : tripleMon S ≠ arcMon k j := tripleMon_ne_arcMon hkj
        simp only [h1, h2, ite_false, zero_add, add_zero]
        rw [← tripleMon_eq_sum_three (G.ne_of_adj hij) hki.symm hkj.symm]
        have hmem : X k * sym2EdgePoly s(i, j) ∈ TS ↔ tripleMon S = tripleMon {i, j, k} := by
          simp only [TS, Finset.mem_filter, hp, true_and, htripleVars (G.ne_of_adj hij) hki hkj]
          exact ⟨fun heq ↦ congrArg tripleMon heq.symm, fun heq ↦ (tripleMon_inj heq).symm⟩
        simp only [hmem.symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      have hfilter : TM.filter (fun p ↦ p ∈ TS) = TS := by ext p; simp [TS]
      rw [hfilter]
    rw [h1_0, hTE_0, hTM_eq, zero_add] at hc
    exact hc
  let apex : MvPolynomial V (ZMod 2) → V := fun p ↦
    if h : ∃ k i j : V, G.Adj i j ∧ k ≠ i ∧ k ≠ j ∧ p = X k * sym2EdgePoly s(i, j)
    then Classical.choose h else i₀
  have hapex_spec : ∀ p ∈ TS,
      ∃ i j : V, G.Adj i j ∧ apex p ≠ i ∧ apex p ≠ j ∧
        p = X (apex p) * sym2EdgePoly s(i, j) ∧ ({i, j, apex p} : Finset V) = S := by
    intro p hp
    obtain ⟨i, j, k, hij, hki, hkj, hpeq0⟩ := hTM_sub p (Finset.mem_filter.mp hp).1
    have hex : ∃ k' i' j' : V, G.Adj i' j' ∧ k' ≠ i' ∧ k' ≠ j' ∧
        p = X k' * sym2EdgePoly s(i', j') := ⟨k, i, j, hij, hki, hkj, hpeq0⟩
    obtain ⟨i', j', hij', hk'i', hk'j', hpeq⟩ := Classical.choose_spec hex
    have hap : apex p = Classical.choose hex := dite_eq_left hex
    rw [← hap] at hk'i' hk'j' hpeq
    refine ⟨i', j', hij', hk'i', hk'j', hpeq, ?_⟩
    have htr := (Finset.mem_filter.mp hp).2
    conv_lhs at htr => rw [hpeq]
    rwa [htripleVars (G.ne_of_adj hij') hk'i' hk'j'] at htr
  have hapex_maps : Set.MapsTo apex TS S := fun p hp ↦ by
    obtain ⟨i, j, _, _, _, _, hset⟩ := hapex_spec p hp
    rw [← hset]; simp
  have hapex_inj : Set.InjOn apex TS := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨i₁, j₁, hij₁, hki₁, hkj₁, hp₁eq, hs₁⟩ := hapex_spec p₁ hp₁
    obtain ⟨i₂, j₂, hij₂, hki₂, hkj₂, hp₂eq, hs₂⟩ := hapex_spec p₂ hp₂
    rw [← heq] at hki₂ hkj₂ hp₂eq hs₂
    have hpair1 := finset_triple_erase hki₁ hkj₁ hs₁
    have hpair2 := finset_triple_erase hki₂ hkj₂ hs₂
    rcases (finset_pair_eq_iff (G.ne_of_adj hij₁)).mp (hpair1.trans hpair2.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp₁eq.trans hp₂eq.symm
    · rw [Sym2.eq_swap] at hp₂eq; exact hp₁eq.trans hp₂eq.symm
  have hTS_le3 : TS.card ≤ 3 :=
    (Finset.card_le_card_of_injOn apex hapex_maps hapex_inj).trans_eq hS_card
  have hTS_pos : 0 < TS.card := Finset.card_pos.mpr ⟨_, hp₀S⟩
  have hTS_mod : TS.card % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff TS.card 2).mp hTS_even)
  have hTS_two : TS.card = 2 := by omega
  obtain ⟨p₁, p₂, hp12, hTS_eq⟩ := Finset.card_eq_two.mp hTS_two
  have hp₁S : p₁ ∈ TS := hTS_eq ▸ Finset.mem_insert_self p₁ {p₂}
  have hp₂S : p₂ ∈ TS := hTS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
  obtain ⟨i₁, j₁, k₁, hij₁, hki₁, hkj₁, rfl⟩ := hTM_sub p₁ (Finset.mem_filter.mp hp₁S).1
  obtain ⟨i₂, j₂, k₂, hij₂, hki₂, hkj₂, rfl⟩ := hTM_sub p₂ (Finset.mem_filter.mp hp₂S).1
  have hs₁ : ({i₁, j₁, k₁} : Finset V) = S := by
    rw [← (Finset.mem_filter.mp hp₁S).2, htripleVars (G.ne_of_adj hij₁) hki₁ hkj₁]
  have hs₂ : ({i₂, j₂, k₂} : Finset V) = S := by
    rw [← (Finset.mem_filter.mp hp₂S).2, htripleVars (G.ne_of_adj hij₂) hki₂ hkj₂]
  have hk12 : k₁ ≠ k₂ := by
    intro hkeq; subst hkeq
    have hp1' := finset_triple_erase hki₁ hkj₁ hs₁
    have hp2' := finset_triple_erase hki₂ hkj₂ hs₂
    rcases (finset_pair_eq_iff (G.ne_of_adj hij₁)).mp (hp1'.trans hp2'.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp12 rfl
    · exact hp12 (by rw [Sym2.eq_swap])
  have hmid_step : ∀ {a : V}, G.Adj a k₂ → a ≠ k₁ →
      ({a, k₂, k₁} : Finset V) = S →
      ∃ m : V, G.Adj k₁ m ∧ G.Adj m k₂ ∧
        X k₁ * sym2EdgePoly s(a, k₂) + X k₂ * sym2EdgePoly s(i₂, j₂) =
          pathTwoPoly k₁ m k₂ + edgeParityPoly m k₂ := by
    intro a hak2 _ hSab
    have hSab' : ({a, k₁, k₂} : Finset V) = S := by
      rw [← hSab]; ext v; simp; tauto
    have hs := (finset_triple_erase hki₂ hkj₂ hs₂).trans
      (finset_triple_erase (G.ne_of_adj hak2).symm hk12.symm hSab').symm
    have hadj_ak1 : G.Adj k₁ a := by
      rcases (finset_pair_eq_iff (G.ne_of_adj hij₂)).mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hij₂.symm
      · exact hij₂
    refine ⟨a, hadj_ak1, hak2, ?_⟩
    have hsym : s(i₂, j₂) = s(a, k₁) := by
      rcases (finset_pair_eq_iff (G.ne_of_adj hij₂)).mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    rw [hsym, Sym2.eq_swap (a := a) (b := k₁),
      pathTwoPoly_eq_sym2, add_assoc, mvPoly_add_self, add_zero]
  have hk2_mem : k₂ ∈ ({i₁, j₁, k₁} : Finset V) := by rw [hs₁, ← hs₂]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk2_mem
  have hmid : ∃ m : V, G.Adj k₁ m ∧ G.Adj m k₂ ∧
      X k₁ * sym2EdgePoly s(i₁, j₁) + X k₂ * sym2EdgePoly s(i₂, j₂) =
        pathTwoPoly k₁ m k₂ + edgeParityPoly m k₂ := by
    rcases hk2_mem with rfl | rfl | hk21
    · rw [Sym2.eq_swap (a := k₂) (b := j₁)]
      exact hmid_step hij₁.symm hkj₁.symm (by rw [← hs₁]; ext v; simp; tauto)
    · exact hmid_step hij₁ hki₁.symm hs₁
    · exact absurd hk21 hk12.symm
  obtain ⟨m, hk1m, hmk2, hsum_eq⟩ := hmid
  rw [hTS_eq, Finset.sum_pair hp12, hsum_eq]
  refine Submodule.add_mem _ ?_ (Submodule.subset_span (.inl (mem_reducedCycleSystemH_iff.mpr
    (.inl ⟨m, k₂, hmk2, edgeParityPoly_def m k₂⟩))))
  by_cases hk12_adj : G.Adj k₁ k₂
  · rw [pathTwoPoly_def]
    refine Submodule.add_mem _ ?_ (Submodule.subset_span (.inl (mem_reducedCycleSystemH_iff.mpr
      (.inl ⟨k₁, k₂, hk12_adj, edgeParityPoly_def k₁ k₂⟩))))
    exact Submodule.subset_span (.inl (mem_reducedCycleSystemH_iff.mpr
      (.inr (.inl ⟨k₁, m, k₂, isOrientedPartialThreeCycle_iff.mpr
        ⟨hk1m, hmk2, hk12_adj.symm⟩, rfl⟩))))
  · exact Submodule.subset_span (.inr ⟨k₁, m, k₂, hk1m, hmk2, hk12, hk12_adj, rfl⟩)

private lemma span_H_of_span_H_union_pathTwo (G : SimpleGraph V)
    (hHP : (1 : MvPolynomial V (ZMod 2)) ∈
      Submodule.span (ZMod 2) (reducedCycleSystemH G ∪ pathTwoSet G)) :
    (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G) := by
  classical
  obtain ⟨T₂, hT₂, hsum₂⟩ := mem_span_zmod2_iff_exists_finset_sum.mp hHP
  let TH := T₂.filter (fun p ↦ p ∈ reducedCycleSystemH G)
  let TP := T₂.filter (fun p ↦ p ∉ reducedCycleSystemH G)
  have hsplit : ∑ p ∈ T₂, p = (∑ p ∈ TH, p) + ∑ p ∈ TP, p :=
    (Finset.sum_filter_add_sum_filter_not T₂ (fun p ↦ p ∈ reducedCycleSystemH G)
      (fun p ↦ p)).symm
  have hTH_mem : ∑ p ∈ TH, p ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G) :=
    Submodule.sum_mem _ fun p hp ↦ Submodule.subset_span (Finset.mem_filter.mp hp).2
  have hTP_sub : ∀ p ∈ TP, p ∈ pathTwoSet G := fun p hp ↦ by
    rcases hT₂ (Finset.mem_filter.mp hp).1 with hH | hP
    · exact absurd hH (Finset.mem_filter.mp hp).2
    · exact hP
  let nonEdgeSet : MvPolynomial V (ZMod 2) → Finset V := fun p ↦
    let verts := p.support.biUnion Finsupp.support
    verts.filter fun v ↦
      ∃ w ∈ verts, v ≠ w ∧ ¬ G.Adj v w ∧ p.coeff (arcMon v w) = 1
  have hnonEdgeSet : ∀ {i j k : V}, G.Adj i j → G.Adj j k → i ≠ k → ¬ G.Adj i k →
      nonEdgeSet (pathTwoPoly i j k) = ({i, k} : Finset V) := by
    intro i j k hij hjk hik hnik
    have hij' : i ≠ j := G.ne_of_adj hij
    have hjk' : j ≠ k := G.ne_of_adj hjk
    have hcik : (pathTwoPoly i j k).coeff (arcMon i k) = 1 := by
      rw [coeff_pathTwoPoly]
      have h1 : arcMon i k ≠ arcMon i j := fun h ↦ hjk' (arcMon_inj_of_ne hik hij' h).2.symm
      have h2 : arcMon i k ≠ arcMon j k := fun h ↦ hij' (arcMon_inj_of_ne hik hjk' h).1
      have h3 : arcMon i k ≠ arcMon k i := fun h ↦ hik (arcMon_inj_of_ne hik hik.symm h).1
      simp [h1, h2, h3, arcMon_ne_zero i k]
    have hcki : (pathTwoPoly i j k).coeff (arcMon k i) = 1 := by
      rw [coeff_pathTwoPoly]
      have h1 : arcMon k i ≠ arcMon i j := fun h ↦ hik (arcMon_inj_of_ne hik.symm hij' h).1.symm
      have h2 : arcMon k i ≠ arcMon j k := fun h ↦ hik (arcMon_inj_of_ne hik.symm hjk' h).2
      have h3 : arcMon k i ≠ arcMon i k := fun h ↦ hik (arcMon_inj_of_ne hik.symm hik h).1.symm
      simp [h1, h2, h3, arcMon_ne_zero k i]
    have hi_mem : i ∈ (pathTwoPoly i j k).support.biUnion Finsupp.support := by
      rw [Finset.mem_biUnion]
      refine ⟨arcMon i k, MvPolynomial.mem_support_iff.mpr (by rw [hcik]; decide), ?_⟩
      rw [Finsupp.mem_support_iff, arcMon_apply_fst_of_ne hik]; omega
    have hk_mem : k ∈ (pathTwoPoly i j k).support.biUnion Finsupp.support := by
      rw [Finset.mem_biUnion]
      refine ⟨arcMon i k, MvPolynomial.mem_support_iff.mpr (by rw [hcik]; decide), ?_⟩
      rw [Finsupp.mem_support_iff, arcMon_apply_snd_of_ne hik]; omega
    ext v
    simp only [nonEdgeSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, w, _, hvw, hnvw, hc⟩
      rw [coeff_pathTwoPoly] at hc
      have h1 : arcMon v w ≠ arcMon i j := fun h ↦ by
        obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hvw hij' h; exact hnvw hij
      have h2 : arcMon v w ≠ arcMon j k := fun h ↦ by
        obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hvw hjk' h; exact hnvw hjk
      simp only [h1, h2, arcMon_ne_zero v w, ite_false, zero_add, add_zero] at hc
      by_cases hki : arcMon v w = arcMon k i
      · obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hvw hik.symm hki; exact .inr rfl
      · by_cases hik' : arcMon v w = arcMon i k
        · obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hvw hik hik'; exact .inl rfl
        · simp [hki, hik'] at hc
    · rintro (hvi | hvk)
      · rw [hvi]; exact ⟨hi_mem, k, hk_mem, hik, hnik, hcik⟩
      · rw [hvk]; exact ⟨hk_mem, i, hi_mem, hik.symm, fun h ↦ hnik h.symm, hcki⟩
  rw [← hsum₂, hsplit, ← Finset.sum_fiberwise_of_maps_to
    (s := TP) (t := TP.image nonEdgeSet)
    (fun _ hp ↦ Finset.mem_image_of_mem nonEdgeSet hp) (fun p ↦ p)]
  refine Submodule.add_mem _ hTH_mem (Submodule.sum_mem _ fun E hE ↦ ?_)
  let TPE := TP.filter (fun p ↦ nonEdgeSet p = E)
  change ∑ p ∈ TPE, p ∈ _
  obtain ⟨p₀, hp₀P, hp₀V⟩ := Finset.mem_image.mp hE
  obtain ⟨i₀, j₀, k₀, hij₀, hjk₀, hik₀, hnik₀, rfl⟩ := hTP_sub p₀ hp₀P
  have hE_eq : ({i₀, k₀} : Finset V) = E := by
    rw [← hp₀V, hnonEdgeSet hij₀ hjk₀ hik₀ hnik₀]
  have hnot_arc : ∀ {u v : V}, G.Adj u v → arcMon i₀ k₀ ≠ arcMon u v := fun {u v} huv h ↦ by
    obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hik₀ (G.ne_of_adj huv) h
    exact hnik₀ huv
  have hTPE_even : (TPE.card : ZMod 2) = 0 := by
    have hc := congrArg (fun q : MvPolynomial V (ZMod 2) ↦ q.coeff (arcMon i₀ k₀))
      (hsplit.symm.trans hsum₂)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum, coeff_one] at hc
    have h1_0 : (if (0 : V →₀ ℕ) = arcMon i₀ k₀ then (1 : ZMod 2) else 0) = 0 := by
      simp [Ne.symm (arcMon_ne_zero i₀ k₀)]
    have hTH_0 : ∑ p ∈ TH, p.coeff (arcMon i₀ k₀) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rcases mem_reducedCycleSystemH_iff.mp (Finset.mem_filter.mp hp).2 with
          ⟨u, v, huv, rfl⟩ | ⟨u, v, w, h3, rfl⟩ | ⟨u, v, w, z, h4, rfl⟩
      · rw [← edgeParityPoly_def, coeff_edgeParityPoly_local]
        simp [hnot_arc huv.symm, hnot_arc huv, arcMon_ne_zero]
      · have h3' := isOrientedPartialThreeCycle_iff.mp h3
        rw [coeff_partialThreePoly]
        simp [hnot_arc h3'.1, hnot_arc h3'.2.1]
      · have h4' := isOrientedChordlessFourCycle_iff.mp h4
        rw [coeff_chordlessFourPoly]
        simp [hnot_arc h4'.1, hnot_arc h4'.2.1, hnot_arc h4'.2.2.1, hnot_arc h4'.2.2.2.1]
    have hTP_eq : ∑ p ∈ TP, p.coeff (arcMon i₀ k₀) = (TPE.card : ZMod 2) := by
      have hterm : ∀ p ∈ TP, p.coeff (arcMon i₀ k₀) = if p ∈ TPE then (1 : ZMod 2) else 0 := by
        intro p hp
        obtain ⟨i, j, k, hij, hjk, hik, hnik, rfl⟩ := hTP_sub p hp
        rw [coeff_pathTwoPoly]
        simp only [hnot_arc hij, hnot_arc hjk, arcMon_ne_zero i₀ k₀, ite_false, zero_add, add_zero]
        have hpair : ({i, k} : Finset V) = ({i₀, k₀} : Finset V) ↔
            arcMon i₀ k₀ = arcMon k i ∨ arcMon i₀ k₀ = arcMon i k := by
          rw [finset_pair_eq_iff hik]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact .inr rfl
            · exact .inl rfl
          · rintro (h | h)
            · obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hik₀ hik.symm h; exact .inr ⟨rfl, rfl⟩
            · obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne hik₀ hik h; exact .inl ⟨rfl, rfl⟩
        have hmem : pathTwoPoly i j k ∈ TPE ↔ ({i, k} : Finset V) = ({i₀, k₀} : Finset V) := by
          simp only [TPE, Finset.mem_filter, hp, true_and, hnonEdgeSet hij hjk hik hnik, hE_eq]
        by_cases hpc : ({i, k} : Finset V) = ({i₀, k₀} : Finset V)
        · simp only [hmem.mpr hpc, ite_true]
          rcases hpair.mp hpc with hki | hik'
          · have hne : arcMon k i ≠ arcMon i k := fun h ↦
              hik (arcMon_inj_of_ne hik.symm hik h).1.symm
            simp [hki, hne]
          · have hne : arcMon i k ≠ arcMon k i := fun h ↦
              hik (arcMon_inj_of_ne hik hik.symm h).1
            simp [hik', hne]
        · have hnot := mt hpair.mpr hpc
          push Not at hnot
          simp [mt hmem.mp hpc, hnot.1, hnot.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      have hfilter : TP.filter (fun p ↦ p ∈ TPE) = TPE := by ext p; simp [TPE]
      rw [hfilter]
    rw [h1_0, hTH_0, hTP_eq, zero_add] at hc
    exact hc
  have hsum_zero : ∑ _p ∈ TPE, pathTwoPoly i₀ j₀ k₀ = 0 := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2), hTPE_even, zero_smul]
  have hsum_shift : ∑ p ∈ TPE, p = ∑ p ∈ TPE, (p + pathTwoPoly i₀ j₀ k₀) := by
    rw [Finset.sum_add_distrib, hsum_zero, add_zero]
  rw [hsum_shift]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  obtain ⟨i, j, k, hij, hjk, hik, hnik, rfl⟩ := hTP_sub p (Finset.mem_filter.mp hp).1
  have hpair : ({i, k} : Finset V) = ({i₀, k₀} : Finset V) := by
    rw [← hnonEdgeSet hij hjk hik hnik, (Finset.mem_filter.mp hp).2, hE_eq]
  have hrev_mem : ∀ j' : V, G.Adj i₀ j' → G.Adj j' k₀ →
      pathTwoPoly k₀ j' i₀ + pathTwoPoly i₀ j₀ k₀ ∈
        Submodule.span (ZMod 2) (reducedCycleSystemH G) := by
    intro j' hij' hj'k0
    have hsum_p : pathTwoPoly k₀ j' i₀ + pathTwoPoly i₀ j₀ k₀ =
        X i₀ * X j₀ ^ 2 + X j₀ * X k₀ ^ 2 + X k₀ * X j' ^ 2 + X j' * X i₀ ^ 2 := by
      rw [pathTwoPoly_def, pathTwoPoly_def, edgeParityPoly_comm k₀ i₀]
      calc
        X k₀ * X j' ^ 2 + X j' * X i₀ ^ 2 + edgeParityPoly i₀ k₀ +
            (X i₀ * X j₀ ^ 2 + X j₀ * X k₀ ^ 2 + edgeParityPoly i₀ k₀)
            = (X i₀ * X j₀ ^ 2 + X j₀ * X k₀ ^ 2 + X k₀ * X j' ^ 2 + X j' * X i₀ ^ 2) +
                2 * edgeParityPoly i₀ k₀ := by ring
        _ = X i₀ * X j₀ ^ 2 + X j₀ * X k₀ ^ 2 + X k₀ * X j' ^ 2 + X j' * X i₀ ^ 2 := by
            rw [mvPoly_two_mul, add_zero]
    by_cases hjj₀ : j' = j₀
    · subst hjj₀
      rw [add_comm, pathTwoPoly_add_reverse]
      exact Submodule.add_mem _
        (Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
          (.inl ⟨i₀, j', hij₀, edgeParityPoly_def i₀ j'⟩)))
        (Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
          (.inl ⟨j', k₀, hjk₀, edgeParityPoly_def j' k₀⟩)))
    · by_cases hadj : G.Adj j₀ j'
      · have hid : pathTwoPoly k₀ j' i₀ + pathTwoPoly i₀ j₀ k₀ =
            (X i₀ * X j₀ ^ 2 + X j₀ * X j' ^ 2) +
            (X j₀ * X k₀ ^ 2 + X k₀ * X j' ^ 2) +
            (X i₀ * X j' ^ 2 + X j' * X j₀ ^ 2) +
            edgeParityPoly j₀ j' + edgeParityPoly i₀ j' := by
          rw [hsum_p, edgeParityPoly_def, edgeParityPoly_def]
          calc
            X i₀ * X j₀ ^ 2 + X j₀ * X k₀ ^ 2 + X k₀ * X j' ^ 2 + X j' * X i₀ ^ 2
                = (X i₀ * X j₀ ^ 2 + X j₀ * X k₀ ^ 2 + X k₀ * X j' ^ 2 + X j' * X i₀ ^ 2) +
                    2 * (X j₀ * X j' ^ 2 + X j' * X j₀ ^ 2 + X i₀ * X j' ^ 2 + 1) := by
                    rw [mvPoly_two_mul, add_zero]
            _ = _ := by ring
        rw [hid]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
        · exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
            (.inr (.inl ⟨i₀, j₀, j', isOrientedPartialThreeCycle_iff.mpr
              ⟨hij₀, hadj, hij'.symm⟩, rfl⟩)))
        · exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
            (.inr (.inl ⟨j₀, k₀, j', isOrientedPartialThreeCycle_iff.mpr
              ⟨hjk₀, hj'k0.symm, hadj.symm⟩, rfl⟩)))
        · exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
            (.inr (.inl ⟨i₀, j', j₀, isOrientedPartialThreeCycle_iff.mpr
              ⟨hij', hadj.symm, hij₀.symm⟩, rfl⟩)))
        · exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
            (.inl ⟨j₀, j', hadj, edgeParityPoly_def j₀ j'⟩))
        · exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
            (.inl ⟨i₀, j', hij', edgeParityPoly_def i₀ j'⟩))
      · rw [hsum_p]
        exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
          (.inr (.inr ⟨i₀, j₀, k₀, j', isOrientedChordlessFourCycle_iff.mpr
            ⟨hij₀, hjk₀, hj'k0.symm, hij'.symm, hik₀, Ne.symm hjj₀, hnik₀, hadj⟩, rfl⟩)))
  rcases (finset_pair_eq_iff hik).mp hpair with ⟨hi0, hk0⟩ | ⟨hi0, hk0⟩
  · rw [hi0] at hij; rw [hk0] at hjk; rw [hi0, hk0]
    have hflip : pathTwoPoly i₀ j k₀ + pathTwoPoly i₀ j₀ k₀ =
        (pathTwoPoly k₀ j i₀ + pathTwoPoly i₀ j₀ k₀) +
          edgeParityPoly i₀ j + edgeParityPoly j k₀ := by
      have hr := pathTwoPoly_add_reverse i₀ j k₀
      calc
        pathTwoPoly i₀ j k₀ + pathTwoPoly i₀ j₀ k₀
            = (pathTwoPoly i₀ j k₀ + pathTwoPoly k₀ j i₀) +
                (pathTwoPoly k₀ j i₀ + pathTwoPoly i₀ j₀ k₀) := by
                rw [add_assoc, ← add_assoc (pathTwoPoly k₀ j i₀), mvPoly_add_self, zero_add]
        _ = (edgeParityPoly i₀ j + edgeParityPoly j k₀) +
              (pathTwoPoly k₀ j i₀ + pathTwoPoly i₀ j₀ k₀) := by rw [hr]
        _ = (pathTwoPoly k₀ j i₀ + pathTwoPoly i₀ j₀ k₀) +
              edgeParityPoly i₀ j + edgeParityPoly j k₀ := by abel
    rw [hflip]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hrev_mem j hij hjk)
      (Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
        (.inl ⟨i₀, j, hij, edgeParityPoly_def i₀ j⟩))))
      (Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr
        (.inl ⟨j, k₀, hjk, edgeParityPoly_def j k₀⟩)))
  · rw [hi0] at hij; rw [hk0] at hjk; rw [hi0, hk0]
    exact hrev_mem j hjk.symm hij.symm

/-- **Lemma `lem:deg1equiv` (`ejc.tex:403–513`)**: over `ZMod 2`, the constant `1` lies in the
linear span of the degree-1 3-coloring generator system `threeColorSystemF2 G` if and only if it
lies in the linear span of the reduced cycle-cover system `reducedCycleSystemH G`. -/
theorem lem_deg1equiv (G : SimpleGraph V) :
    (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (threeColorSystemF2 G) ↔
      (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G) :=
  ⟨fun hF ↦ span_H_of_span_H_union_pathTwo G (span_H_union_pathTwo_of_span_F G hF),
    fun hH ↦ reducedCycleSystemH_le_span_F G hH⟩

end LemDeg1Equiv

/-! ### 3. Main Characterization `thm:non3color` (`ejc.tex:284–299`) -/

section MainTheorem

variable {V : Type*}

/-- **Theorem `thm:non3color` (`ejc.tex:284–299`)**: a finite simple graph `G` has a degree-1
Nullstellensatz certificate of non-3-colorability over `ZMod 2` if and only if it satisfies the
cycle-cover parity condition `HasCycleCoverParityCond G`. -/
theorem thm_non3color [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    HasDegOneNullstellensatzCert G ↔ HasCycleCoverParityCond G :=
  (mem_span_threeColorSystemF2_iff_hasDegOneCert G).symm.trans
    ((lem_deg1equiv G).trans (lem_deg1equiv2 G).symm)

/-- Any finite simple graph satisfying `HasCycleCoverParityCond G` is not 3-colorable. -/
theorem not_colorable_of_hasCycleCoverParityCond [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (h : HasCycleCoverParityCond G) : ¬ G.Colorable 3 :=
  not_colorable_of_hasDegOneCert ((thm_non3color G).mpr h)

end MainTheorem

end Papers.arxiv_1002_4435
