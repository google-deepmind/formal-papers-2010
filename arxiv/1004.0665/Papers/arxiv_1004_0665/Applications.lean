/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.MainTheorem
public import Papers.arxiv_1004_0665.Subfactor.PrincipalGraph
public import Papers.arxiv_1004_0665.Graph.Heights
public import Papers.arxiv_1004_0665.Graph.Examples.ThreeFamilies

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Vieta
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import TauCeti.RingTheory.Semisimple.Star
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Applications to fusion categories and subfactors

The three applications stated in the introduction of the paper, deduced from the arithmetic
Theorem 1.0.5 (`house_classification_of_lt`) and Theorem 1.0.6
(`isDynkinAD_or_adjSpectralRadius_sq_not_abelian`).

All three depend on the theorem of Etingof–Nikshych–Ostrik (Theorem 3.0.6), which is not
formalized: it appears as the hypothesis `ENOCyclotomic C`. Subfactors appear through the
structure `FiniteDepthSubfactorData`; see `Subfactor/PrincipalGraph.lean` for what that structure
does and does not capture.

## Main results

* `frobeniusPerronDim_mem_exceptionalSmallHouses`: Theorem 1.0.1. A Frobenius–Perron dimension in
  `(2, 76/33]` is one of the
  five numbers in `exceptionalSmallHouses`.
* `isDynkinAD_or_not_isPrincipalGraph_extendGraph`: Theorem 1.0.3. For a connected graph `Γ` with a
  marked vertex, all but
  finitely many members of the family `Γ_n` are either `A_n`, `D_n`, or not the principal graph
  of a finite-depth subfactor.
* `FiniteDepthSubfactorData.index_eq_of_four_lt_of_lt`: Theorem 1.0.8. The index of a finite-depth
  subfactor in `(4, 4 + 10/33)` is
  `3 + 2 cos(2π/7)` or `(5 + √13)/2`.
* `not_isPrincipalGraph_gamma1`, `not_isPrincipalGraph_gamma2`, `not_isPrincipalGraph_gamma3`:
  Corollary 10.1.10 for the three families of Example 10.1.9.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory SimpleGraph TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

/-! ### Theorem 1.0.1: small Frobenius–Perron dimensions -/

private lemma not_isIntegral_76_div_33 : ¬ IsIntegral ℤ ((76 / 33 : ℝ) : ℂ) := by
  intro ⟨p, hpm, hpe⟩
  have hrat_eq : ((76 / 33 : ℚ) : ℂ) = ((76 / 33 : ℝ) : ℂ) := by push_cast; rfl
  rw [← hrat_eq] at hpe
  have hintQ : IsIntegral ℤ (76 / 33 : ℚ) := ⟨p, hpm, (algebraMap ℚ ℂ).injective <| by
    have hpe' : Polynomial.eval₂ ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))
        (algebraMap ℚ ℂ (76 / 33 : ℚ)) p = 0 := hpe
    rw [← Polynomial.hom_eval₂] at hpe'; simpa using hpe'⟩
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have hk' : (k : ℚ) = 76 / 33 := by simpa using hk
  have : (33 * k : ℤ) = 76 := by exact_mod_cast (by linarith : (33 * k : ℚ) = 76)
  omega

/-- **Theorem 1.0.1 (`theorem:fusion`)**: let `C` be a fusion category over `ℂ` satisfying the
conclusion of Etingof–Nikshych–Ostrik's theorem (`ENOCyclotomic C`). If `X : C` has
`2 < FP(X) ≤ 76/33`, then `FP(X)` is one of `(√7 + √3)/2`, `√5`, `1 + 2 cos(2π/7)`,
`(1 + √5)/√2`, `(1 + √13)/2`. -/
theorem frobeniusPerronDim_mem_exceptionalSmallHouses {C : Type u} [Category.{v} C] [Abelian C]
    [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
    (hgt :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      2 < TauCeti.frobeniusPerronDim.{w} ℂ X)
    (hle :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      TauCeti.frobeniusPerronDim.{w} ℂ X ≤ 76 / 33) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    TauCeti.frobeniusPerronDim.{w} ℂ X ∈ exceptionalSmallHouses := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have hcyc := hENO.frobeniusPerronDim_isCyclotomicInt X
  have hne : TauCeti.frobeniusPerronDim.{w} ℂ X ≠ 76 / 33 := fun heq =>
    not_isIntegral_76_div_33 (heq ▸ hcyc.isIntegral)
  have hho := hENO.house_frobeniusPerronDim X
  have hres := house_mem_exceptionalSmallHouses hcyc (Complex.ofReal_im _)
    (by rwa [hho]) (by rw [hho]; exact lt_of_le_of_ne hle hne)
  rwa [hho] at hres

/-! ### Theorem 1.0.8: small indices of finite-depth subfactors

Three of the five exceptional values `β` have `-β` as a Galois conjugate. If `α = β + 2` were an
index then every conjugate of `α` would be nonnegative, which rules those three out. -/

private lemma exists_rat_eq_sum_conjFinset {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    ∃ q : ℚ, (q : ℂ) = ∑ r ∈ conjFinset β, r := by
  let f : ℚ[X] := minpoly ℚ β
  let fC : ℂ[X] := f.map (algebraMap ℚ ℂ)
  have hfC_monic : fC.Monic := (minpoly.monic hβ.isIntegral).map _
  have hdeg : fC.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective f
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hβ.isIntegral
  have hnodup : fC.roots.Nodup :=
    Polynomial.nodup_roots (minpoly.irreducible hβ.isIntegral).separable.map
  have hcf : conjFinset β = fC.roots.toFinset := by
    ext r; rw [mem_conjFinset_iff hβ, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hβ.isIntegral)),
      Polynomial.mem_rootSet, Polynomial.IsRoot, Polynomial.eval_map]
    exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero hβ.isIntegral, h⟩⟩
  have hcard : fC.roots.card = fC.natDegree := by
    rw [hdeg, ← card_conjFinset hβ, hcf, Multiset.toFinset_card_of_nodup hnodup]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard (Nat.sub_le fC.natDegree 1)
  rw [show fC.natDegree - (fC.natDegree - 1) = 1 by omega, hfC_monic.leadingCoeff, one_mul, pow_one,
    show fC.roots.esymm 1 = fC.roots.sum by simp [Multiset.esymm, Multiset.powersetCard_one]]
    at hvieta
  refine ⟨-(f.coeff (f.natDegree - 1)), ?_⟩
  have hsum_eq : ∑ r ∈ fC.roots.toFinset, r = fC.roots.sum := by
    change (fC.roots.toFinset.val.map id).sum = fC.roots.sum
    rw [Multiset.toFinset_val, hnodup.dedup, Multiset.map_id]
  rw [hcf, hsum_eq]; push_cast
  rw [← show fC.coeff (fC.natDegree - 1) = ((f.coeff (f.natDegree - 1) : ℚ) : ℂ) by
    rw [hdeg]; simp [fC], hvieta]; ring

private lemma neg_mem_rootSet_of_biquadratic {β γ : ℝ} {a b : ℚ} (hb : b ≠ 0)
    (hsum : β ^ 2 + γ ^ 2 = (a : ℝ)) (hprod : β ^ 2 * γ ^ 2 = (b : ℝ))
    (hγ0 : γ ≠ 0) (hβ_irr : ∀ q : ℚ, (q : ℝ) ≠ β)
    (hadd_irr : ∀ q : ℚ, (q : ℝ) ≠ β + γ) (hsub_irr : ∀ q : ℚ, (q : ℝ) ≠ β - γ) :
    (-(β : ℂ)) ∈ (minpoly ℚ (β : ℂ)).rootSet ℂ := by
  let p : ℚ[X] := Polynomial.X ^ 4 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b
  have hp : p.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) *
      (Polynomial.X - Polynomial.C (γ : ℂ)) * (Polynomial.X + Polynomial.C (γ : ℂ)) := by
    have hs : (β : ℂ) ^ 2 + (γ : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast hsum
    have hpr : (β : ℂ) ^ 2 * (γ : ℂ) ^ 2 = (b : ℂ) := by exact_mod_cast hprod
    have hfact : (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) *
        (Polynomial.X - Polynomial.C (γ : ℂ)) * (Polynomial.X + Polynomial.C (γ : ℂ)) =
        Polynomial.X ^ 4 - Polynomial.C ((β : ℂ) ^ 2 + (γ : ℂ) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((β : ℂ) ^ 2 * (γ : ℂ) ^ 2) := by simp only [map_add, map_mul, map_pow]; ring
    rw [hfact, hs, hpr]; simp [p]
  have hβ : IsAlgebraic ℚ (β : ℂ) := ⟨p, fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [p, hb] at this,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp⟩
  by_contra hnot
  have hdvd : minpoly ℚ (β : ℂ) ∣ p := minpoly.dvd ℚ (β : ℂ) (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp)
  have hsub : ∀ r ∈ conjFinset (β : ℂ), r = (β : ℂ) ∨ r = (γ : ℂ) ∨ r = -(γ : ℂ) := by
    intro r hr
    have hr_root := (mem_conjFinset_iff hβ).mp hr
    have hrp : Polynomial.aeval r p = 0 := by
      rcases hdvd with ⟨q, hq⟩; rw [hq, map_mul, (Polynomial.mem_rootSet.mp hr_root).2, zero_mul]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp] at hrp
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hrp
    rcases hrp with ((h1 | h2) | h3) | h4
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact absurd (eq_neg_of_add_eq_zero_left h2 ▸ hr_root) hnot
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4))
  have hβ_mem := self_mem_conjFinset hβ
  have hγ_ne : (γ : ℂ) ≠ (β : ℂ) := fun h => hsub_irr 0 (by simp [Complex.ofReal_injective h])
  have hng_ne : -(γ : ℂ) ≠ (β : ℂ) := fun h =>
    hadd_irr 0 (by have : -γ = β := Complex.ofReal_injective (by simpa using h); simp; linarith)
  have hgn : (γ : ℂ) ≠ -(γ : ℂ) := fun h =>
    hγ0 (by have : γ = -γ := Complex.ofReal_injective (by simpa using h); linarith)
  obtain ⟨q, hq⟩ := exists_rat_eq_sum_conjFinset hβ
  by_cases h1 : (γ : ℂ) ∈ conjFinset (β : ℂ) <;> by_cases h2 : -(γ : ℂ) ∈ conjFinset (β : ℂ)
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ), (γ : ℂ), -(γ : ℂ)} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hsub r, by rintro (rfl | rfl | rfl) <;> assumption⟩
    rw [hEq, Finset.sum_insert (by simp [hγ_ne.symm, hng_ne.symm]), Finset.sum_pair hgn] at hq
    exact hβ_irr q (Complex.ofReal_injective (by simpa [add_neg_cancel_comm_assoc] using hq))
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ), (γ : ℂ)} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hr => (hsub r hr).elim Or.inl ?_, by rintro (rfl | rfl) <;> assumption⟩
      exact fun h => h.elim Or.inr (fun e => absurd (e ▸ hr) h2)
    rw [hEq, Finset.sum_pair hγ_ne.symm] at hq
    exact hadd_irr q (Complex.ofReal_injective (by push_cast at hq ⊢; exact hq))
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ), -(γ : ℂ)} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hr => (hsub r hr).elim Or.inl ?_, by rintro (rfl | rfl) <;> assumption⟩
      exact fun h => h.elim (fun e => absurd (e ▸ hr) h1) Or.inr
    rw [hEq, Finset.sum_pair hng_ne.symm] at hq
    exact hsub_irr q (Complex.ofReal_injective (by
      push_cast at hq ⊢; simpa [sub_eq_add_neg] using hq))
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ)} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨fun hr => (hsub r hr).elim id fun h =>
        h.elim (fun e => absurd (e ▸ hr) h1) (fun e => absurd (e ▸ hr) h2),
        fun hr => hr ▸ hβ_mem⟩
    rw [hEq, Finset.sum_singleton] at hq
    exact hβ_irr q (Complex.ofReal_injective (by simpa using hq))

private lemma not_rat_sqrt_nat (m k : ℕ) (h1 : k * k < m) (h2 : m < (k + 1) * (k + 1)) (q : ℚ) :
    (q : ℝ) ≠ Real.sqrt (m : ℝ) := fun h =>
  (irrational_sqrt_natCast_iff.mpr fun ⟨r, hr⟩ => by
    rcases (by omega : r ≤ k ∨ k + 1 ≤ r) with h | h <;> nlinarith) ⟨q, h⟩

private lemma neg_mem_rootSet_sqrt_seven_add_sqrt_three :
    (-(((Real.sqrt 7 + Real.sqrt 3) / 2 : ℝ) : ℂ)) ∈
      (minpoly ℚ (((Real.sqrt 7 + Real.sqrt 3) / 2 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := (Real.sqrt 7 + Real.sqrt 3) / 2
  let γ : ℝ := (Real.sqrt 7 - Real.sqrt 3) / 2
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h21m : Real.sqrt 7 * Real.sqrt 3 = Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hβ_sq : β ^ 2 = (5 + Real.sqrt 21) / 2 := by dsimp only [β]; nlinarith
  have hγ_sq : γ ^ 2 = (5 - Real.sqrt 21) / 2 := by dsimp only [γ]; nlinarith
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hγ0 : γ ≠ 0 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 7)
    dsimp only [γ]; linarith
  refine neg_mem_rootSet_of_biquadratic (γ := γ) (a := 5) (b := 1) (by norm_num)
    (by norm_num; linarith) (by rw [hβ_sq, hγ_sq]; norm_num; nlinarith) hγ0
    (fun q hq => not_rat_sqrt_nat 21 4 (by norm_num) (by norm_num) (2 * q ^ 2 - 5) (by
      have : (q : ℝ) ^ 2 = (5 + Real.sqrt 21) / 2 := by rw [hq, hβ_sq]
      norm_num; linarith))
    (fun q hq => not_rat_sqrt_nat 7 2 (by norm_num) (by norm_num) q
      (by dsimp only [β, γ] at hq; norm_num; linarith))
    (fun q hq => not_rat_sqrt_nat 3 1 (by norm_num) (by norm_num) q
      (by dsimp only [β, γ] at hq; norm_num; linarith))

private lemma neg_mem_rootSet_sqrt_five :
    (-(Real.sqrt 5 : ℂ)) ∈ (minpoly ℚ ((Real.sqrt 5 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := Real.sqrt 5
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C 5
  have h5 : (β : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp : p.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) := by
    have : (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C ((β : ℂ) ^ 2) := by simp [map_pow]; ring
    rw [this, h5]; simp [p]
  have hβ_alg : IsAlgebraic ℚ (β : ℂ) := ⟨p, fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; norm_num [p] at this,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp⟩
  by_contra hnot
  have hdvd : minpoly ℚ (β : ℂ) ∣ p := minpoly.dvd ℚ (β : ℂ) (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp)
  have hEq : conjFinset (β : ℂ) = {(β : ℂ)} := by
    ext r; simp only [Finset.mem_singleton]
    refine ⟨fun hr => ?_, fun hr => by rw [hr]; exact self_mem_conjFinset hβ_alg⟩
    have hr_root := (mem_conjFinset_iff hβ_alg).mp hr
    have hrp : Polynomial.aeval r p = 0 := by
      rcases hdvd with ⟨q, hq⟩; rw [hq, map_mul, (Polynomial.mem_rootSet.mp hr_root).2, zero_mul]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp] at hrp
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hrp
    exact hrp.elim sub_eq_zero.mp fun h2 => absurd (eq_neg_of_add_eq_zero_left h2 ▸ hr_root) hnot
  obtain ⟨q, hq⟩ := exists_rat_eq_sum_conjFinset hβ_alg
  rw [hEq, Finset.sum_singleton] at hq
  exact not_rat_sqrt_nat 5 2 (by norm_num) (by norm_num) q
    (by simpa [β] using Complex.ofReal_injective (by simpa using hq : ((q : ℝ) : ℂ) = (β : ℂ)))

private lemma neg_mem_rootSet_one_add_sqrt_five_div_sqrt_two :
    (-(((1 + Real.sqrt 5) / Real.sqrt 2 : ℝ) : ℂ)) ∈
      (minpoly ℚ (((1 + Real.sqrt 5) / Real.sqrt 2 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := (1 + Real.sqrt 5) / Real.sqrt 2
  let γ : ℝ := (1 - Real.sqrt 5) / Real.sqrt 2
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hβ_sq : β ^ 2 = 3 + Real.sqrt 5 := by dsimp only [β]; rw [div_pow, h2]; nlinarith
  have hγ_sq : γ ^ 2 = 3 - Real.sqrt 5 := by dsimp only [γ]; rw [div_pow, h2]; nlinarith
  have hγ0 : γ ≠ 0 := div_ne_zero (by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
    norm_num at this; linarith) h2ne
  refine neg_mem_rootSet_of_biquadratic (γ := γ) (a := 6) (b := 4) (by norm_num)
    (by norm_num; linarith) (by rw [hβ_sq, hγ_sq]; norm_num; nlinarith) hγ0
    (fun q hq => not_rat_sqrt_nat 5 2 (by norm_num) (by norm_num) (q ^ 2 - 3) (by
      have : (q : ℝ) ^ 2 = 3 + Real.sqrt 5 := by rw [hq, hβ_sq]
      norm_num; linarith))
    (fun q hq => not_rat_sqrt_nat 2 1 (by norm_num) (by norm_num) q (by
      have : β + γ = Real.sqrt 2 := by dsimp only [β, γ]; field_simp [h2ne]; linarith
      rw [hq, this]; norm_num))
    (fun q hq => not_rat_sqrt_nat 10 3 (by norm_num) (by norm_num) q (by
      have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have : β - γ = Real.sqrt 10 := by dsimp only [β, γ]; rw [← h10]; field_simp [h2ne]; nlinarith
      rw [hq, this]; norm_num))

private lemma rootSet_sub_two {α : ℂ} (hα : IsAlgebraic ℚ α) (z : ℂ) :
    z ∈ (minpoly ℚ (α - 2)).rootSet ℂ → z + 2 ∈ (minpoly ℚ α).rootSet ℂ := by
  intro hz
  let P : ℚ[X] := (minpoly ℚ α).comp (Polynomial.X + Polynomial.C 2)
  have hdvd : minpoly ℚ (α - 2) ∣ P := minpoly.dvd ℚ (α - 2) (by simp [P, Polynomial.aeval_comp])
  refine Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hα.isIntegral, ?_⟩
  rcases hdvd with ⟨q, hq⟩
  have hzP : Polynomial.aeval z P = 0 := by
    rw [hq, map_mul, (Polynomial.mem_rootSet.mp hz).2, zero_mul]
  simpa [P, Polynomial.aeval_comp] using hzP

/-- **Theorem 1.0.8 (`theorem:submain`), arithmetic form**: if `α : ℝ` is a cyclotomic integer
with `4 < α < 4 + 10/33` all of whose Galois conjugates lie in `[0, α]`, then
`α = 3 + 2 cos(2π/7)` or `α = (5 + √13)/2`. -/
theorem eq_of_four_lt_of_conjugates_mem_Icc {α : ℝ}
    (hcyc : IsCyclotomicInt (α : ℂ))
    (hconj : ∀ w ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ, w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ α)
    (hgt : 4 < α) (hlt : α < 4 + 10 / 33) :
    α = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ α = (5 + Real.sqrt 13) / 2 := by
  let β : ℝ := α - 2
  have hβ_cyc : IsCyclotomicInt (β : ℂ) := by
    simpa [β] using hcyc.sub (show IsCyclotomicInt (2 : ℂ) by
      rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one)
  have hβ_alg := hβ_cyc.isAlgebraic
  have hβ_conj : ∀ z ∈ (minpoly ℚ (β : ℂ)).rootSet ℂ, z.im = 0 ∧ -2 ≤ z.re ∧ z.re ≤ β := by
    intro z hz
    obtain ⟨him, h0, hle⟩ :=
      hconj (z + 2) (rootSet_sub_two hcyc.isAlgebraic z (by simpa [β] using hz))
    exact ⟨by simpa using him, by simp at h0; linarith, by simp at hle; linarith⟩
  have hβ_gt : 2 < β := by dsimp only [β]; linarith
  have hβ_house : house (β : ℂ) = β := le_antisymm
    ((house_le_iff hβ_alg).mpr fun z hz => by
      obtain ⟨him, hge, hle⟩ := hβ_conj z hz
      rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using him), Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, hle⟩)
    (by
      have hself := self_norm_le_house hβ_alg
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < β)] at hself)
  have hmem := house_mem_exceptionalSmallHouses hβ_cyc (Complex.ofReal_im _) (by rwa [hβ_house])
    (by rw [hβ_house]; dsimp only [β]; linarith)
  rw [hβ_house] at hmem
  rcases hmem with h1 | h2 | h3 | h4 | h5
  · have h := hβ_conj (-(β : ℂ)) (h1 ▸ neg_mem_rootSet_sqrt_seven_add_sqrt_three)
    simp at h; linarith
  · have h := hβ_conj (-(β : ℂ)) (h2 ▸ neg_mem_rootSet_sqrt_five); simp at h; linarith
  · left; dsimp only [β] at h3; linarith
  · have h := hβ_conj (-(β : ℂ)) (h4 ▸ neg_mem_rootSet_one_add_sqrt_five_div_sqrt_two)
    simp at h; linarith
  · right; rw [Set.mem_singleton_iff] at h5; dsimp only [β] at h5; linarith

/-- **Theorem 1.0.8 (`theorem:submain`)**: if `4 < [B : A] < 4 + 10/33` is the index of a
finite-depth subfactor whose principal even part satisfies `ENOCyclotomic`, then
`[B : A] = 3 + 2 cos(2π/7)` or `[B : A] = (5 + √13)/2`. -/
theorem FiniteDepthSubfactorData.index_eq_of_four_lt_of_lt {C : Type u} [Category.{v} C]
    [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (hgt : 4 < D.index) (hlt : D.index < 4 + 10 / 33) :
    D.index = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ D.index = (5 + Real.sqrt 13) / 2 :=
  eq_of_four_lt_of_conjugates_mem_Icc (D.index_isCyclotomicInt hENO) D.index_conjugates_bounds.2
      hgt hlt

/-! ### Theorem 1.0.3: families of graphs that are not principal graphs -/

/-- **Theorem 1.0.3 (`theorem:graphs`), index form**: for a finite connected graph `Γ` and a
vertex `v`, there is `N` such that for all `m ≥ N`, either `Γ_m` is the Dynkin diagram `A_n` or
`D_n`, or `ρ(Γ_m)^2` is not the index of any finite-depth subfactor whose principal even part
satisfies `ENOCyclotomic`. Here `Γ_m = extendGraph Γ v m` is `Γ` with a path of `m` new vertices
attached at `v`. -/
theorem isDynkinAD_or_sq_adjSpectralRadius_extendGraph_ne_index {V : Type*} [Fintype V]
    [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ N : ℕ, ∀ m ≥ N,
      IsDynkinAD (extendGraph Γ v m) ∨
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
        [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
        [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
        [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
        (_ : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C),
        (extendGraph Γ v m).adjSpectralRadius ^ 2 ≠ D.index := by
  obtain ⟨N, hN⟩ := isDynkinAD_or_adjSpectralRadius_sq_not_abelian Γ hΓ v
  refine ⟨N, fun m hm => ?_⟩
  rcases hN m hm with ⟨hAD, _⟩ | ⟨_, hnonab⟩
  · exact Or.inl hAD
  · exact Or.inr fun C _ _ _ _ _ _ _ _ _ _ _ _ hENO D heq =>
      hnonab (D.isAbelianOverRat_sq_of_sq_eq_index hENO heq)

/-- **Theorem 1.0.3 (`theorem:graphs`)**: let `Γ` be a finite connected graph and `v` a vertex,
and let `Γ_m = extendGraph Γ v m` be `Γ` with a path of `m` new vertices attached at `v`. There
is `N` such that for all `m ≥ N`, either `Γ_m` is the Dynkin diagram `A_n` or `D_n`, or `Γ_m` is
not the principal graph of a finite-depth subfactor (whose principal even part satisfies
`ENOCyclotomic`).

The paper indexes the family by the total number of vertices `n = |Γ| + m`. -/
theorem isDynkinAD_or_not_isPrincipalGraph_extendGraph {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ N : ℕ, ∀ m ≥ N,
      IsDynkinAD (extendGraph Γ v m) ∨
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
        [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
        [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
        [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
        (_ : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C),
        ¬ D.IsPrincipalGraph (extendGraph Γ v m) := by
  obtain ⟨N, hN⟩ := isDynkinAD_or_sq_adjSpectralRadius_extendGraph_ne_index.{u, v, w} Γ hΓ v
  exact ⟨N, fun m hm => (hN m hm).imp_right fun h C _ _ _ _ _ _ _ _ _ _ _ _ hENO D hD =>
    h C hENO D hD.index_eq.symm⟩

/-! ### Corollary 10.1.10: three families from the classification of small-index subfactors -/

section ThreeFamilies

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
  [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- **Corollary 10.1.10, first family**: `Γ_{1,n}` is not the principal graph of a finite-depth
subfactor for `n ∉ {7, 8, 10, 14}`. Here `n = 7 + m` is the number of vertices. -/
theorem not_isPrincipalGraph_gamma1 (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (m : ℕ)
    (hnot : 7 + m ∉ ({7, 8, 10, 14} : Finset ℕ)) :
    ¬ D.IsPrincipalGraph (extendGraph gamma1 0 m) := fun h =>
  (sq_adjSpectralRadius_not_cyclotomic_gamma1 m hnot).2.1
      (h.isCyclotomicInt_sq_adjSpectralRadius hENO)

/-- **Corollary 10.1.10, second family**: `Γ_{2,n}` is not the principal graph of a finite-depth
subfactor for `n ∉ {6, 7, 8, 9, 11}`. Here `n = 6 + m` is the number of vertices. -/
theorem not_isPrincipalGraph_gamma2 (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (m : ℕ)
    (hnot : 6 + m ∉ ({6, 7, 8, 9, 11} : Finset ℕ)) :
    ¬ D.IsPrincipalGraph (extendGraph gamma2 0 m) := fun h =>
  (sq_adjSpectralRadius_not_cyclotomic_gamma2 m hnot).2.1
      (h.isCyclotomicInt_sq_adjSpectralRadius hENO)

/-- **Corollary 10.1.10, third family**: `Γ_{3,n}` is not the principal graph of a finite-depth
subfactor for `n ≠ 8`. Here `n = 8 + m` is the number of vertices. -/
theorem not_isPrincipalGraph_gamma3 (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (m : ℕ) (hnot : 8 + m ≠ 8) :
    ¬ D.IsPrincipalGraph (extendGraph gamma3 0 m) := fun h =>
  (sq_adjSpectralRadius_not_cyclotomic_gamma3 m hnot).2.1
      (h.isCyclotomicInt_sq_adjSpectralRadius hENO)

end ThreeFamilies

end Papers.arxiv_1004_0665
