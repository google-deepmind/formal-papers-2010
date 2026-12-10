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

This file states and proves the applications announced in the introduction of the paper:
Theorem 1.0.1 on small Frobenius-Perron dimensions, Theorem 1.0.8 on small indices of finite-depth
subfactors, Theorem 1.0.3 on families of graphs that are not principal graphs, and
Corollary 10.1.10 on three specific families. They are deduced from the arithmetic results
Theorem 1.0.5 (`house_mem_exceptionalSmallHouses`), Theorem 11.0.1
(`isDynkinAD_or_adjSpectralRadius_sq_not_abelian`, whose statement is that of Theorem 1.0.6) and
the computations of Example 10.1.9.

## Hypotheses that are not proved

Two things are assumed, not formalized, and both are visible in every statement below.

* **The theorem of Etingof, Nikshych and Ostrik** (Theorem 3.0.6). Each result takes the
  hypothesis `ENOCyclotomic C`, which is the conclusion of that theorem for the fusion category
  `C` in question. See `Fusion/Dimension.lean`.
* **Subfactors.** The results about subfactors are stated for the structure
  `PrincipalGraphData C`: an object `X` of a fusion category `C` with an `ℕ`-valued
  biadjacency matrix `B` such that `B Bᵀ` is left multiplication by `[X]` on `K₀(C)`. Its index
  is `FP(X)`, and a simple graph "is the principal graph" of such data when it is isomorphic to
  the bipartite graph of `B`. Every finite-depth subfactor gives such data (with `C` its
  principal even part), but that fact is not formalized, and the structure also has instances
  that do not come from subfactors. So these theorems imply the statements in the paper once
  that fact is granted. See `Subfactor/PrincipalGraph.lean`.

## Main results

* `frobeniusPerronDim_mem_exceptionalSmallHouses`: Theorem 1.0.1. If `C` is a fusion category
  over `ℂ` with `ENOCyclotomic C` and `X : C` has `2 < FP(X) ≤ 76/33`, then `FP(X)` is one of
  the five numbers in `exceptionalSmallHouses`.
* `PrincipalGraphData.index_eq_of_four_lt_of_lt`: Theorem 1.0.8. If `ENOCyclotomic C` holds
  and `D : PrincipalGraphData C` has `4 < D.index < 4 + 10/33`, then `D.index` is
  `3 + 2 cos(2π/7)` or `(5 + √13)/2`.
* `isDynkinAD_or_not_isGraph_extendGraph`: Theorem 1.0.3. For a finite connected graph
  `Γ` with a marked vertex `v` there is `N` such that for every `m ≥ N` the graph
  `extendGraph Γ v m` (a path of `m` new vertices attached to `Γ` at `v`) is the Dynkin diagram
  `A_n` or `D_n`, or is not the principal graph of any `D : PrincipalGraphData C` with
  `ENOCyclotomic C`.
* `not_isGraph_gamma1`, `not_isGraph_gamma2`, `not_isGraph_gamma3`:
  Corollary 10.1.10. The graphs `Γ_{1,n}`, `Γ_{2,n}`, `Γ_{3,n}` of Example 10.1.9 are not
  principal graphs of such data, except possibly for `(i, n)` among `(1,7)`, `(1,8)`, `(1,10)`,
  `(1,14)`, `(2,6)`, `(2,7)`, `(2,8)`, `(2,9)`, `(2,11)`, `(3,8)`.

## Implementation notes

* Theorem 1.0.3 in the paper asserts an *effective* constant `N`. The Lean statement asserts
  only that `N` exists. The same `N` works for all fusion categories `C`.
* The paper indexes the families by the total number of vertices `n`; here they are indexed by
  the number `m` of added vertices, so `n = |Γ| + m`.
* Only the first sentence of Corollary 10.1.10 is formalized. The identification of the ten
  remaining graphs and of their norms, and the closing remark that four of them are excluded by
  another method, are not.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory SimpleGraph TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

/-! ### Theorem 1.0.1: small Frobenius-Perron dimensions -/

/-- `76/33` is not an algebraic integer, so it is not a Frobenius-Perron dimension. -/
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

/-- **Theorem 1.0.1.** Let `C` be a fusion category over `ℂ` satisfying `ENOCyclotomic C`, the
conclusion of the theorem of Etingof, Nikshych and Ostrik (Theorem 3.0.6), which is assumed here
and not proved. If an object `X : C` has `2 < FP(X) ≤ 76/33`, then `FP(X)` is one of
`(√7 + √3)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`, `(1 + √13)/2`. -/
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

If `α` is an index in `(4, 4 + 10/33)` then `β = α - 2` is a real cyclotomic integer with
`2 < house β < 76/33`, so `β` is one of the five exceptional values of Theorem 1.0.5. Three of
them, `(√7 + √3)/2`, `√5` and `(1 + √5)/√2`, have `-β` as a Galois conjugate, which would give
`α` the negative conjugate `2 - β`. Every conjugate of an index is nonnegative, so those three
are ruled out. -/

/-- The sum of the Galois conjugates of an algebraic number is rational. -/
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
    exact ⟨fun h => h.right, fun h => ⟨minpoly.ne_zero hβ.isIntegral, h⟩⟩
  have hcard : fC.roots.card = fC.natDegree := by
    rw [hdeg, ← card_conjFinset hβ, hcf, Multiset.toFinset_card_of_nodup hnodup]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard (Nat.sub_le fC.natDegree 1)
  have hesymm : fC.roots.esymm 1 = fC.roots.sum := by
    simp [Multiset.esymm, Multiset.powersetCard_one]
  rw [show fC.natDegree - (fC.natDegree - 1) = 1 by omega, hfC_monic.leadingCoeff, one_mul, pow_one,
    hesymm] at hvieta
  refine ⟨-(f.coeff (f.natDegree - 1)), ?_⟩
  have hsum_eq : ∑ r ∈ fC.roots.toFinset, r = fC.roots.sum := by
    change (fC.roots.toFinset.val.map id).sum = fC.roots.sum -- unfold `Finset.sum`
    rw [Multiset.toFinset_val, hnodup.dedup, Multiset.map_id]
  rw [hcf, hsum_eq]; push_cast
  rw [← show fC.coeff (fC.natDegree - 1) = ((f.coeff (f.natDegree - 1) : ℚ) : ℂ) by
    rw [hdeg]; simp [fC], hvieta]; ring

/-- If `±β`, `±γ` are the roots of `X⁴ - a X² + b` with `a, b` rational, and none of `β`,
`β + γ`, `β - γ` is rational, then `-β` is a Galois conjugate of `β`. -/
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
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, (Polynomial.mem_rootSet.mp hr_root).right, zero_mul]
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
    hadd_irr 0 (by
      have : -γ = β := Complex.ofReal_injective (by simpa using h)
      simp only [Rat.cast_zero]; linarith)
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

/-- `√m` is irrational when `k² < m < (k + 1)²`. -/
private lemma not_rat_sqrt_nat (m k : ℕ) (h1 : k * k < m) (h2 : m < (k + 1) * (k + 1)) (q : ℚ) :
    (q : ℝ) ≠ Real.sqrt (m : ℝ) := fun h =>
  (irrational_sqrt_natCast_iff.mpr fun ⟨r, hr⟩ => by
    rcases (by omega : r ≤ k ∨ k + 1 ≤ r) with h | h <;> nlinarith) ⟨q, h⟩

/-- `-(√7 + √3)/2` is a Galois conjugate of `(√7 + √3)/2`. -/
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

/-- `-√5` is a Galois conjugate of `√5`. -/
private lemma neg_mem_rootSet_sqrt_five :
    (-(Real.sqrt 5 : ℂ)) ∈ (minpoly ℚ ((Real.sqrt 5 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := Real.sqrt 5
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C 5
  have h5 : (β : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp : p.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) := by
    have : (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C ((β : ℂ) ^ 2) := by simp only [map_pow]; ring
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
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, (Polynomial.mem_rootSet.mp hr_root).right, zero_mul]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp] at hrp
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hrp
    exact hrp.elim sub_eq_zero.mp fun h2 => absurd (eq_neg_of_add_eq_zero_left h2 ▸ hr_root) hnot
  obtain ⟨q, hq⟩ := exists_rat_eq_sum_conjFinset hβ_alg
  rw [hEq, Finset.sum_singleton] at hq
  exact not_rat_sqrt_nat 5 2 (by norm_num) (by norm_num) q
    (by simpa [β] using Complex.ofReal_injective (by simpa using hq : ((q : ℝ) : ℂ) = (β : ℂ)))

/-- `-(1 + √5)/√2` is a Galois conjugate of `(1 + √5)/√2`. -/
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

/-- If `z` is a Galois conjugate of `α - 2` then `z + 2` is a Galois conjugate of `α`. -/
private lemma rootSet_sub_two {α : ℂ} (hα : IsAlgebraic ℚ α) (z : ℂ) :
    z ∈ (minpoly ℚ (α - 2)).rootSet ℂ → z + 2 ∈ (minpoly ℚ α).rootSet ℂ := by
  intro hz
  let P : ℚ[X] := (minpoly ℚ α).comp (Polynomial.X + Polynomial.C 2)
  have hdvd : minpoly ℚ (α - 2) ∣ P := minpoly.dvd ℚ (α - 2) (by simp [P, Polynomial.aeval_comp])
  refine Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hα.isIntegral, ?_⟩
  rcases hdvd with ⟨q, hq⟩
  have hzP : Polynomial.aeval z P = 0 := by
    rw [hq, map_mul, (Polynomial.mem_rootSet.mp hz).right, zero_mul]
  simpa [P, Polynomial.aeval_comp] using hzP

/-- The arithmetic content of **Theorem 1.0.8**: if `α : ℝ` is a cyclotomic integer with
`4 < α < 4 + 10/33`, all of whose Galois conjugates are real and lie in `[0, α]`, then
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
    exact ⟨by simpa using him, by simp only [add_re, re_ofNat] at h0; linarith,
      by simp only [add_re, re_ofNat] at hle; linarith⟩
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
    simp only [neg_im, ofReal_im, neg_zero, neg_re, ofReal_re, neg_le_neg_iff, neg_le_self_iff,
      true_and] at h
    linarith
  · have h := hβ_conj (-(β : ℂ)) (h2 ▸ neg_mem_rootSet_sqrt_five)
    simp only [neg_im, ofReal_im, neg_zero, neg_re, ofReal_re, neg_le_neg_iff, neg_le_self_iff,
      true_and] at h
    linarith
  · left; dsimp only [β] at h3; linarith
  · have h := hβ_conj (-(β : ℂ)) (h4 ▸ neg_mem_rootSet_one_add_sqrt_five_div_sqrt_two)
    simp only [neg_im, ofReal_im, neg_zero, neg_re, ofReal_re, neg_le_neg_iff, neg_le_self_iff,
      true_and] at h
    linarith
  · right; rw [Set.mem_singleton_iff] at h5; dsimp only [β] at h5; linarith

/-- **Theorem 1.0.8.** Let `C` be a fusion category over `ℂ` satisfying `ENOCyclotomic C`
(assumed, not proved), and let `D` be finite-depth subfactor data on `C`. If
`4 < D.index < 4 + 10/33`, then `D.index = 3 + 2 cos(2π/7)` or `D.index = (5 + √13)/2`.

The paper states this for the index of a finite-depth subfactor. Here it is stated for the
combinatorial structure `PrincipalGraphData`, whose index is `FP(X)`; the passage from a
subfactor to this structure is not formalized. -/
theorem PrincipalGraphData.index_eq_of_four_lt_of_lt {C : Type u} [Category.{v} C]
    [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (hENO : ENOCyclotomic.{u, v, w} C)
    (D : PrincipalGraphData.{u, v, w} C) (hgt : 4 < D.index) (hlt : D.index < 4 + 10 / 33) :
    D.index = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ D.index = (5 + Real.sqrt 13) / 2 :=
  eq_of_four_lt_of_conjugates_mem_Icc (D.index_isCyclotomicInt hENO)
      D.index_conjugates_bounds.right hgt hlt

/-! ### Theorem 1.0.3: families of graphs that are not principal graphs

By Theorem 11.0.1, for large `m` either `Γ_m` is `A_n` or `D_n`, or `ℚ(ρ(Γ_m)²)` is not abelian.
In the second case `ρ(Γ_m)²` cannot be an index, because under `ENOCyclotomic C` every index is
a cyclotomic integer, and the index is `ρ²` of the principal graph. -/

/-- **Theorem 1.0.3**, in terms of the index: let `Γ` be a finite connected graph and `v` a
vertex, and let `Γ_m = extendGraph Γ v m` be `Γ` with a path of `m` new vertices attached at
`v`. There is `N` such that for all `m ≥ N`, either `Γ_m` is the Dynkin diagram `A_n` or `D_n`,
or `ρ(Γ_m) ^ 2` (the square of the largest adjacency eigenvalue) is not the index of any
finite-depth subfactor data `D` on any fusion category `C` satisfying `ENOCyclotomic C`. -/
theorem isDynkinAD_or_sq_adjSpectralRadius_extendGraph_ne_index {V : Type*} [Fintype V]
    [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ N : ℕ, ∀ m ≥ N,
      IsDynkinAD (extendGraph Γ v m) ∨
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
        [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
        [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
        [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
        (_ : ENOCyclotomic.{u, v, w} C) (D : PrincipalGraphData.{u, v, w} C),
        (extendGraph Γ v m).adjSpectralRadius ^ 2 ≠ D.index := by
  obtain ⟨N, hN⟩ := isDynkinAD_or_adjSpectralRadius_sq_not_abelian Γ hΓ v
  refine ⟨N, fun m hm => ?_⟩
  rcases hN m hm with ⟨hAD, _⟩ | ⟨_, hnonab⟩
  · exact Or.inl hAD
  · exact Or.inr fun C _ _ _ _ _ _ _ _ _ _ _ _ hENO D heq =>
      hnonab (D.isAbelianOverRat_sq_of_sq_eq_index hENO heq)

/-- **Theorem 1.0.3.** Let `Γ` be a finite connected graph and `v` a vertex, and let
`Γ_m = extendGraph Γ v m` be `Γ` with a path of `m` new vertices attached at `v`. There is `N`
such that for all `m ≥ N`, either

1. `Γ_m` is the Dynkin diagram `A_n` or `D_n`, or
2. `Γ_m` is not the principal graph of any finite-depth subfactor data `D` on any fusion
   category `C` over `ℂ` satisfying `ENOCyclotomic C`.

Differences from the statement in the paper: `ENOCyclotomic C` (the conclusion of Theorem 3.0.6)
is a hypothesis; "principal graph of a subfactor" is read as
`PrincipalGraphData.IsGraph`, a combinatorial condition satisfied by the principal
graph of every finite-depth subfactor (that fact is not formalized); the constant `N` is only
shown to exist, not computed; and the family is indexed by the number `m` of added vertices
where the paper uses the total number of vertices `n = |Γ| + m`. -/
theorem isDynkinAD_or_not_isGraph_extendGraph {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ N : ℕ, ∀ m ≥ N,
      IsDynkinAD (extendGraph Γ v m) ∨
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
        [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
        [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
        [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
        (_ : ENOCyclotomic.{u, v, w} C) (D : PrincipalGraphData.{u, v, w} C),
        ¬ D.IsGraph (extendGraph Γ v m) := by
  obtain ⟨N, hN⟩ := isDynkinAD_or_sq_adjSpectralRadius_extendGraph_ne_index.{u, v, w} Γ hΓ v
  exact ⟨N, fun m hm => (hN m hm).imp_right fun h C _ _ _ _ _ _ _ _ _ _ _ _ hENO D hD =>
    h C hENO D hD.index_eq.symm⟩

/-! ### Corollary 10.1.10: three families from the classification of small-index subfactors

The graphs `Γ_1`, `Γ_2`, `Γ_3` of Example 10.1.9 are `gamma1`, `gamma2`, `gamma3`, each with
marked vertex `0`. For all but ten pairs `(i, n)` the square of the largest eigenvalue of
`Γ_{i,n}` is not a cyclotomic integer (`sq_adjSpectralRadius_not_cyclotomic_gamma1` and its
analogues), so `Γ_{i,n}` is not a principal graph. Only this first sentence of the corollary is
formalized; nothing is proved here about the ten remaining graphs. -/

section ThreeFamilies

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
  [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- **Corollary 10.1.10**, first family: for `n ∉ {7, 8, 10, 14}`, the graph `Γ_{1,n}` is not the
principal graph of any finite-depth subfactor data on a fusion category `C` satisfying
`ENOCyclotomic C`. Here `n = 7 + m` is the number of vertices of `extendGraph gamma1 0 m`. -/
theorem not_isGraph_gamma1 (hENO : ENOCyclotomic.{u, v, w} C)
    (D : PrincipalGraphData.{u, v, w} C) (m : ℕ)
    (hnot : 7 + m ∉ ({7, 8, 10, 14} : Finset ℕ)) :
    ¬ D.IsGraph (extendGraph gamma1 0 m) := fun h =>
  (sq_adjSpectralRadius_not_cyclotomic_gamma1 m hnot).right.left
      (h.isCyclotomicInt_sq_adjSpectralRadius hENO)

/-- **Corollary 10.1.10**, second family: for `n ∉ {6, 7, 8, 9, 11}`, the graph `Γ_{2,n}` is not
the principal graph of any finite-depth subfactor data on a fusion category `C` satisfying
`ENOCyclotomic C`. Here `n = 6 + m` is the number of vertices of `extendGraph gamma2 0 m`. -/
theorem not_isGraph_gamma2 (hENO : ENOCyclotomic.{u, v, w} C)
    (D : PrincipalGraphData.{u, v, w} C) (m : ℕ)
    (hnot : 6 + m ∉ ({6, 7, 8, 9, 11} : Finset ℕ)) :
    ¬ D.IsGraph (extendGraph gamma2 0 m) := fun h =>
  (sq_adjSpectralRadius_not_cyclotomic_gamma2 m hnot).right.left
      (h.isCyclotomicInt_sq_adjSpectralRadius hENO)

/-- **Corollary 10.1.10**, third family: for `n ≠ 8`, the graph `Γ_{3,n}` is not the principal
graph of any finite-depth subfactor data on a fusion category `C` satisfying `ENOCyclotomic C`.
Here `n = 8 + m` is the number of vertices of `extendGraph gamma3 0 m`. -/
theorem not_isGraph_gamma3 (hENO : ENOCyclotomic.{u, v, w} C)
    (D : PrincipalGraphData.{u, v, w} C) (m : ℕ) (hnot : 8 + m ≠ 8) :
    ¬ D.IsGraph (extendGraph gamma3 0 m) := fun h =>
  (sq_adjSpectralRadius_not_cyclotomic_gamma3 m hnot).right.left
      (h.isCyclotomicInt_sq_adjSpectralRadius hENO)

end ThreeFamilies

end Papers.arxiv_1004_0665
