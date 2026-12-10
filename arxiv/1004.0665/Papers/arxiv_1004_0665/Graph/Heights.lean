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

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import Papers.arxiv_1004_0665.CyclotomicInteger.AbelianOverRat
public import Papers.arxiv_1004_0665.Graph.Extension
public import Papers.arxiv_1004_0665.Graph.SmithRepeat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1004_0665.Graph.SpectralGap

import Papers.arxiv_1004_0665.Graph.TraceMann
import Papers.arxiv_1004_0665.Discreteness.Loxton
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Closure

/-!
# Heights of roots of `F_n` and the largest eigenvalue of an extended graph

This file formalizes Section 11 of Calegari, Morrison and Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2). The main result is Theorem 11.0.1: for a finite
connected graph `Γ` with a vertex `v` and all large `m`, either `extendGraph Γ v m` is a Dynkin
diagram `A_n` or `D_n`, or its largest eigenvalue `λ` satisfies `λ > 2` and `ℚ(λ ^ 2)` is not an
abelian extension of `ℚ`. The scaled Chebyshev polynomials `Φ_k = scaledChebyshev k` and
Lemma 10.1.2(4) are in `Graph/SpectralGap.lean`.

## Main definitions

* `algIntHeight α`: the average of `log (max ‖z‖ 1)` over the conjugates `z` of `α` in `ℂ`. For
  an algebraic integer this is the logarithmic Weil height.
* `polyL1 P`: the sum of the absolute values of the coefficients of `P : ℤ[X]`, as a real number.
* `doubleK5Graph`: two copies of `K₅` sharing one vertex.

## Main results

* `algIntHeight_rat_le`: for an algebraic integer `α` and `P, Q : ℤ[X]` of degree at most `D`
  with `Q(α) ≠ 0`, `algIntHeight (P(α) / Q(α)) ≤ D * algIntHeight α + log (max ‖P‖₁ ‖Q‖₁)`. This
  is the special case of Lemma 11.1.1 that is used later.
* `algIntHeight_le_of_aeval_extendRecipPoly_eq_zero`: there is `c > 0` such that for large `m`
  every root `ρ` of `extendRecipPoly Γ v m` that is not a root of `A = graphPolyA Γ v` satisfies
  `algIntHeight ρ ≤ c / m` (Lemma 11.1.2, with the extra hypothesis `A(ρ) ≠ 0`).
* `natDegree_minpoly_ge_of_aeval_extendRecipPoly_eq_zero`: there is `a > 0` such that for large
  `m` every such `ρ` is a root of unity or has degree at least `a * m` over `ℚ` (Lemma 11.1.3,
  with the extra hypothesis `A(ρ) ≠ 0`);
  `natDegree_minpoly_add_inv_ge_of_aeval_extendRecipPoly_eq_zero` is the same for `ρ + ρ⁻¹`.
* `normTrace_scaledChebyshev_le_five`: for fixed `k` and large `m`, every eigenvalue
  `μ = ρ + ρ⁻¹` of `extendGraph Γ v m` with `A(ρ) ≠ 0` satisfies `normTrace (Φ_k(μ)) ≤ 5`
  (Lemma 11.1.4, with the extra hypothesis `A(ρ) ≠ 0`).
* `isDynkinAD_or_adjSpectralRadius_sq_not_abelian`: Theorem 11.0.1.
* `doubleK5_fixed_eigenvalue_three`: for `Γ = doubleK5Graph` and `v` the shared vertex, `3` is an
  eigenvalue of `extendGraph Γ v m` for every `m`, and `ρ = (3 + √5) / 2` is a root of every
  `extendRecipPoly Γ v m` and of `graphPolyA Γ v`.

## Implementation notes

* **The height.** `algIntHeight` only sums over the archimedean places. For an algebraic integer
  this is the Weil height `h` of the paper, since the other places contribute `0`. For an
  algebraic number that is not an integer it is in general smaller than the Weil height.
* **Lemma 11.1.1.** The paper states, for a morphism `φ : ℙ¹ → ℙ¹`, the lower bound
  `h(φ(P)) ≥ deg φ * h(P) + C(φ)`. The proof of Lemma 11.1.2 needs the upper bound
  `h(φ(P)) ≤ deg φ * h(P) + C(φ)`, and it is the upper bound that `algIntHeight_rat_le` proves,
  only for `φ = P / Q` with `P, Q : ℤ[X]`, at algebraic integers `α` with `Q(α) ≠ 0`, with
  `algIntHeight` in place of the Weil height, and with the explicit constant
  `log (max ‖P‖₁ ‖Q‖₁)`. Neither the lower bound nor general morphisms and points are formalized.
* **The hypothesis `A(ρ) ≠ 0`.** Lemmas 11.1.2, 11.1.3 and 11.1.4 are stated in the paper for
  every root of `F_n`, respectively `P_n`. They are false in that generality: a root `ρ ≠ ± 1`
  of `A = graphPolyA Γ v` with `A(ρ⁻¹) = 0` is a root of every `F_n`, and need not be a root of
  unity. For `Γ = doubleK5Graph` this happens with `ρ = (3 + √5) / 2`, which has degree `2` and
  positive height, and `λ = ρ + ρ⁻¹ = 3` has `Φ_k(3) ^ 2 > 5` for `k ≥ 1`;
  `doubleK5_fixed_eigenvalue_three` records the facts about roots, and the consequences for
  heights and degrees are not formalized here. The three lemmas are therefore proved for roots
  `ρ` with `A(ρ) ≠ 0`.
* **Theorem 11.0.1** is proved as stated in the paper. For the largest eigenvalue `λ_m` the
  hypothesis `A(ρ_m) ≠ 0` holds for all large `m`: the spectral radius is strictly increasing in
  `m`, so the numbers `ρ_m > 1` with `ρ_m + ρ_m⁻¹ = λ_m` are distinct, and `A ≠ 0` has finitely
  many roots. The case where all spectral radii are at most `2` is handled by Smith's
  classification (`isDynkinAD_of_forall_adjSpectralRadius_le_two`). The thresholds are in terms
  of the number `m` of added vertices, where the paper uses `n = |V| + m`.

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  Comm. Math. Phys. 303 (2011), Section 11.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### Averages over Galois conjugates -/

/-- Every algebraic complex number lies in a finite normal intermediate field `K ⊆ ℂ`. -/
private lemma exists_normal_subfield_mem {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ Normal ℚ K ∧ α ∈ K := by
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  let K : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ E ℂ
  have hnc : IsNormalClosure ℚ E K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hαE : α ∈ E := IntermediateField.subset_adjoin ℚ ({α} : Set ℂ) (Set.mem_singleton α)
  have hαK : α ∈ K := AlgHom.fieldRange_le_normalClosure E.val ⟨⟨α, hαE⟩, rfl⟩
  exact ⟨K, normalClosure.is_finiteDimensional ℚ E ℂ, hnc.normal, hαK⟩

/-- Every Galois conjugate over `ℚ` of an element of a finite normal subfield `K ⊆ ℂ` lies in `K`,
and is obtained by applying some `σ : K ≃ₐ[ℚ] K`. -/
private lemma exists_algEquiv_apply_eq_of_mem_conjFinset {K : IntermediateField ℚ ℂ}
    [hnormal : Normal ℚ K]
    {β z : ℂ} (hmem : β ∈ K) (hz : z ∈ conjFinset β) :
    ∃ σ : K ≃ₐ[ℚ] K, (σ ⟨β, hmem⟩ : ℂ) = z := by
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  have hz' : z ∈ (minpoly ℚ β).rootSet ℂ := (mem_conjFinset_iff hβ).mp hz
  have hminK : minpoly ℚ (⟨β, hmem⟩ : K) = minpoly ℚ β :=
    (minpoly.algHom_eq K.val K.val.injective ⟨β, hmem⟩).symm
  have hsplitK : ((minpoly ℚ β).map (algebraMap ℚ K)).Splits := hminK ▸ hnormal.splits ⟨β, hmem⟩
  have hcardC : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots.card = (minpoly ℚ β).natDegree := by
    have := (IsAlgClosed.splits ((minpoly ℚ β).map (algebraMap ℚ ℂ))).natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at this; exact this.symm
  have hcardK : ((minpoly ℚ β).map (algebraMap ℚ K)).roots.card = (minpoly ℚ β).natDegree := by
    have := hsplitK.natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at this; exact this.symm
  have hmap_roots : (((minpoly ℚ β).map (algebraMap ℚ K)).roots.map K.val) =
      ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots := by
    have hsub : (((minpoly ℚ β).map (algebraMap ℚ K)).roots.map K.val) ≤
        ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots := by
      have hcomp : (minpoly ℚ β).map (algebraMap ℚ ℂ) =
          ((minpoly ℚ β).map (algebraMap ℚ K)).map K.val := by rw [Polynomial.map_map]; rfl
      rw [hcomp]
      exact Polynomial.map_roots_le
        (Polynomial.map_ne_zero (Polynomial.map_ne_zero (minpoly.ne_zero hβ.isIntegral)))
    exact Multiset.eq_of_le_of_card_le hsub (by simp [hcardK, hcardC])
  have hzroot : z ∈ ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hβ.isIntegral)),
      Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_rootSet.mp hz').right
  rw [← hmap_roots, Multiset.mem_map] at hzroot
  rcases hzroot with ⟨w, -, rfl⟩
  have hrootK : Polynomial.aeval w (minpoly ℚ (⟨β, hmem⟩ : K)) = 0 := by
    apply K.val.injective
    rw [map_zero, hminK]
    have hmap : K.val.toRingHom (Polynomial.eval₂ (algebraMap ℚ K) w (minpoly ℚ β)) =
        Polynomial.eval₂ (algebraMap ℚ ℂ) w.val (minpoly ℚ β) := by
      rw [Polynomial.hom_eval₂]; rfl
    simpa [Polynomial.aeval_def] using hmap.trans (Polynomial.mem_rootSet.mp hz').right
  have hβK_alg : IsAlgebraic ℚ (⟨β, hmem⟩ : K) :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).isAlgebraic
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hβK_alg hrootK
  exact ⟨σ, by rw [hσ]; rfl⟩

/-- Orbit-stabilizer averaging over `K ≃ₐ[ℚ] K` for any element `β` of a finite normal subfield
`K ⊆ ℂ` and any real-valued function `φ : ℂ → ℝ`. -/
private lemma avg_conjFinset_eq_avg_algEquiv {K : IntermediateField ℚ ℂ}
    [Normal ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    {β : ℂ} (hmem : β ∈ K) (φ : ℂ → ℝ) :
    (∑ z ∈ conjFinset β, φ z) / ((conjFinset β).card : ℝ) =
      (∑ σ : K ≃ₐ[ℚ] K, φ (σ ⟨β, hmem⟩ : ℂ)) / (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) := by
  classical
  have hβ : IsAlgebraic ℚ β :=
    (Algebra.IsIntegral.isIntegral (⟨β, hmem⟩ : K)).map K.val |>.isAlgebraic
  let f : (K ≃ₐ[ℚ] K) → ℂ := fun σ => (σ ⟨β, hmem⟩ : ℂ)
  have himage : Finset.univ.image f = conjFinset β := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      rw [mem_conjFinset_iff hβ, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral)]
      have hminK : minpoly ℚ (⟨β, hmem⟩ : K) = minpoly ℚ β :=
        (minpoly.algHom_eq K.val K.val.injective ⟨β, hmem⟩).symm
      have h0 : Polynomial.aeval (σ ⟨β, hmem⟩) (minpoly ℚ β) = 0 := by
        have h := Polynomial.aeval_algHom_apply σ.toAlgHom (⟨β, hmem⟩ : K)
          (minpoly ℚ (⟨β, hmem⟩ : K))
        rw [minpoly.aeval, map_zero] at h
        simpa [hminK] using h
      have h1 := Polynomial.aeval_algHom_apply K.val (σ ⟨β, hmem⟩) (minpoly ℚ β)
      rw [h0, map_zero] at h1
      simpa [f] using h1
    · exact exists_algEquiv_apply_eq_of_mem_conjFinset hmem
  let stab : Finset (K ≃ₐ[ℚ] K) := Finset.univ.filter (fun σ => f σ = β)
  have hfiber_card : ∀ z ∈ conjFinset β,
      (Finset.univ.filter (fun σ => f σ = z)).card = stab.card := by
    intro z hz
    rw [← himage, Finset.mem_image] at hz
    rcases hz with ⟨σ₀, -, rfl⟩
    refine Finset.card_bij (fun σ _ => σ₀⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab, f] at hσ ⊢
      -- Unfold `AlgEquiv` group multiplication and inversion as composition with `symm`.
      change ((σ₀.symm (σ ⟨β, hmem⟩) : K) : ℂ) = β
      rw [Subtype.ext hσ, σ₀.symm_apply_apply]
    · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab, f] at hτ
      refine ⟨σ₀ * τ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      have h1 : τ ⟨β, hmem⟩ = ⟨β, hmem⟩ := Subtype.ext hτ
      -- Unfold `AlgEquiv` multiplication as composition.
      change ((σ₀ (τ ⟨β, hmem⟩) : K) : ℂ) = (σ₀ ⟨β, hmem⟩ : ℂ)
      rw [h1]
  have hstab_pos : 0 < stab.card := Finset.card_pos.mpr ⟨1, by simp [stab, f]⟩
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (K ≃ₐ[ℚ] K)), f σ ∈ conjFinset β := fun σ _ => by
    rw [← himage]; exact Finset.mem_image_of_mem f (Finset.mem_univ σ)
  have hsum_eq : ∑ σ : K ≃ₐ[ℚ] K, φ (f σ) = (stab.card : ℝ) * ∑ z ∈ conjFinset β, φ z := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    calc ∑ σ ∈ Finset.univ.filter (fun σ => f σ = z), φ (f σ)
        = ∑ _σ ∈ Finset.univ.filter (fun σ => f σ = z), φ z :=
          Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).right]
      _ = (stab.card : ℝ) * φ z := by rw [Finset.sum_const, nsmul_eq_mul, hfiber_card z hz]
  have hcard_eq : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) =
      (stab.card : ℝ) * ((conjFinset β).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    have h2 : ∑ z ∈ conjFinset β, (Finset.univ.filter (fun σ => f σ = z)).card =
        (conjFinset β).card * stab.card := by
      rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ] at h1; rw [h1, h2, mul_comm]; push_cast; rfl
  rw [hsum_eq, hcard_eq, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hstab_pos.ne')]

/-- For algebraic `α` and `P, Q : ℤ[X]`, the average of `φ` over the conjugates of `P(α) / Q(α)`
equals the average of `φ (P(z) / Q(z))` over the conjugates `z` of `α`. -/
private lemma avg_conjFinset_rat_eq {α : ℂ} (hα : IsAlgebraic ℚ α) (P Q : ℤ[X]) (φ : ℂ → ℝ) :
    (∑ w ∈ conjFinset (Polynomial.aeval α P / Polynomial.aeval α Q), φ w) /
        ((conjFinset (Polynomial.aeval α P / Polynomial.aeval α Q)).card : ℝ) =
      (∑ z ∈ conjFinset α, φ (Polynomial.aeval z P / Polynomial.aeval z Q)) /
        ((conjFinset α).card : ℝ) := by
  classical
  obtain ⟨K, hfin, hnorm, hαK⟩ := exists_normal_subfield_mem hα
  let _ : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  have haeval_mem : ∀ R : ℤ[X], Polynomial.aeval α R ∈ K := fun R => by
    have h2 : Polynomial.aeval α R = (Polynomial.aeval (⟨α, hαK⟩ : K) R : ℂ) := by
      simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) (⟨α, hαK⟩ : K) R
    rw [h2]; exact (Polynomial.aeval (⟨α, hαK⟩ : K) R).property
  have hβK : Polynomial.aeval α P / Polynomial.aeval α Q ∈ K :=
    K.div_mem (haeval_mem P) (haeval_mem Q)
  rw [avg_conjFinset_eq_avg_algEquiv (K := K) hβK φ,
    avg_conjFinset_eq_avg_algEquiv (K := K) hαK
      (fun z => φ (Polynomial.aeval z P / Polynomial.aeval z Q))]
  congr 1; apply Finset.sum_congr rfl; intro σ _; congr 1
  have hmap_aeval : ∀ R : ℤ[X],
      (σ ⟨Polynomial.aeval α R, haeval_mem R⟩ : ℂ) =
        Polynomial.aeval (σ ⟨α, hαK⟩ : ℂ) R := fun R => by
    have hsub : (⟨Polynomial.aeval α R, haeval_mem R⟩ : K) =
        Polynomial.aeval (⟨α, hαK⟩ : K) R := Subtype.ext <| by
      simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) (⟨α, hαK⟩ : K) R
    rw [hsub]
    have hσ1 : σ (Polynomial.aeval (⟨α, hαK⟩ : K) R) = Polynomial.aeval (σ ⟨α, hαK⟩) R := by
      simpa using (Polynomial.aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ)
        (⟨α, hαK⟩ : K) R).symm
    rw [hσ1]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) (σ ⟨α, hαK⟩) R).symm
  have hdiv : (⟨Polynomial.aeval α P / Polynomial.aeval α Q, hβK⟩ : K) =
      ⟨Polynomial.aeval α P, haeval_mem P⟩ / ⟨Polynomial.aeval α Q, haeval_mem Q⟩ := rfl
  rw [hdiv, map_div₀]
  -- Coercion of a quotient in the intermediate field `K` is the quotient of coercions.
  change (σ ⟨Polynomial.aeval α P, haeval_mem P⟩ : ℂ) /
      (σ ⟨Polynomial.aeval α Q, haeval_mem Q⟩ : ℂ) = _
  rw [hmap_aeval P, hmap_aeval Q]

private lemma avg_conjFinset_aeval_eq {α : ℂ} (hα : IsAlgebraic ℚ α) (P : ℤ[X]) (φ : ℂ → ℝ) :
    (∑ w ∈ conjFinset (Polynomial.aeval α P), φ w) /
        ((conjFinset (Polynomial.aeval α P)).card : ℝ) =
      (∑ z ∈ conjFinset α, φ (Polynomial.aeval z P)) / ((conjFinset α).card : ℝ) := by
  simpa using avg_conjFinset_rat_eq hα P 1 φ

private lemma isIntegral_aeval_int {α : ℂ} (hint : IsIntegral ℤ α) (P : ℤ[X]) :
    IsIntegral ℤ (Polynomial.aeval α P) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [zsmul_eq_mul]
  exact IsIntegral.mul isIntegral_algebraMap (IsIntegral.pow hint i)

/-- For algebraic `α` and `P : ℤ[X]`, `normTrace (P(α))` is the average of `‖P(z)‖ ^ 2` over the
conjugates `z` of `α`. -/
lemma normTrace_aeval_eq_avg {α : ℂ} (hα : IsAlgebraic ℚ α) (P : ℤ[X]) :
    normTrace (Polynomial.aeval α P) =
      (∑ z ∈ conjFinset α, ‖Polynomial.aeval z P‖ ^ 2) / ((conjFinset α).card : ℝ) := by
  obtain ⟨K, _, _, hαK⟩ := exists_normal_subfield_mem hα
  have hmem : Polynomial.aeval α P ∈ K := by
    have h2 : Polynomial.aeval α P = (Polynomial.aeval (⟨α, hαK⟩ : K) P : ℂ) := by
      simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ) (⟨α, hαK⟩ : K) P
    rw [h2]; exact (Polynomial.aeval (⟨α, hαK⟩ : K) P).property
  have hP : IsAlgebraic ℚ (Polynomial.aeval α P) :=
    (Algebra.IsIntegral.isIntegral (⟨Polynomial.aeval α P, hmem⟩ : K)).map K.val |>.isAlgebraic
  rw [normTrace_of_isAlgebraic hP]
  exact avg_conjFinset_aeval_eq hα P (fun w => ‖w‖ ^ 2)

/-! ### The height `algIntHeight` and Lemmas 11.1.1 and 11.1.2 -/

/-- The archimedean part of the logarithmic Weil height of `α : ℂ`: the average of
`log (max ‖z‖ 1)` over the conjugates `z` of `α`. For an algebraic integer `α` this is the Weil
height `h(α)` of Section 11.1, because the non-archimedean places contribute nothing. For an
algebraic number that is not an integer the non-archimedean contributions are omitted, so
`algIntHeight α` is only a lower bound for `h(α)`. -/
noncomputable def algIntHeight (α : ℂ) : ℝ :=
  (1 / ((conjFinset α).card : ℝ)) * ∑ z ∈ conjFinset α, Real.log (max ‖z‖ 1)

lemma algIntHeight_eq_div (α : ℂ) :
    algIntHeight α =
      (∑ z ∈ conjFinset α, Real.log (max ‖z‖ 1)) / ((conjFinset α).card : ℝ) := by
  unfold algIntHeight; ring

/-- `algIntHeight` is nonnegative. -/
lemma algIntHeight_nonneg (α : ℂ) : 0 ≤ algIntHeight α := by
  rw [algIntHeight_eq_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_nonneg (le_max_right _ _))
    (Nat.cast_nonneg _)

/-- `algIntHeight (α ^ k) = k * algIntHeight α` for algebraic `α`. -/
theorem algIntHeight_pow {α : ℂ} (hα : IsAlgebraic ℚ α) (k : ℕ) :
    algIntHeight (α ^ k) = (k : ℝ) * algIntHeight α := by
  rw [algIntHeight_eq_div, algIntHeight_eq_div]
  have havg := avg_conjFinset_aeval_eq hα (Polynomial.X ^ k) (fun w => Real.log (max ‖w‖ 1))
  simp only [map_pow, Polynomial.aeval_X] at havg
  rw [havg]
  have hterm : ∀ z ∈ conjFinset α,
      Real.log (max ‖z ^ k‖ 1) = (k : ℝ) * Real.log (max ‖z‖ 1) := fun z _ => by
    rw [norm_pow]
    have hmax : max (‖z‖ ^ k) (1 : ℝ) = (max ‖z‖ 1) ^ k := by
      rcases le_total ‖z‖ 1 with h1 | h1
      · rw [max_eq_right h1, one_pow, max_eq_right (pow_le_one₀ (norm_nonneg z) h1)]
      · rw [max_eq_left h1, max_eq_left (one_le_pow₀ h1)]
    rw [hmax, Real.log_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_assoc]

/-- For any conjugate `z` of an algebraic number `α`, `log ‖z‖` is at most the degree of `α`
times `algIntHeight α`. -/
lemma log_norm_le_card_mul_algIntHeight {α z : ℂ} (hα : IsAlgebraic ℚ α)
    (hz : z ∈ conjFinset α) :
    Real.log ‖z‖ ≤ ((conjFinset α).card : ℝ) * algIntHeight α := by
  have hcard_ne : ((conjFinset α).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (conjFinset_nonempty hα).card_pos.ne'
  rw [algIntHeight_eq_div, mul_div_cancel₀ _ hcard_ne]
  have hterm : Real.log ‖z‖ ≤ Real.log (max ‖z‖ 1) := by
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0, Real.log_zero]; exact Real.log_nonneg (le_max_right _ _)
    · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)) (le_max_left _ _)
  exact hterm.trans (Finset.single_le_sum (fun _ _ => Real.log_nonneg (le_max_right _ _)) hz)

/-- The `ℓ¹` norm of an integer polynomial `P`: the sum of the absolute values of its
coefficients, as a real number. (`polyL1Norm` in `Graph/TraceMann.lean` is the same quantity as a
natural number.) -/
noncomputable def polyL1 (P : ℤ[X]) : ℝ :=
  ∑ i ∈ P.support, |(P.coeff i : ℝ)|

lemma polyL1_nonneg (P : ℤ[X]) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A nonzero integer polynomial has `ℓ¹` norm at least `1`. -/
lemma one_le_polyL1 {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ polyL1 P := by
  rcases Polynomial.support_nonempty.mpr hP with ⟨i, hi⟩
  have h1 : (1 : ℝ) ≤ |(P.coeff i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.mp hi)
  unfold polyL1
  exact h1.trans (Finset.single_le_sum (f := fun j => |(P.coeff j : ℝ)|)
    (fun _ _ => abs_nonneg _) hi)

/-- `‖P(z)‖ ≤ ‖P‖₁ * (max ‖z‖ 1) ^ D` for `P : ℤ[X]` of degree at most `D`. -/
private lemma norm_aeval_le_polyL1_mul_pow {P : ℤ[X]} {D : ℕ} (hdeg : P.natDegree ≤ D) (z : ℂ) :
    ‖Polynomial.aeval z P‖ ≤ polyL1 P * (max ‖z‖ 1) ^ D := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc ‖∑ i ∈ Finset.range (D + 1), P.coeff i • z ^ i‖
      ≤ ∑ i ∈ Finset.range (D + 1), ‖P.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (D + 1), |(P.coeff i : ℝ)| * (max ‖z‖ 1) ^ D := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow]
        have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) i).trans
            (pow_le_pow_right₀ (le_max_right _ _) hiD)) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (D + 1), |(P.coeff i : ℝ)|) * (max ‖z‖ 1) ^ D :=
        (Finset.sum_mul _ _ _).symm
    _ = polyL1 P * (max ‖z‖ 1) ^ D := by
        congr 1; unfold polyL1; symm
        refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg)))
          (fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi])

/-- Vanishing of an integer polynomial transfers between Galois conjugates. -/
private lemma aeval_eq_zero_of_mem_conjFinset {α z : ℂ} (hα : IsAlgebraic ℚ α) (Q : ℤ[X])
    (hQ : Polynomial.aeval α Q = 0) (hz : z ∈ conjFinset α) :
    Polynomial.aeval z Q = 0 := by
  have hmin : minpoly ℚ α = minpoly ℚ z :=
    (isGaloisConjugate_iff.mp ((isGaloisConjugate_iff_mem_rootSet hα).mpr
      ((mem_conjFinset_iff hα).mp hz))).right
  have hQ_rat : Polynomial.aeval α (Q.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [Polynomial.aeval_map_algebraMap]
  rcases hmin ▸ minpoly.dvd ℚ α hQ_rat with ⟨R, hR⟩
  have hz0 : Polynomial.aeval z (Q.map (algebraMap ℤ ℚ)) = 0 := by
    rw [hR, map_mul, minpoly.aeval, zero_mul]
  rwa [Polynomial.aeval_map_algebraMap] at hz0

private lemma aeval_ne_zero_of_mem_conjFinset {α z : ℂ} (hα : IsAlgebraic ℚ α) (Q : ℤ[X])
    (hQ : Polynomial.aeval α Q ≠ 0) (hz : z ∈ conjFinset α) :
    Polynomial.aeval z Q ≠ 0 := by
  intro hz0
  have hconj := (isGaloisConjugate_iff_mem_rootSet hα).mpr ((mem_conjFinset_iff hα).mp hz)
  have hα_mem : α ∈ conjFinset z :=
    (mem_conjFinset_iff hconj.isAlgebraic_right).mpr
      ((isGaloisConjugate_iff_mem_rootSet hconj.isAlgebraic_right).mp hconj.symm)
  exact hQ (aeval_eq_zero_of_mem_conjFinset hconj.isAlgebraic_right Q hz0 hα_mem)

/-- For an algebraic integer `α` and `Q : ℤ[X]` with `Q(α) ≠ 0`, the average of `log ‖Q(z)‖`
over `conjFinset α` is nonnegative (since `∏ Q(σ α)` is a nonzero rational integer). -/
private lemma avg_log_norm_aeval_nonneg {α : ℂ} (hint : IsIntegral ℤ α) (Q : ℤ[X])
    (hQ : Polynomial.aeval α Q ≠ 0) :
    0 ≤ (∑ z ∈ conjFinset α, Real.log ‖Polynomial.aeval z Q‖) / ((conjFinset α).card : ℝ) := by
  have hα : IsAlgebraic ℚ α := hint.tower_top.isAlgebraic
  rw [← avg_conjFinset_aeval_eq hα Q (fun w => Real.log ‖w‖)]
  set γ : ℂ := Polynomial.aeval α Q
  have hγ_int : IsIntegral ℤ γ := isIntegral_aeval_int hint Q
  have hγ_alg : IsAlgebraic ℚ γ := hγ_int.tower_top.isAlgebraic
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have hnz : ∀ w ∈ conjFinset γ, ‖w‖ ≠ 0 := fun w hw => norm_ne_zero_iff.mpr <| by
    simpa using aeval_ne_zero_of_mem_conjFinset hγ_alg Polynomial.X (by simpa using hQ) hw
  rw [← Real.log_prod hnz]
  exact Real.log_nonneg (prod_conjFinset_norm_ge_one hγ_int hQ)

/-- **Lemma 11.1.1, in a special case.** For an algebraic integer `α : ℂ` and integer polynomials
`P, Q : ℤ[X]` of degree at most `D` with `Q(α) ≠ 0`,
`algIntHeight (P(α) / Q(α)) ≤ D * algIntHeight α + log (max ‖P‖₁ ‖Q‖₁)`.

This differs from the paper's Lemma 11.1.1 in three ways. The paper prints the lower bound
`h(φ(P)) ≥ deg φ * h(P) + C(φ)`, whereas this is the upper bound, which is the inequality used
in the proof of Lemma 11.1.2. The paper allows any morphism `φ : ℙ¹ → ℙ¹` and any algebraic
point; here `φ = P / Q` has integer coefficients and is evaluated at an algebraic integer. And
`algIntHeight` is the Weil height only for algebraic integers: on the left-hand side it is the
archimedean part of the height of `P(α) / Q(α)`, which need not be an algebraic integer. -/
theorem algIntHeight_rat_le {α : ℂ} (hint : IsIntegral ℤ α) {D : ℕ} (P Q : ℤ[X])
    (hPdeg : P.natDegree ≤ D) (hQdeg : Q.natDegree ≤ D) (hQ : Polynomial.aeval α Q ≠ 0) :
    algIntHeight (Polynomial.aeval α P / Polynomial.aeval α Q) ≤
      (D : ℝ) * algIntHeight α + Real.log (max (polyL1 P) (polyL1 Q)) := by
  have hα : IsAlgebraic ℚ α := hint.tower_top.isAlgebraic
  have hQne : Q ≠ 0 := fun h0 => hQ (by simp [h0])
  set L : ℝ := max (polyL1 P) (polyL1 Q)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((one_le_polyL1 hQne).trans (le_max_right _ _))
  rw [algIntHeight_eq_div, avg_conjFinset_rat_eq hα P Q (fun w => Real.log (max ‖w‖ 1))]
  have hsplit : ∀ z ∈ conjFinset α,
      Real.log (max ‖Polynomial.aeval z P / Polynomial.aeval z Q‖ 1) ≤
        Real.log L + (D : ℝ) * Real.log (max ‖z‖ 1) - Real.log ‖Polynomial.aeval z Q‖ := by
    intro z hz
    have hQn : 0 < ‖Polynomial.aeval z Q‖ :=
      norm_pos_iff.mpr (aeval_ne_zero_of_mem_conjFinset hα Q hQ hz)
    have hmax_div : max ‖Polynomial.aeval z P / Polynomial.aeval z Q‖ 1 =
        max ‖Polynomial.aeval z P‖ ‖Polynomial.aeval z Q‖ / ‖Polynomial.aeval z Q‖ := by
      rw [norm_div]
      rcases le_total ‖Polynomial.aeval z P‖ ‖Polynomial.aeval z Q‖ with hle | hle
      · rw [max_eq_right hle, div_self hQn.ne', max_eq_right ((div_le_one hQn).mpr hle)]
      · rw [max_eq_left hle, max_eq_left ((one_le_div hQn).mpr hle)]
    have hnum_pos : 0 < max ‖Polynomial.aeval z P‖ ‖Polynomial.aeval z Q‖ :=
      lt_of_lt_of_le hQn (le_max_right _ _)
    rw [hmax_div, Real.log_div hnum_pos.ne' hQn.ne']
    have hnum_le : max ‖Polynomial.aeval z P‖ ‖Polynomial.aeval z Q‖ ≤ L * (max ‖z‖ 1) ^ D :=
      max_le
        ((norm_aeval_le_polyL1_mul_pow hPdeg z).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _)))
        ((norm_aeval_le_polyL1_mul_pow hQdeg z).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by positivity) _)))
    have hlog_le := Real.log_le_log hnum_pos hnum_le
    have hmax1_pos : 0 < max ‖z‖ (1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Real.log_mul hL_pos.ne' (pow_pos hmax1_pos D).ne', Real.log_pow] at hlog_le
    linarith
  have hcard_pos : (0 : ℝ) < ((conjFinset α).card : ℝ) :=
    Nat.cast_pos.mpr (conjFinset_nonempty hα).card_pos
  have hsum_le : ∑ z ∈ conjFinset α,
      Real.log (max ‖Polynomial.aeval z P / Polynomial.aeval z Q‖ 1) ≤
      ((conjFinset α).card : ℝ) * Real.log L +
      (D : ℝ) * (∑ z ∈ conjFinset α, Real.log (max ‖z‖ 1)) -
      ∑ z ∈ conjFinset α, Real.log ‖Polynomial.aeval z Q‖ := by
    calc _ ≤ ∑ z ∈ conjFinset α,
            (Real.log L + (D : ℝ) * Real.log (max ‖z‖ 1) - Real.log ‖Polynomial.aeval z Q‖) :=
          Finset.sum_le_sum hsplit
      _ = ((conjFinset α).card : ℝ) * Real.log L +
            (D : ℝ) * (∑ z ∈ conjFinset α, Real.log (max ‖z‖ 1)) -
            ∑ z ∈ conjFinset α, Real.log ‖Polynomial.aeval z Q‖ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
  have hQ_avg := avg_log_norm_aeval_nonneg hint Q hQ
  calc (∑ z ∈ conjFinset α,
          Real.log (max ‖Polynomial.aeval z P / Polynomial.aeval z Q‖ 1)) /
          ((conjFinset α).card : ℝ)
      ≤ (((conjFinset α).card : ℝ) * Real.log L +
          (D : ℝ) * (∑ z ∈ conjFinset α, Real.log (max ‖z‖ 1)) -
          ∑ z ∈ conjFinset α, Real.log ‖Polynomial.aeval z Q‖) /
          ((conjFinset α).card : ℝ) := div_le_div_of_nonneg_right hsum_le hcard_pos.le
    _ = Real.log L + (D : ℝ) * algIntHeight α -
          (∑ z ∈ conjFinset α, Real.log ‖Polynomial.aeval z Q‖) /
            ((conjFinset α).card : ℝ) := by
        rw [sub_div, add_div, mul_div_cancel_left₀ _ hcard_pos.ne', mul_div_assoc,
          algIntHeight_eq_div]
    _ ≤ (D : ℝ) * algIntHeight α + Real.log L := by linarith

/-- Every complex root of `extendRecipPoly Γ v m` is a nonzero algebraic integer. -/
lemma isIntegral_and_ne_zero_of_aeval_extendRecipPoly {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {ρ : ℂ}
    (hρ : Polynomial.aeval ρ (extendRecipPoly Γ v m) = 0) :
    IsIntegral ℤ ρ ∧ ρ ≠ 0 := by
  have hmap := extendRecipPoly_map_complex Γ v m
  have hmonC : ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).Monic := by
    rw [hmap]
    refine Polynomial.monic_prod_of_monic _ _ fun i _ => ?_
    have h1 : (Polynomial.X ^ 2 + (-(Polynomial.C ((extendGraph Γ v m).adjEigenvalues i : ℂ) *
        Polynomial.X) + 1) : ℂ[X]).Monic := by
      apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      · simp [Polynomial.coeff_one]
    convert h1 using 1; ring
  have hmon : (extendRecipPoly Γ v m).Monic := by
    rw [Polynomial.Monic.def]
    have hlc : ((extendRecipPoly Γ v m).leadingCoeff : ℂ) = 1 := by
      have h1 := hmonC.leadingCoeff
      rwa [Polynomial.leadingCoeff_map_of_injective Int.cast_injective] at h1
    exact_mod_cast hlc
  refine ⟨⟨extendRecipPoly Γ v m, hmon, hρ⟩, fun h0 => ?_⟩
  rw [h0] at hρ
  have h1 : ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).eval 0 = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hρ
  rw [hmap, Polynomial.eval_prod] at h1
  simp at h1

/-- **Lemma 11.1.2, with an extra hypothesis.** There exists a constant `c > 0` depending only
on `Γ` and `v` such that for all `m ≥ max (2 * |V|) 1` and every root `ρ` of
`extendRecipPoly Γ v m` that is not a root of `A = graphPolyA Γ v`, we have
`algIntHeight ρ ≤ c / m`.

The paper states this for every root of `F_n`. The hypothesis `A(ρ) ≠ 0` cannot be dropped: a
common root of `A` and its reversal, other than `± 1`, is a root of every `F_n`, and its height
is positive unless it is a root of unity (see `doubleK5_fixed_eigenvalue_three`). The bound is
in terms of `m`, where the paper uses `n = |V| + m`. -/
theorem algIntHeight_le_of_aeval_extendRecipPoly_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    ∃ c : ℝ, 0 < c ∧ ∀ m ≥ max (2 * Fintype.card V) 1, ∀ ρ : ℂ,
      Polynomial.aeval ρ (extendRecipPoly Γ v m) = 0 →
      Polynomial.aeval ρ (graphPolyA Γ v) ≠ 0 →
      algIntHeight ρ ≤ c / (m : ℝ) := by
  set D : ℕ := 2 * Fintype.card V
  set A : ℤ[X] := graphPolyA Γ v
  set P : ℤ[X] := polyRev D A
  set c : ℝ := Real.log (max (polyL1 P) (polyL1 A)) + 1
  have hc_pos : 0 < c := by
    have : 0 ≤ Real.log (max (polyL1 P) (polyL1 A)) := by
      by_cases hA : A = 0
      · simp [P, hA, polyRev_zero, polyL1]
      · exact Real.log_nonneg ((one_le_polyL1 hA).trans (le_max_right _ _))
    linarith
  refine ⟨c, hc_pos, fun m hm ρ hρ hAρ => ?_⟩
  have ⟨hint, _⟩ := isIntegral_and_ne_zero_of_aeval_extendRecipPoly Γ v m hρ
  have hρ_alg : IsAlgebraic ℚ ρ := hint.tower_top.isAlgebraic
  have hform := congrArg (Polynomial.aeval ρ) (extendRecipPoly_formula Γ v m)
  simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, hρ, mul_zero] at hform
  have hpow_eq : ρ ^ (2 * m + 2) = Polynomial.aeval ρ P / Polynomial.aeval ρ A :=
    eq_div_of_mul_eq hAρ (sub_eq_zero.mp hform.symm)
  have h1 : ((2 * m + 2 : ℕ) : ℝ) * algIntHeight ρ = algIntHeight (ρ ^ (2 * m + 2)) :=
    (algIntHeight_pow hρ_alg (2 * m + 2)).symm
  have h2 : algIntHeight (ρ ^ (2 * m + 2)) ≤
      (D : ℝ) * algIntHeight ρ + Real.log (max (polyL1 P) (polyL1 A)) := by
    rw [hpow_eq]
    exact algIntHeight_rat_le hint P A (natDegree_polyRev_le D A) (natDegree_graphPolyA_le Γ v) hAρ
  have hm_ge_D : D ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm)
  have hcoeff_ge : (m : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - (D : ℝ) := by
    have hle_nat : m + D ≤ 2 * m + 2 := by omega
    have : (m : ℝ) + (D : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    linarith
  have hmul : (m : ℝ) * algIntHeight ρ ≤ c := by
    calc (m : ℝ) * algIntHeight ρ
        ≤ (((2 * m + 2 : ℕ) : ℝ) - (D : ℝ)) * algIntHeight ρ :=
          mul_le_mul_of_nonneg_right hcoeff_ge (algIntHeight_nonneg ρ)
      _ = ((2 * m + 2 : ℕ) : ℝ) * algIntHeight ρ - (D : ℝ) * algIntHeight ρ := sub_mul _ _ _
      _ ≤ Real.log (max (polyL1 P) (polyL1 A)) := by linarith
      _ ≤ c := by linarith
  exact (le_div_iff₀ hm_pos).mpr (by linarith)

/-! ### Lemma 11.1.3: the degree of a root of `F_n` grows linearly -/

private lemma im_eq_zero_of_norm_gt_one_of_add_inv_real {z : ℂ} (hz : 1 < ‖z‖)
    (hreal : (z + z⁻¹).im = 0) : z.im = 0 := by
  have hnsq : 1 < Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  have him : (z + z⁻¹).im = z.im * (1 - (Complex.normSq z)⁻¹) := by
    rw [Complex.add_im, Complex.inv_im]; ring
  rw [him] at hreal
  exact (mul_eq_zero.mp hreal).resolve_right (by linarith [inv_lt_one_of_one_lt₀ hnsq])

private lemma realQuadRoot_le_of_le_add_inv {α t : ℝ} (hα : 2 < α) (ht : 1 < t)
    (hle : α ≤ t + t⁻¹) : realQuadRoot α ≤ t := by
  by_contra hlt; push Not at hlt
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hr0 : 0 < realQuadRoot α := lt_trans zero_lt_one (one_lt_realQuadRoot hα)
  have hdiff : (realQuadRoot α + (realQuadRoot α)⁻¹) - (t + t⁻¹) =
      (realQuadRoot α - t) * (t * realQuadRoot α - 1) / (t * realQuadRoot α) := by field_simp; ring
  have hpos : 0 < (realQuadRoot α - t) * (t * realQuadRoot α - 1) / (t * realQuadRoot α) :=
    div_pos (mul_pos (by linarith) (by nlinarith [one_lt_realQuadRoot hα])) (mul_pos ht0 hr0)
  rw [realQuadRoot_add_inv hα.le] at hdiff; linarith

/-- Any nonzero algebraic integer `ρ` that is not a root of unity has a conjugate `z ∈ conjFinset ρ`
with `1 < ‖z‖` (Kronecker's theorem). -/
private lemma exists_conj_norm_gt_one_of_not_rootOfUnity {ρ : ℂ} (hint : IsIntegral ℤ ρ)
    (h0 : ρ ≠ 0) (hnot : ¬ IsRootOfUnity ρ) :
    ∃ z ∈ conjFinset ρ, 1 < ‖z‖ := by
  have hρ : IsAlgebraic ℚ ρ := hint.tower_top.isAlgebraic
  by_contra hall; push Not at hall
  have hM1 : TauCeti.mahlerMeasure ρ = 1 :=
    (PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff_forall_conjugate_norm_le_one
      hint h0).mpr (fun w hw => hall w ((mem_conjFinset_iff hρ).mpr hw))
  exact hnot (isRootOfUnity_iff.mpr
    ((PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff hint h0).mp hM1))

/-- **Lemma 11.1.3, with an extra hypothesis.** There exist `a > 0` and `M : ℕ` depending only
on `Γ` and `v` such that for all `m ≥ M` and every root `ρ` of `extendRecipPoly Γ v m` that is
not a root of `A = graphPolyA Γ v`, either `ρ` is a root of unity or `[ℚ(ρ) : ℚ] ≥ a * m`.

The paper states this for every root of `F_n`; the hypothesis `A(ρ) ≠ 0` is inherited from
`algIntHeight_le_of_aeval_extendRecipPoly_eq_zero` and cannot be dropped. -/
theorem natDegree_minpoly_ge_of_aeval_extendRecipPoly_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    ∃ (a : ℝ) (M : ℕ), 0 < a ∧ ∀ m ≥ M, ∀ ρ : ℂ,
      Polynomial.aeval ρ (extendRecipPoly Γ v m) = 0 →
      Polynomial.aeval ρ (graphPolyA Γ v) ≠ 0 →
      ¬ IsRootOfUnity ρ →
      a * (m : ℝ) ≤ ((minpoly ℚ ρ).natDegree : ℝ) := by
  obtain ⟨M₀, α, hα, hgap⟩ := exists_gap_gt_two Γ v
  obtain ⟨c, hc_pos, hheight⟩ := algIntHeight_le_of_aeval_extendRecipPoly_eq_zero Γ v
  set rα : ℝ := realQuadRoot α
  have hrα : 1 < rα := one_lt_realQuadRoot hα
  set d : ℝ := Real.log rα
  have hd_pos : 0 < d := Real.log_pos hrα
  refine ⟨d / c, max M₀ (max (2 * Fintype.card V) 1), div_pos hd_pos hc_pos,
    fun m hm ρ hρ hAρ hnot => ?_⟩
  have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : max (2 * Fintype.card V) 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm1)
  have ⟨hint, hρ0⟩ := isIntegral_and_ne_zero_of_aeval_extendRecipPoly Γ v m hρ
  have hρ_alg : IsAlgebraic ℚ ρ := hint.tower_top.isAlgebraic
  obtain ⟨z, hz, hz_norm⟩ := exists_conj_norm_gt_one_of_not_rootOfUnity hint hρ0 hnot
  have hz_root := aeval_eq_zero_of_mem_conjFinset hρ_alg (extendRecipPoly Γ v m) hρ hz
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm; linarith
  have hchar_z : Polynomial.aeval (z + z⁻¹) (extendCharpoly Γ v m) = 0 := by
    have hlift := aeval_recipLift (K := ℂ) (extendCharpoly_natDegree Γ v m).le hz0
    rw [← extendRecipPoly_def, hz_root] at hlift
    exact (mul_eq_zero.mp hlift.symm).resolve_left (pow_ne_zero _ hz0)
  obtain ⟨i, hi_eq⟩ := isReal_of_aeval_extendCharpoly_eq_zero Γ v m hchar_z
  have hz_im : z.im = 0 := im_eq_zero_of_norm_gt_one_of_add_inv_real hz_norm
    (by rw [hi_eq, Complex.ofReal_im])
  have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz_im])
  have hnorm_re : ‖z‖ = |z.re| := by
    conv_lhs => rw [hz_real]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have heig_eq : (extendGraph Γ v m).adjEigenvalues i = z.re + (z.re)⁻¹ := by
    apply Complex.ofReal_injective; rw [← hi_eq, hz_real]; push_cast; rfl
  have habs_eig : |(extendGraph Γ v m).adjEigenvalues i| = |z.re| + |z.re|⁻¹ := by
    rw [heig_eq]
    rcases lt_or_gt_of_ne (fun h0 => by rw [h0, abs_zero] at hnorm_re; linarith : z.re ≠ 0) with
      hneg | hpos
    · rw [abs_of_neg hneg, abs_of_neg (by linarith [inv_lt_zero.mpr hneg])]; ring
    · rw [abs_of_pos hpos, abs_of_pos (by positivity)]
  have h2_lt : 2 < |(extendGraph Γ v m).adjEigenvalues i| := by
    rw [habs_eig]
    have ht : 1 < |z.re| := by linarith
    have hid : |z.re| + |z.re|⁻¹ - 2 = (|z.re| - 1) ^ 2 / |z.re| := by
      have : |z.re| ≠ 0 := by linarith
      field_simp; ring
    have hsq : 0 < (|z.re| - 1) ^ 2 / |z.re| := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  have hge_α := hgap m hm0 i h2_lt
  rw [habs_eig] at hge_α
  have hrα_le : rα ≤ ‖z‖ := by
    rw [hnorm_re]; exact realQuadRoot_le_of_le_add_inv hα (by linarith) hge_α
  have hd_le : d ≤ ((minpoly ℚ ρ).natDegree : ℝ) * algIntHeight ρ := by
    rw [← card_conjFinset hρ_alg]
    exact (Real.log_le_log (lt_trans zero_lt_one hrα) hrα_le).trans
      (log_norm_le_card_mul_algIntHeight hρ_alg hz)
  have hprod_le : d ≤ ((minpoly ℚ ρ).natDegree : ℝ) * (c / (m : ℝ)) :=
    hd_le.trans (mul_le_mul_of_nonneg_left (hheight m hm1 ρ hρ hAρ) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
  have hmul := mul_le_mul_of_nonneg_right hprod_le hm_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at hmul
  linarith

/-- For nonzero algebraic `ρ`, `[ℚ(ρ) : ℚ] ≤ 2 * [ℚ(ρ + ρ⁻¹) : ℚ]`. -/
lemma natDegree_minpoly_le_two_mul_add_inv {ρ : ℂ} (hρ : IsAlgebraic ℚ ρ) (h0 : ρ ≠ 0) :
    (minpoly ℚ ρ).natDegree ≤ 2 * (minpoly ℚ (ρ + ρ⁻¹)).natDegree := by
  set μ : ℂ := ρ + ρ⁻¹
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ρ} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hρ.isIntegral
  have hρE : ρ ∈ E := IntermediateField.subset_adjoin ℚ ({ρ} : Set ℂ) (Set.mem_singleton ρ)
  have hμE : μ ∈ E := E.add_mem hρE (E.inv_mem hρE)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({μ} : Set ℂ)
  have hFE : F ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hμE)
  have hμ : IsAlgebraic ℚ μ :=
    (Algebra.IsIntegral.isIntegral (⟨μ, hμE⟩ : E)).map E.val |>.isAlgebraic
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hμ.isIntegral
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  have hFE_le : Module.finrank F E ≤ 2 := by
    let ρE : E := ⟨ρ, hρE⟩
    let μF : F := ⟨μ, IntermediateField.subset_adjoin ℚ ({μ} : Set ℂ) (Set.mem_singleton μ)⟩
    let Q : F[X] := Polynomial.X ^ 2 + (-(Polynomial.C μF * Polynomial.X) + 1)
    have hQ_deg : Q.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      rw [Polynomial.natDegree_neg]; exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hQ_mon : Q.Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 hQ_deg (by simp [Q, Polynomial.coeff_one])
    have hQ_eval : Polynomial.aeval ρE Q = 0 := by
      apply Subtype.ext
      have hval : E.val (Polynomial.aeval ρE Q) = ρ ^ 2 + (-(μ * ρ) + 1) := by
        simp only [Q, map_add, map_neg, map_mul, map_pow, map_one, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rfl
      -- Unfold subtype coercion of `E` as `E.val`.
      change E.val (Polynomial.aeval ρE Q) = 0
      rw [hval]
      -- Unfold `μ` as `ρ + ρ⁻¹`.
      change ρ ^ 2 + (-((ρ + ρ⁻¹) * ρ) + 1) = 0
      field_simp; ring
    have hρE_int : IsIntegral F ρE := ⟨Q, hQ_mon, hQ_eval⟩
    have hmin_deg : (minpoly F ρE).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd F ρE hQ_eval) hQ_mon.ne_zero).trans hQ_deg
    have htop : IntermediateField.adjoin F ({ρE} : Set E) = ⊤ := by
      rw [eq_top_iff]; intro x _
      let S : IntermediateField ℚ ℂ :=
        ((IntermediateField.adjoin F ({ρE} : Set E)).restrictScalars ℚ).map E.val
      have hES : E ≤ S := IntermediateField.adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr
        ⟨ρE, IntermediateField.subset_adjoin F ({ρE} : Set E) (Set.mem_singleton ρE), rfl⟩
      rcases hES x.property with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    have hfin_top : Module.finrank F E =
        Module.finrank F (IntermediateField.adjoin F ({ρE} : Set E)) := by
      rw [htop]; exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq.symm
    rw [hfin_top, IntermediateField.adjoin.finrank hρE_int]; exact hmin_deg
  rw [← IntermediateField.adjoin.finrank hρ.isIntegral,
    ← IntermediateField.adjoin.finrank hμ.isIntegral,
    ← Module.finrank_mul_finrank ℚ F E, mul_comm]
  exact Nat.mul_le_mul_right _ hFE_le

/-- The version of Lemma 11.1.3 for `λ = ρ + ρ⁻¹`, noted after its proof in the paper: there
exist `b > 0` and `M : ℕ` such that for all `m ≥ M` and every root `ρ` of
`extendRecipPoly Γ v m` that is neither a root of `graphPolyA Γ v` nor a root of unity,
`[ℚ(ρ + ρ⁻¹) : ℚ] ≥ b * m`. -/
theorem natDegree_minpoly_add_inv_ge_of_aeval_extendRecipPoly_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    ∃ (b : ℝ) (M : ℕ), 0 < b ∧ ∀ m ≥ M, ∀ ρ : ℂ,
      Polynomial.aeval ρ (extendRecipPoly Γ v m) = 0 →
      Polynomial.aeval ρ (graphPolyA Γ v) ≠ 0 →
      ¬ IsRootOfUnity ρ →
      b * (m : ℝ) ≤ ((minpoly ℚ (ρ + ρ⁻¹)).natDegree : ℝ) := by
  obtain ⟨a, M, ha, hdeg⟩ := natDegree_minpoly_ge_of_aeval_extendRecipPoly_eq_zero Γ v
  refine ⟨a / 2, M, half_pos ha, fun m hm ρ hρ hAρ hnot => ?_⟩
  have ⟨hint, hρ0⟩ := isIntegral_and_ne_zero_of_aeval_extendRecipPoly Γ v m hρ
  have h1 := hdeg m hm ρ hρ hAρ hnot
  have h2 : ((minpoly ℚ ρ).natDegree : ℝ) ≤ 2 * ((minpoly ℚ (ρ + ρ⁻¹)).natDegree : ℝ) := by
    exact_mod_cast natDegree_minpoly_le_two_mul_add_inv hint.tower_top.isAlgebraic hρ0
  linarith

/-! ### Lemma 11.1.4: the normalized trace of `Φ_k(λ)` -/

/-- If `ρ` is a root of unity, then every Galois conjugate of `ρ + ρ⁻¹` has norm `≤ 2`. -/
private lemma norm_conj_le_two_of_isRootOfUnity {ρ z : ℂ} (hρ : IsRootOfUnity ρ)
    (hz : z ∈ conjFinset (ρ + ρ⁻¹)) : ‖z‖ ≤ 2 := by
  obtain ⟨K, _, _, hρK⟩ := exists_normal_subfield_mem hρ.isIntegral.tower_top.isAlgebraic
  have hμK : ρ + ρ⁻¹ ∈ K := K.add_mem hρK (K.inv_mem hρK)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_mem_conjFinset hμK hz
  set ω : ℂ := (σ ⟨ρ, hρK⟩ : ℂ)
  have hω_rou : IsRootOfUnity ω := by
    rcases isRootOfUnity_iff.mp hρ with ⟨n, hn, hpow⟩
    refine isRootOfUnity_iff.mpr ⟨n, hn, ?_⟩
    have hpowK : (⟨ρ, hρK⟩ : K) ^ n = 1 := Subtype.ext (by
      have : K.val ((⟨ρ, hρK⟩ : K) ^ n) = ρ ^ n := by rw [map_pow]; rfl
      exact this.trans hpow)
    have hmap : K.val (σ ((⟨ρ, hρK⟩ : K) ^ n)) = 1 := by rw [hpowK, map_one, map_one]
    rw [map_pow, map_pow] at hmap
    exact hmap
  have hz_eq : z = ω + ω⁻¹ := by
    have hsumK : (⟨ρ + ρ⁻¹, hμK⟩ : K) = ⟨ρ, hρK⟩ + (⟨ρ, hρK⟩ : K)⁻¹ := rfl
    rw [← hσ, hsumK, map_add, map_inv₀]; rfl
  rw [hz_eq]
  calc ‖ω + ω⁻¹‖ ≤ ‖ω‖ + ‖ω⁻¹‖ := norm_add_le _ _
    _ = 2 := by rw [norm_inv, hω_rou.norm_eq_one, inv_one]; norm_num

/-- **Lemma 11.1.4, with an extra hypothesis.** Fix `k : ℕ`. For all sufficiently large `m`,
every eigenvalue `μ` of `extendGraph Γ v m`, written as `μ = ρ + ρ⁻¹` with `ρ ≠ 0` not a root of
`A = graphPolyA Γ v`, satisfies `normTrace (Φ_k(μ)) ≤ 5`, where `Φ_k = scaledChebyshev k`. By
`normTrace_aeval_eq_avg`, `normTrace (Φ_k(μ))` is the average of `Φ_k(σ μ) ^ 2` over the
conjugates of `μ`, as in the paper.

The paper states this for every root of `P_n`. The hypothesis `A(ρ) ≠ 0` cannot be dropped: for
`doubleK5Graph`, `μ = 3` is an eigenvalue for every `m` and `Φ_k(3) ^ 2 > 5` for `k ≥ 1`. -/
theorem normTrace_scaledChebyshev_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (k : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (μ : ℝ) (ρ : ℂ),
      Polynomial.aeval (μ : ℂ) (extendCharpoly Γ v m) = 0 →
      ρ ≠ 0 →
      (μ : ℂ) = ρ + ρ⁻¹ →
      Polynomial.aeval ρ (graphPolyA Γ v) ≠ 0 →
      normTrace (Polynomial.aeval (μ : ℂ) (scaledChebyshev k)) ≤ 5 := by
  classical
  obtain ⟨b, M_deg, hb_pos, hdeg⟩ := natDegree_minpoly_add_inv_ge_of_aeval_extendRecipPoly_eq_zero
      Γ v
  set B : ℝ := (Fintype.card V : ℝ) + 2
  have hB : 2 ≤ B := by simp [B]
  set Mk : ℝ := Polynomial.aeval B (scaledChebyshev k)
  obtain ⟨M_sz, hM_sz⟩ := exists_nat_gt ((2 * (Fintype.card V : ℝ) * Mk ^ 2) / b)
  refine ⟨max M_deg M_sz, fun m hm μ ρ hchar hρ0 hμρ hAρ => ?_⟩
  have hμ_int : IsIntegral ℤ (μ : ℂ) := ⟨extendCharpoly Γ v m, extendCharpoly_monic Γ v m, hchar⟩
  have hμ_alg : IsAlgebraic ℚ (μ : ℂ) := hμ_int.tower_top.isAlgebraic
  rw [normTrace_aeval_eq_avg hμ_alg (scaledChebyshev k)]
  set S : Finset ℂ := conjFinset (μ : ℂ)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (conjFinset_nonempty hμ_alg).card_pos
  have hconj_eig : ∀ z ∈ S,
      ∃ i : Fin (Fintype.card (V ⊕ Fin m)), z = ((extendGraph Γ v m).adjEigenvalues i : ℂ) :=
    fun z hz => isReal_of_aeval_extendCharpoly_eq_zero Γ v m
      (aeval_eq_zero_of_mem_conjFinset hμ_alg (extendCharpoly Γ v m) hchar hz)
  have hcoe_norm : ∀ x : ℝ,
      ‖Polynomial.aeval (x : ℂ) (scaledChebyshev k)‖ = |Polynomial.aeval x (scaledChebyshev k)| :=
    fun x => by
      have h1 : (Polynomial.aeval x (scaledChebyshev k) : ℂ) =
          Polynomial.aeval (x : ℂ) (scaledChebyshev k) := by
        simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x
          (scaledChebyshev k)).symm
      rw [← h1, Complex.norm_real, Real.norm_eq_abs]
  set Sbig : Finset ℂ := S.filter (fun z => 2 < ‖z‖)
  set Ssmall : Finset ℂ := S.filter (fun z => ¬ 2 < ‖z‖)
  have hsmall_bound : ∀ z ∈ Ssmall, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2 ≤ 4 := by
    intro z hz
    rcases hconj_eig z (Finset.mem_filter.mp hz).left with ⟨i, rfl⟩
    have hxi : |(extendGraph Γ v m).adjEigenvalues i| ≤ 2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using le_of_not_gt (Finset.mem_filter.mp hz).right
    rw [hcoe_norm]
    nlinarith [abs_aeval_scaledChebyshev_le_two k hxi,
      abs_nonneg (Polynomial.aeval ((extendGraph Γ v m).adjEigenvalues i) (scaledChebyshev k))]
  have hbig_bound : ∀ z ∈ Sbig, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2 ≤ Mk ^ 2 := by
    intro z hz
    rcases hconj_eig z (Finset.mem_filter.mp hz).left with ⟨i, rfl⟩
    have hleB : |(extendGraph Γ v m).adjEigenvalues i| ≤ B :=
      ((extendGraph Γ v m).abs_adjEigenvalues_le_adjSpectralRadius i).trans
        (adjSpectralRadius_extendGraph_le Γ v m)
    rw [hcoe_norm]
    nlinarith [abs_aeval_scaledChebyshev_le_of_abs_le k hB hleB,
      abs_nonneg (Polynomial.aeval ((extendGraph Γ v m).adjEigenvalues i) (scaledChebyshev k))]
  by_cases hbig_empty : Sbig = ∅
  · have hsum_le : ∑ z ∈ S, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2 ≤ 4 * (S.card : ℝ) := by
      calc ∑ z ∈ S, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2
          ≤ ∑ _z ∈ S, (4 : ℝ) := Finset.sum_le_sum fun z hz => hsmall_bound z <|
            Finset.mem_filter.mpr ⟨hz, fun hgt =>
              Finset.notMem_empty z (hbig_empty ▸ Finset.mem_filter.mpr ⟨hz, hgt⟩)⟩
        _ = 4 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc _ ≤ (4 * (S.card : ℝ)) / (S.card : ℝ) := div_le_div_of_nonneg_right hsum_le hS_pos.le
      _ = 4 := mul_div_cancel_right₀ 4 hS_pos.ne'
      _ ≤ 5 := by norm_num
  · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbig_empty
    have hnot_rou : ¬ IsRootOfUnity ρ := fun hrou => by
      have hle2 := norm_conj_le_two_of_isRootOfUnity hrou
        (by rw [← hμρ]; exact (Finset.mem_filter.mp hz₀).left)
      linarith [(Finset.mem_filter.mp hz₀).right]
    have hrecip_ρ : Polynomial.aeval ρ (extendRecipPoly Γ v m) = 0 := by
      rw [extendRecipPoly_def, aeval_recipLift (extendCharpoly_natDegree Γ v m).le hρ0,
        ← hμρ, hchar, mul_zero]
    have hdeg_ge : b * (m : ℝ) ≤ (S.card : ℝ) := by
      have h1 := hdeg m (le_trans (le_max_left _ _) hm) ρ hrecip_ρ hAρ hnot_rou
      rwa [← hμρ, ← card_conjFinset hμ_alg] at h1
    have hSbig_card : Sbig.card ≤ 2 * Fintype.card V := by
      let f : Sbig → Fin (Fintype.card (V ⊕ Fin m)) :=
        fun z => Classical.choose (hconj_eig z.val (Finset.mem_filter.mp z.property).left)
      have hf_spec : ∀ z : Sbig, z.val = ((extendGraph Γ v m).adjEigenvalues (f z) : ℂ) :=
        fun z => Classical.choose_spec (hconj_eig z.val (Finset.mem_filter.mp z.property).left)
      have hf_inj : Function.Injective f := fun a b hab =>
        Subtype.ext (by rw [hf_spec a, hf_spec b, hab])
      calc Sbig.card = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
        _ ≤ (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
              2 < |(extendGraph Γ v m).adjEigenvalues i|)).card :=
            Finset.card_le_card fun i hi => by
              rcases Finset.mem_image.mp hi with ⟨z, -, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hgt := (Finset.mem_filter.mp z.property).right
              rwa [hf_spec z, Complex.norm_real, Real.norm_eq_abs] at hgt
        _ ≤ 2 * Fintype.card V := card_eigenvalues_abs_gt_two_le Γ v m
    have hsum_le : ∑ z ∈ S, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2 ≤
        (2 * (Fintype.card V : ℝ)) * Mk ^ 2 + 4 * (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun z => 2 < ‖z‖)]
      have h1 : ∑ z ∈ Sbig, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2 ≤
          (2 * (Fintype.card V : ℝ)) * Mk ^ 2 :=
        (Finset.sum_le_sum hbig_bound).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSbig_card) (sq_nonneg _)
      have h2 : ∑ z ∈ Ssmall, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2 ≤ 4 * (S.card : ℝ) :=
        (Finset.sum_le_sum hsmall_bound).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (Ssmall.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_filter_le S _
          linarith
      linarith
    have hbound1 : (2 * (Fintype.card V : ℝ)) * Mk ^ 2 ≤ (S.card : ℝ) := by
      have hm_ge : (M_sz : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
      have h1 := (div_lt_iff₀ hb_pos).mp hM_sz
      have h2 := mul_le_mul_of_nonneg_left hm_ge hb_pos.le
      linarith
    calc (∑ z ∈ S, ‖Polynomial.aeval z (scaledChebyshev k)‖ ^ 2) / (S.card : ℝ)
        ≤ ((S.card : ℝ) + 4 * (S.card : ℝ)) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hS_pos.le
      _ = 5 := by
          rw [show (S.card : ℝ) + 4 * (S.card : ℝ) = 5 * (S.card : ℝ) by ring,
            mul_div_cancel_right₀ 5 hS_pos.ne']

/-! ### Theorem 11.0.1: the largest eigenvalue -/

/-- **Theorem 11.0.1.** For any finite connected simple graph `Γ` on `V` and vertex `v : V`,
there exists `M : ℕ` such that for every `m ≥ M`, either:
1. `extendGraph Γ v m` is a Dynkin diagram `A_n` or `D_n` and every eigenvalue of
   `extendGraph Γ v m` has the form `ζ + ζ⁻¹` for a root of unity `ζ`, or
2. the largest eigenvalue `λ` of `extendGraph Γ v m` (its spectral radius) satisfies `λ > 2`,
   and `ℚ(λ ^ 2)/ℚ` is not an abelian extension (stated as `¬ IsAbelianOverRat (λ ^ 2)`). -/
theorem isDynkinAD_or_adjSpectralRadius_sq_not_abelian {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ M : ℕ, ∀ m ≥ M,
      (IsDynkinAD (extendGraph Γ v m) ∧
        ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
          ∃ ζ : ℂ, IsRootOfUnity ζ ∧
            ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ζ + ζ⁻¹) ∨
      (2 < (extendGraph Γ v m).adjSpectralRadius ∧
        ¬ IsAbelianOverRat (((extendGraph Γ v m).adjSpectralRadius : ℂ) ^ 2)) := by
  by_cases hle : ∀ m : ℕ, (extendGraph Γ v m).adjSpectralRadius ≤ 2
  · exact ⟨0, fun m _ => Or.inl
      ⟨isDynkinAD_of_forall_adjSpectralRadius_le_two hΓ v hle m,
        eigenvalues_eq_rootOfUnity_add_inv_of_adjSpectralRadius_le_two Γ v m (hle m)⟩⟩
  · push Not at hle
    rcases hle with ⟨m₀, hm₀⟩
    have hAne : graphPolyA Γ v ≠ 0 := fun h0 =>
      not_reciprocal_graphPolyA_of_exists_two_lt hΓ v ⟨m₀, hm₀⟩
        ⟨1, 0, Or.inl rfl, by simp [h0, polyRev_zero]⟩
    have hstrict := adjSpectralRadius_extendGraph_strictMono hΓ v
    let ρSeq : ℕ → ℝ := fun m => realQuadRoot ((extendGraph Γ v m).adjSpectralRadius)
    have hρ_inj : ∀ m₁ m₂ : ℕ, m₀ ≤ m₁ → m₀ ≤ m₂ → ρSeq m₁ = ρSeq m₂ → m₁ = m₂ := by
      intro m₁ m₂ hm₁ hm₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (realQuadRoot_strictMono (hm₀.trans_le (hstrict.monotone hm₁)).le
          (hstrict hlt)).ne heq
      · exact (realQuadRoot_strictMono (hm₀.trans_le (hstrict.monotone hm₂)).le
          (hstrict hgt)).ne heq.symm
    have hbad_fin :
        {m : ℕ | m₀ ≤ m ∧ Polynomial.aeval (ρSeq m : ℂ) (graphPolyA Γ v) = 0}.Finite := by
      have hmap_ne : (graphPolyA Γ v).map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
        hAne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
      refine Set.Finite.of_finite_image (f := fun m : ℕ => (ρSeq m : ℂ)) ?_ ?_
      · refine (Finset.finite_toSet
          ((graphPolyA Γ v).map (Int.castRingHom ℂ)).roots.toFinset).subset ?_
        rintro _ ⟨m, hm, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
        simpa [Polynomial.aeval_def] using hm.right
      · intro a ha b hb heq
        exact hρ_inj a b ha.left hb.left (Complex.ofReal_injective heq)
    obtain ⟨N_bad, hN_bad⟩ := hbad_fin.bddAbove
    set M_A : ℕ := max m₀ (N_bad + 1)
    have hM_A_ge : m₀ ≤ M_A := le_max_left _ _
    have hA_ne : ∀ m ≥ M_A, Polynomial.aeval (ρSeq m : ℂ) (graphPolyA Γ v) ≠ 0 := by
      intro m hm hzero
      have := hN_bad ⟨le_trans hM_A_ge hm, hzero⟩
      have : N_bad + 1 ≤ m := le_trans (le_max_right _ _) hm
      omega
    obtain ⟨C, hC⟩ := exists_numRoots_le_of_normTrace_le_five
    obtain ⟨M₀, α, hα, hgap⟩ := exists_gap_gt_two Γ v
    have htend := tendsto_aeval_scaledChebyshev_two_mul hα
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨k, hk⟩ := htend ((C : ℝ) + 1)
    have hΦα : (C : ℝ) < Polynomial.aeval α (scaledChebyshev (2 * k)) := by linarith [hk k le_rfl]
    obtain ⟨M_amp, hamp⟩ := normTrace_scaledChebyshev_le_five Γ v (2 * k)
    refine ⟨max M_A (max M₀ M_amp), fun m hm => Or.inr ?_⟩
    have hm_MA : M_A ≤ m := le_trans (le_max_left _ _) hm
    have hm_M0 : M₀ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm_Mamp : M_amp ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    set μm : ℝ := (extendGraph Γ v m).adjSpectralRadius
    have hμm_gt : 2 < μm := hm₀.trans_le (hstrict.monotone (hM_A_ge.trans hm_MA))
    refine ⟨hμm_gt, fun hab => ?_⟩
    have : Nonempty V := ⟨v⟩
    have hμm_eig : μm = (extendGraph Γ v m).adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
      SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero (extendGraph Γ v m)
    have hμm_char : Polynomial.aeval (μm : ℂ) (extendCharpoly Γ v m) = 0 := by
      have h1 : ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).eval (μm : ℂ) = 0 := by
        rw [extendCharpoly_map_complex, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, Fintype.card_pos⟩ :
          Fin (Fintype.card (V ⊕ Fin m)))) (by simp [hμm_eig])
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h1
    have hμm_int : IsIntegral ℤ (μm : ℂ) :=
      ⟨extendCharpoly Γ v m, extendCharpoly_monic Γ v m, hμm_char⟩
    set β : ℂ := Polynomial.aeval (μm : ℂ) (scaledChebyshev (2 * k))
    have hβ_int : IsIntegral ℤ β := isIntegral_aeval_int hμm_int (scaledChebyshev (2 * k))
    obtain ⟨Q, hQ⟩ := exists_comp_X_sq_scaledChebyshev_two_mul k
    obtain ⟨n, hn_pos, hmem_cyc⟩ := exists_mem_cyclotomic_of_isAbelianOverRat hab
    have hβ_cyc : IsCyclotomicInt β := by
      refine isCyclotomicInt_iff.mpr ⟨hβ_int, n, hn_pos, ?_⟩
      have hβ_eq_Q : β = Polynomial.aeval ((μm : ℂ) ^ 2) Q := by simp [β, hQ, Polynomial.aeval_comp]
      rw [hβ_eq_Q]
      let K := Complex.cyclotomicIntermediateField n
      have h2 : Polynomial.aeval ((μm : ℂ) ^ 2) Q =
          (Polynomial.aeval (⟨(μm : ℂ) ^ 2, hmem_cyc⟩ : K) Q : ℂ) := by
        simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ)
          (⟨(μm : ℂ) ^ 2, hmem_cyc⟩ : K) Q
      rw [h2]; exact (Polynomial.aeval (⟨(μm : ℂ) ^ 2, hmem_cyc⟩ : K) Q).property
    have hρm0 : (ρSeq m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (one_lt_realQuadRoot hμm_gt)).ne'
    have hμρ : (μm : ℂ) = (ρSeq m : ℂ) + (ρSeq m : ℂ)⁻¹ := by
      simpa [ρSeq] using congrArg ((↑) : ℝ → ℂ) (realQuadRoot_add_inv hμm_gt.le).symm
    have hβ_le_C : ‖β‖ ≤ (C : ℝ) :=
      (self_norm_le_house hβ_cyc.isAlgebraic).trans <|
        (house_le_numRoots hβ_cyc).trans <| by
          exact_mod_cast hC β hβ_cyc
            (hamp m hm_Mamp μm (ρSeq m : ℂ) hμm_char hρm0 hμρ (hA_ne m hm_MA))
    have hα_le_μm : α ≤ μm := by
      have h1 := hgap m hm_M0 ⟨0, Fintype.card_pos⟩ (by
        rw [← hμm_eig, abs_of_pos (by linarith)]; exact hμm_gt)
      rwa [← hμm_eig, abs_of_pos (by linarith)] at h1
    have hcoe : β = (Polynomial.aeval μm (scaledChebyshev (2 * k)) : ℂ) := by
      simpa [β] using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) μm
        (scaledChebyshev (2 * k))
    have hmono := aeval_scaledChebyshev_mono (2 * k) hα.le hα_le_μm
    have hβ_gt_C : (C : ℝ) < ‖β‖ := by
      rw [hcoe, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) C])]
      linarith
    linarith

/-! ### An example with a fixed eigenvalue: two copies of `K₅` sharing a vertex -/

/-- Two copies of the complete graph `K₅` sharing the single vertex `0 : Fin 9`: the first on
`{0, 1, 2, 3, 4}` and the second on `{0, 5, 6, 7, 8}`. -/
def doubleK5Graph : SimpleGraph (Fin 9) where
  Adj i j :=
    i ≠ j ∧
      ((i.val ≤ 4 ∧ j.val ≤ 4) ∨
        ((i.val = 0 ∨ 5 ≤ i.val) ∧ (j.val = 0 ∨ 5 ≤ j.val)))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelDoubleK5GraphAdj : DecidableRel doubleK5Graph.Adj := fun i j =>
  inferInstanceAs (Decidable
    (i ≠ j ∧ ((i.val ≤ 4 ∧ j.val ≤ 4) ∨
      ((i.val = 0 ∨ 5 ≤ i.val) ∧ (j.val = 0 ∨ 5 ≤ j.val)))))

/-- `doubleK5Graph` is connected. -/
lemma connected_doubleK5Graph : doubleK5Graph.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 9, doubleK5Graph.Reachable w 0 := fun w => by
    by_cases hw : w = 0
    · subst hw; exact SimpleGraph.Reachable.refl 0
    · refine SimpleGraph.Adj.reachable ⟨hw, ?_⟩
      rcases le_or_gt w.val 4 with hle | hgt
      · exact Or.inl ⟨hle, by omega⟩
      · exact Or.inr ⟨Or.inr (by omega), Or.inl rfl⟩
  exact (h0 u).trans (h0 v).symm

/-- For every `n : ℕ`, `3` is a root of `extendCharpoly doubleK5Graph 0 n`. -/
private lemma aeval_three_extendCharpoly_doubleK5 (n : ℕ) :
    Polynomial.aeval (3 : ℂ) (extendCharpoly doubleK5Graph 0 n) = 0 := by
  let w : Fin 9 ⊕ Fin n → ℝ := fun x =>
    match x with
    | .inl i => if i.val = 0 then 0 else if i.val ≤ 4 then 1 else -1
    | .inr _ => 0
  have hw_ne : w ≠ 0 := fun h0 => by have h1 := congrFun h0 (.inl 1); simp [w] at h1
  have hmulVec : ((extendGraph doubleK5Graph 0 n).adjMatrix ℝ).mulVec w = (3 : ℝ) • w := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type]
    have htail : ∀ y : Fin 9 ⊕ Fin n,
        ∑ j : Fin n, (extendGraph doubleK5Graph 0 n).adjMatrix ℝ y (.inr j) * w (.inr j) = 0 :=
      fun _ => by simp [w]
    rw [htail, add_zero]
    cases x with
    | inr k =>
      simp only [w, mul_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; simp
      · have hnot : ¬ (extendGraph doubleK5Graph 0 n).Adj (.inr k) (.inl i) := by
          simp [extendGraph_adj, hi]
        simp [SimpleGraph.adjMatrix_apply, hnot]
    | inl i =>
      fin_cases i <;>
        simp [w, Fin.sum_univ_succ, SimpleGraph.adjMatrix_apply, extendGraph_adj, doubleK5Graph] <;>
        norm_num
  have hdet0 : ((extendGraph doubleK5Graph 0 n).adjMatrix ℝ - (3 : ℝ) • 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmulVec, sub_self]⟩
  have hchar3_real : ((extendGraph doubleK5Graph 0 n).adjMatrix ℝ).charpoly.eval 3 = 0 := by
    have h1 := (extendGraph doubleK5Graph 0 n).eval_signedAdjCharpoly ℝ 3
    rw [hdet0] at h1
    have h3 := congrArg (Polynomial.eval (3 : ℝ))
      ((extendGraph doubleK5Graph 0 n).signedAdjCharpoly_eq_neg_one_pow_mul_charpoly ℝ)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one] at h3
    rw [h1] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have hreal : Polynomial.aeval (3 : ℝ) (extendCharpoly doubleK5Graph 0 n) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (congrArg (Polynomial.eval (3 : ℝ)) (extendCharpoly_map_real doubleK5Graph 0 n)).trans
      hchar3_real
  have hcoe := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) (3 : ℝ)
    (extendCharpoly doubleK5Graph 0 n)
  simpa [hreal] using hcoe

/-- For `Γ = doubleK5Graph` and `v = 0`, and for every `m : ℕ`:
1. `3` is an eigenvalue of `extendGraph Γ v m` (an eigenvector is `+1` on `{1, ..., 4}`, `-1` on
   `{5, ..., 8}` and `0` on the shared vertex and the attached path);
2. `ρ = (3 + √5) / 2`, which satisfies `ρ + ρ⁻¹ = 3`, is a root of `extendRecipPoly Γ v m`;
3. `ρ` is a root of `graphPolyA Γ v`.

This shows that the hypothesis `aeval ρ (graphPolyA Γ v) ≠ 0` is not vacuous, and it is the
example behind the extra hypothesis in Lemmas 11.1.2 to 11.1.4: `ρ` is not a root of unity and
is a root of every `F_n`. The statement itself says nothing about heights or degrees; that `ρ`
has degree `2` and positive height, which is what contradicts the paper's statements of those
lemmas, is not proved here. -/
theorem doubleK5_fixed_eigenvalue_three (m : ℕ) :
    (∃ i : Fin (Fintype.card (Fin 9 ⊕ Fin m)),
        (extendGraph doubleK5Graph 0 m).adjEigenvalues i = 3) ∧
    Polynomial.aeval (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
      (extendRecipPoly doubleK5Graph 0 m) = 0 ∧
    Polynomial.aeval (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
      (graphPolyA doubleK5Graph 0) = 0 := by
  obtain ⟨i, hi⟩ := isReal_of_aeval_extendCharpoly_eq_zero doubleK5Graph 0 m
    (aeval_three_extendCharpoly_doubleK5 m)
  set r : ℝ := (3 + Real.sqrt 5) / 2
  have hr_gt1 : 1 < r := by
    have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_add_inv : r + r⁻¹ = 3 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hprod : r * ((3 - Real.sqrt 5) / 2) = 1 := by dsimp [r]; nlinarith
    rw [inv_eq_of_mul_eq_one_right hprod]; dsimp [r]; ring
  have hρ_recip : ∀ n : ℕ, Polynomial.aeval (r : ℂ) (extendRecipPoly doubleK5Graph 0 n) = 0 := by
    intro n
    rw [extendRecipPoly_def, aeval_recipLift (extendCharpoly_natDegree doubleK5Graph 0 n).le
      (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    have hsumC : (r : ℂ) + (r : ℂ)⁻¹ = 3 := by
      simpa using congrArg ((↑) : ℝ → ℂ) hr_add_inv
    rw [hsumC, aeval_three_extendCharpoly_doubleK5 n, mul_zero]
  refine ⟨⟨i, Complex.ofReal_injective hi.symm⟩, hρ_recip m, ?_⟩
  have h1 := congrArg (Polynomial.aeval (r : ℂ)) (extendRecipPoly_formula doubleK5Graph 0 0)
  have h2 := congrArg (Polynomial.aeval (r : ℂ)) (extendRecipPoly_formula doubleK5Graph 0 1)
  simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, hρ_recip 0, hρ_recip 1,
    mul_zero] at h1 h2
  have hsub : ((r : ℂ) ^ 4 - (r : ℂ) ^ 2) *
      Polynomial.aeval (r : ℂ) (graphPolyA doubleK5Graph 0) = 0 := by
    linear_combination h1 - h2
  have hfac : (r : ℂ) ^ 4 - (r : ℂ) ^ 2 ≠ 0 := fun h0 => by
    have hreal : r ^ 4 - r ^ 2 = 0 := Complex.ofReal_injective (by simpa using h0)
    have hsq : r ^ 2 * (r ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h <;> nlinarith
  exact (mul_eq_zero.mp hsub).resolve_left hfac

end Papers.arxiv_1004_0665
