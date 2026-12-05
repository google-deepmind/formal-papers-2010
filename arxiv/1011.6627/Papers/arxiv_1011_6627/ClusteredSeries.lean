module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelio Alves, Yi-Kuo Yu, "Combining
   independent, arbitrarily weighted P-values: a new solution to an old problem using a novel
   expansion with controllable accuracy", arXiv:1011.6627, https://arxiv.org/abs/1011.6627.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1011_6627.DensityFourier
public import Papers.arxiv_1011_6627.PoleExpansion

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Clustered Rates, Unclustered Fourier Density, and Convergent Density Series

This module defines the flattened inverse weights, weights, and exact probability densities for
clustered P-value combinations, proves finite-product infinite sum lemmas and complex Fourier-pole
rational series, formalizes the unclustered Fourier-integral representation Eq. (26), and
proves the unconditionally convergent multi-index density expansion for `clusteredTildePDF`.

## Main declarations

* `clusteredFlatRates`, `clusteredFlatWeights`, `clusteredFlatPDF`, `clusteredTildePDF`,
  `partialDegBall`: flattened inverse weights and weights for clustered inputs, clustered P-value
  densities, and multi-index total-degree balls `{d : κ → ℕ | ∑ k, d k ≤ D}`.
* `hasSum_fintype_prod_of_summable_norm`, `hasSum_inv_add_I_mul_clusterSymCoeff`,
  `hasSum_multi_cluster_prod_inv_add_I_mul`: finite-product Cauchy-type infinite sum lemmas and
  single- and multi-cluster complex Fourier-pole rational series.
* `ofReal_clusteredFlatPDF_eq_fourier_integral`, `ofReal_clusteredTildePDF_eq_fourier_integral`,
  `hasSum_clusteredTildePDF_groupedTildePDF`: Fourier representation of the unclustered density
  Eq. (26) and exact convergent multi-index expansion of `clusteredTildePDF`.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627v1`), Section 5,
lines 486–560:

* Eq. (26): `ofReal_clusteredFlatPDF_eq_fourier_integral` and
  `ofReal_clusteredTildePDF_eq_fourier_integral`.
* Density expansion series (Eq. (31)): `hasSum_clusteredTildePDF_groupedTildePDF`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Finset

namespace Papers.arxiv_1011_6627

/-! ### Section 1: Clustered Flat Carriers, Densities, and Degree Balls -/

section ClusteredDefs

/-- Flattened inverse-weight rate vector `(k, j) ↦ r k + η k j` across clusters `k : κ` and
members `j : Fin (n k)`. -/
def clusteredFlatRates {κ : Type*} {n : κ → ℕ} (r : κ → ℝ) (η : ∀ k, Fin (n k) → ℝ)
    (idx : Σ k : κ, Fin (n k)) : ℝ :=
  r idx.1 + η idx.1 idx.2

/-- Unfolding theorem for `clusteredFlatRates`. -/
theorem clusteredFlatRates_def {κ : Type*} {n : κ → ℕ} (r : κ → ℝ) (η : ∀ k, Fin (n k) → ℝ) :
    clusteredFlatRates r η = fun idx ↦ r idx.1 + η idx.1 idx.2 :=
  rfl

@[simp, grind =]
theorem clusteredFlatRates_apply {κ : Type*} {n : κ → ℕ} (r : κ → ℝ) (η : ∀ k, Fin (n k) → ℝ)
    (idx : Σ k : κ, Fin (n k)) :
    clusteredFlatRates r η idx = r idx.1 + η idx.1 idx.2 :=
  rfl

/-- Flattened weight vector `(k, j) ↦ (r k + η k j)⁻¹` associated with clustered inverse weights
`r k + η k j`. -/
def clusteredFlatWeights {κ : Type*} {n : κ → ℕ} (r : κ → ℝ) (η : ∀ k, Fin (n k) → ℝ)
    (idx : Σ k : κ, Fin (n k)) : ℝ :=
  (r idx.1 + η idx.1 idx.2)⁻¹

/-- Unfolding theorem for `clusteredFlatWeights`. -/
theorem clusteredFlatWeights_def {κ : Type*} {n : κ → ℕ} (r : κ → ℝ)
    (η : ∀ k, Fin (n k) → ℝ) :
    clusteredFlatWeights r η = fun idx ↦ (r idx.1 + η idx.1 idx.2)⁻¹ :=
  rfl

@[simp, grind =]
theorem clusteredFlatWeights_apply {κ : Type*} {n : κ → ℕ} (r : κ → ℝ)
    (η : ∀ k, Fin (n k) → ℝ) (idx : Σ k : κ, Fin (n k)) :
    clusteredFlatWeights r η idx = (r idx.1 + η idx.1 idx.2)⁻¹ :=
  rfl

/-- Exact probability density function `f(τ)` at threshold `τ` for the clustered product with
inverse weights `r k + η k j`, expressed via the Jacobian-transformed hypoexponential density. -/
def clusteredFlatPDF {κ : Type*} [Fintype κ] {n : κ → ℕ} (τ : ℝ) (r : κ → ℝ)
    (η : ∀ k, Fin (n k) → ℝ) : ℝ :=
  τ⁻¹ * TauCeti.Probability.hypoexponentialPDFReal (clusteredFlatRates r η) (-Real.log τ)

/-- Defining formula for `clusteredFlatPDF`. -/
theorem clusteredFlatPDF_def {κ : Type*} [Fintype κ] {n : κ → ℕ} (τ : ℝ) (r : κ → ℝ)
    (η : ∀ k, Fin (n k) → ℝ) :
    clusteredFlatPDF τ r η =
      τ⁻¹ * TauCeti.Probability.hypoexponentialPDFReal (clusteredFlatRates r η) (-Real.log τ) :=
  rfl

/-- Normalized clustered density `f(τ) / ∏ k, ∏ j, (r k + η k j)`. -/
def clusteredTildePDF {κ : Type*} [Fintype κ] {n : κ → ℕ} (τ : ℝ) (r : κ → ℝ)
    (η : ∀ k, Fin (n k) → ℝ) : ℝ :=
  clusteredFlatPDF τ r η / ∏ k, ∏ j : Fin (n k), (r k + η k j)

/-- Defining formula for `clusteredTildePDF`. -/
theorem clusteredTildePDF_def {κ : Type*} [Fintype κ] {n : κ → ℕ} (τ : ℝ) (r : κ → ℝ)
    (η : ∀ k, Fin (n k) → ℝ) :
    clusteredTildePDF τ r η =
      clusteredFlatPDF τ r η / ∏ k, ∏ j : Fin (n k), (r k + η k j) :=
  rfl

/-- When all clustered inverse weights `r k + η k j` are nonzero, multiplying
`clusteredTildePDF τ r η` by `∏ k, ∏ j, (r k + η k j)` recovers `clusteredFlatPDF τ r η`. -/
theorem prod_mul_clusteredTildePDF_eq {κ : Type*} [Fintype κ] {n : κ → ℕ} (τ : ℝ) {r : κ → ℝ}
    {η : ∀ k, Fin (n k) → ℝ} (hpos : ∀ k j, r k + η k j ≠ 0) :
    (∏ k, ∏ j : Fin (n k), (r k + η k j)) * clusteredTildePDF τ r η =
      clusteredFlatPDF τ r η := by
  have hne : (∏ k, ∏ j : Fin (n k), (r k + η k j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦ hpos k j
  rw [clusteredTildePDF_def, mul_div_cancel₀ _ hne]

/-- At zero within-cluster deviations `η = 0`, `clusteredFlatPDF` coincides with `groupedPDF` for
positive group sizes, positive injective cluster rates, and `τ ∈ (0, 1)`. -/
theorem clusteredFlatPDF_zero_eq_groupedPDF {κ : Type*} [Fintype κ] [DecidableEq κ] {n : κ → ℕ}
    {r : κ → ℝ} {τ : ℝ} (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k)
    (hinj : Function.Injective r) (hτ : τ ∈ Ioo 0 1) :
    clusteredFlatPDF (n := n) τ r (fun _ _ ↦ 0) = groupedPDF τ r n := by
  have hrate : clusteredFlatRates (n := n) r (fun _ _ ↦ (0 : ℝ)) = groupedInvWeights n r := by
    ext idx
    simp [clusteredFlatRates_apply, groupedInvWeights_apply]
  rw [clusteredFlatPDF_def, hrate, groupedPDF_eq_inv_mul_hypoexponentialPDFReal hn hr hinj hτ]

/-- Multi-index total-degree ball `{d : κ → ℕ | ∑ k, d k ≤ D}`. -/
def partialDegBall (κ : Type*) [Fintype κ] [DecidableEq κ] (D : ℕ) : Finset (κ → ℕ) :=
  (Finset.range (D + 1)).biUnion fun m ↦ (Finset.univ : Finset κ).piAntidiag m

/-- Unfolding theorem for `partialDegBall`. -/
theorem partialDegBall_def (κ : Type*) [Fintype κ] [DecidableEq κ] (D : ℕ) :
    partialDegBall κ D =
      (Finset.range (D + 1)).biUnion fun m ↦ (Finset.univ : Finset κ).piAntidiag m :=
  rfl

@[simp, grind =]
theorem mem_partialDegBall_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {D : ℕ} {d : κ → ℕ} :
    d ∈ partialDegBall κ D ↔ ∑ k, d k ≤ D := by
  simp [partialDegBall_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag]

/-- Decomposition of a sum over `partialDegBall κ D` into homogeneous degree shells `m ≤ D`. -/
theorem sum_partialDegBall_eq {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (D : ℕ) (F : (κ → ℕ) → M) :
    ∑ d ∈ partialDegBall κ D, F d =
      ∑ m ∈ Finset.range (D + 1), ∑ d ∈ (Finset.univ : Finset κ).piAntidiag m, F d := by
  rw [partialDegBall_def, Finset.sum_biUnion]
  intro m₁ _ m₂ _ hne
  refine Finset.disjoint_left.2 fun d hd₁ hd₂ ↦ ?_
  have h1 : ∑ k, d k = m₁ := (Finset.mem_piAntidiag.1 hd₁).1
  have h2 : ∑ k, d k = m₂ := (Finset.mem_piAntidiag.1 hd₂).1
  exact hne (h1.symm.trans h2)

end ClusteredDefs

/-! ### Section 2: Finite-Product Infinite Sums and Multi-Cluster Complex Pole Series -/

section MultiClusterSeries

private lemma hasSum_and_summable_norm_fin_prod {E : Type*} [NormedCommRing E] [CompleteSpace E] :
    ∀ (m : ℕ) (a : Fin m → ℕ → E) (s : Fin m → E),
      (∀ k, HasSum (a k) (s k)) → (∀ k, Summable fun d ↦ ‖a k d‖) →
      HasSum (fun d : Fin m → ℕ ↦ ∏ k, a k (d k)) (∏ k, s k) ∧
        Summable (fun d : Fin m → ℕ ↦ ‖∏ k, a k (d k)‖)
  | 0, a, s, _, _ => by
    let e : Unit ≃ (Fin 0 → ℕ) :=
      { toFun := fun _ _ ↦ 0
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun d ↦ funext fun i ↦ Fin.elim0 i }
    have h1 : HasSum (fun _ : Unit ↦ (1 : E)) 1 := by simp
    have h0 : HasSum (fun _ : Fin 0 → ℕ ↦ (1 : E)) 1 := e.symm.hasSum_iff.2 h1
    refine ⟨?_, Summable.of_finite⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact h0.congr_fun fun _ ↦ by simp
  | m + 1, a, s, ha, hnorm => by
    obtain ⟨ih_sum, ih_norm⟩ := hasSum_and_summable_norm_fin_prod m (fun i ↦ a i.succ)
      (fun i ↦ s i.succ) (fun i ↦ ha i.succ) (fun i ↦ hnorm i.succ)
    let u : ℕ → E := a 0
    let v : (Fin m → ℕ) → E := fun d' ↦ ∏ i : Fin m, a i.succ (d' i)
    have hu_norm : Summable fun x ↦ ‖u x‖ := hnorm 0
    have hprod_summ : Summable fun p : ℕ × (Fin m → ℕ) ↦ u p.1 * v p.2 :=
      summable_mul_of_summable_norm hu_norm ih_norm
    have hprod_norm : Summable fun p : ℕ × (Fin m → ℕ) ↦ ‖u p.1 * v p.2‖ :=
      hu_norm.mul_norm ih_norm
    have hprod_tsum : (∑' p : ℕ × (Fin m → ℕ), u p.1 * v p.2) =
        (∑' x, u x) * ∑' y, v y :=
      (tsum_mul_tsum_of_summable_norm hu_norm ih_norm).symm
    have hprod_hasSum : HasSum (fun p : ℕ × (Fin m → ℕ) ↦ u p.1 * v p.2) (∏ k, s k) := by
      have h := hprod_summ.hasSum
      rw [hprod_tsum, (ha 0).tsum_eq, ih_sum.tsum_eq, ← Fin.prod_univ_succ s] at h
      exact h
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun d ↦ (d 0, Fin.tail d)
        left_inv := fun p ↦ Prod.ext rfl (by ext i; simp)
        right_inv := fun d ↦ Fin.cons_self_tail d }
    have hval : ∀ d : Fin (m + 1) → ℕ, u (e.symm d).1 * v (e.symm d).2 = ∏ k, a k (d k) := by
      intro d
      exact (Fin.prod_univ_succ fun k ↦ a k (d k)).symm
    refine ⟨?_, ?_⟩
    · refine ((e.symm.hasSum_iff).2 hprod_hasSum).congr_fun fun d ↦ ?_
      simpa only [Function.comp_apply] using (hval d).symm
    · refine ((e.symm.summable_iff).2 hprod_norm).congr fun d ↦ ?_
      simpa only [Function.comp_apply] using congrArg norm (hval d)

/-- **Infinite product of absolutely convergent series**: for any finite index type `κ` and
complete normed commutative ring `E`, multiplying absolutely convergent series `∑' d, a k d = s k`
yields a convergent multi-index series over `κ → ℕ` with sum `∏ k, s k`. -/
theorem hasSum_fintype_prod_of_summable_norm {κ E : Type*} [Fintype κ] [NormedCommRing E]
    [CompleteSpace E] {a : κ → ℕ → E} {s : κ → E}
    (ha : ∀ k, HasSum (a k) (s k)) (hnorm : ∀ k, Summable fun d ↦ ‖a k d‖) :
    HasSum (fun d : κ → ℕ ↦ ∏ k : κ, a k (d k)) (∏ k : κ, s k) ∧
      Summable (fun d : κ → ℕ ↦ ‖∏ k : κ, a k (d k)‖) := by
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨hfin_sum, hfin_norm⟩ := hasSum_and_summable_norm_fin_prod (Fintype.card κ)
    (fun i ↦ a (eκ.symm i)) (fun i ↦ s (eκ.symm i))
    (fun i ↦ ha (eκ.symm i)) (fun i ↦ hnorm (eκ.symm i))
  let eπ : (Fin (Fintype.card κ) → ℕ) ≃ (κ → ℕ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℕ) eκ.symm
  have hprod_s : (∏ i : Fin (Fintype.card κ), s (eκ.symm i)) = ∏ k : κ, s k :=
    eκ.symm.prod_comp s
  have hval : ∀ d : κ → ℕ, (∏ i : Fin (Fintype.card κ), a (eκ.symm i) (eπ.symm d i)) =
      ∏ k : κ, a k (d k) := by
    intro d
    have hcomp : ∀ i : Fin (Fintype.card κ), eπ.symm d i = d (eκ.symm i) := fun i ↦ by simp [eπ]
    simp_rw [hcomp]
    exact eκ.symm.prod_comp fun k ↦ a k (d k)
  rw [hprod_s] at hfin_sum
  refine ⟨?_, ?_⟩
  · refine (eπ.symm.hasSum_iff.2 hfin_sum).congr_fun fun d ↦ ?_
    simpa only [Function.comp_apply] using (hval d).symm
  · refine (eπ.symm.summable_iff.2 hfin_norm).congr fun d ↦ ?_
    simpa only [Function.comp_apply] using congrArg norm (hval d)

private lemma norm_ofReal_mul_I_div_lt_one {q r ηj : ℝ} (hr : 0 < r) (hη : |ηj| < r) :
    ‖(ηj : ℂ) * (Complex.I / ((q : ℂ) + Complex.I * r))‖ < 1 := by
  have him : ((q : ℂ) + Complex.I * r).im = r := by simp
  have hle : r ≤ ‖(q : ℂ) + Complex.I * r‖ := by
    simpa [him, abs_of_pos hr] using Complex.abs_im_le_norm ((q : ℂ) + Complex.I * r)
  have hw_pos : 0 < ‖(q : ℂ) + Complex.I * r‖ := hr.trans_le hle
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div]
  calc
    |ηj| * ‖(q : ℂ) + Complex.I * r‖⁻¹ < r * ‖(q : ℂ) + Complex.I * r‖⁻¹ :=
      mul_lt_mul_of_pos_right hη (inv_pos.2 hw_pos)
    _ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hr hle) hr.le
    _ = 1 := mul_inv_cancel₀ hr.ne'

private lemma add_I_mul_ofReal_ne_zero {q r : ℝ} (hr : 0 < r) :
    (q : ℂ) + Complex.I * r ≠ 0 := by
  intro h
  have him : ((q : ℂ) + Complex.I * r).im = r := by simp
  rw [h, Complex.zero_im] at him
  exact hr.ne' him.symm

/-- Single-cluster complex rational generating identity at real frequency `q`: when `0 < r` and
`|η j| < r` for every member `j`, the shifted pole product `∏ j, (q + I * (r + η j))⁻¹` expands
as the convergent geometric series `∑' d, clusterSymCoeff η d * I ^ d / (q + I * r) ^ (n + d)`. -/
theorem hasSum_inv_add_I_mul_clusterSymCoeff {n : ℕ} (q : ℝ) {r : ℝ} {η : Fin n → ℝ}
    (hr : 0 < r) (hη : ∀ j, |η j| < r) :
    HasSum (fun d : ℕ ↦
        (clusterSymCoeff η d : ℂ) * Complex.I ^ d / ((q : ℂ) + Complex.I * r) ^ (n + d))
      (∏ j : Fin n, (1 / ((q : ℂ) + Complex.I * ((r : ℂ) + η j)))) := by
  let w : ℂ := (q : ℂ) + Complex.I * r
  have hw_ne : w ≠ 0 := add_I_mul_ofReal_ne_zero hr
  let z : ℂ := Complex.I / w
  have hz : ∀ j : Fin n, ‖(η j : ℂ) * z‖ < 1 := fun j ↦ norm_ofReal_mul_I_div_lt_one hr (hη j)
  have hbase := (hasSum_clusterSymCoeff_mul_pow_complex hz).mul_left (1 / w ^ n)
  have hprod : (1 / w ^ n) * (∏ j : Fin n, (1 + (η j : ℂ) * z)⁻¹) =
      ∏ j : Fin n, (1 / ((q : ℂ) + Complex.I * ((r : ℂ) + η j))) := by
    have hpow : (1 / w ^ n) = ∏ _j : Fin n, (1 / w) := by simp [one_div]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hden : (q : ℂ) + Complex.I * ((r : ℂ) + η j) = w * (1 + (η j : ℂ) * z) := by
      calc
        (q : ℂ) + Complex.I * ((r : ℂ) + η j) = w + Complex.I * η j := by
          dsimp only [w]; ring
        _ = w * (1 + (η j : ℂ) * z) := by
          dsimp only [z]
          field_simp [hw_ne]
    rw [hden, one_div, one_div, mul_inv]
  rw [hprod] at hbase
  refine hbase.congr_fun fun d ↦ ?_
  simp only [w, z, div_pow, pow_add]
  ring

private lemma summable_norm_inv_add_I_mul_clusterSymCoeff {n : ℕ} (q : ℝ) {r : ℝ}
    {η : Fin n → ℝ} (hr : 0 < r) (hη : ∀ j, |η j| < r) :
    Summable (fun d : ℕ ↦
      ‖(clusterSymCoeff η d : ℂ) * Complex.I ^ d / ((q : ℂ) + Complex.I * r) ^ (n + d)‖) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : ∀ d ≠ 0,
        ‖(clusterSymCoeff η d : ℂ) * Complex.I ^ d / ((q : ℂ) + Complex.I * r) ^ (0 + d)‖ = 0 := by
      intro d hd
      have hc : clusterSymCoeff η d = 0 := by
        rw [clusterSymCoeff_def]
        have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
        rw [hempty, Finset.piAntidiag_empty_of_ne_zero hd, Finset.sum_empty]
      simp [hc]
    exact summable_of_ne_finset_zero (s := {0}) fun d hd ↦ hzero d (by simpa using hd)
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let δ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j ↦ |η j|
    have hη_le : ∀ j, |η j| ≤ δ := fun j ↦ Finset.le_sup' (fun j ↦ |η j|) (Finset.mem_univ j)
    have hδ_lt : δ < r := by
      obtain ⟨j₀, -, hj₀⟩ :=
        Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j ↦ |η j|
      rw [show δ = |η j₀| from hj₀]
      exact hη j₀
    have hδ_nn : 0 ≤ δ := (abs_nonneg (η ⟨0, hn⟩)).trans (hη_le ⟨0, hn⟩)
    have hxr : |δ / r| < 1 := by
      rw [abs_of_nonneg (div_nonneg hδ_nn hr.le)]
      exact (div_lt_one hr).2 hδ_lt
    have hs := (hasSum_choose_mul_pow_of_lt_one hn hxr).summable.mul_left ((r ^ n)⁻¹)
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_
    have him : ((q : ℂ) + Complex.I * r).im = r := by simp
    have hr_le : r ≤ ‖(q : ℂ) + Complex.I * r‖ := by
      simpa [him, abs_of_pos hr] using Complex.abs_im_le_norm ((q : ℂ) + Complex.I * r)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_I,
      one_pow, mul_one, norm_pow, div_eq_mul_inv]
    calc
      |clusterSymCoeff η d| * (‖(q : ℂ) + Complex.I * r‖ ^ (n + d))⁻¹
          ≤ ((Nat.choose (n - 1 + d) d : ℝ) * δ ^ d) * (r ^ (n + d))⁻¹ := by
            refine mul_le_mul (abs_clusterSymCoeff_le hn hη_le) ?_ (by positivity) (by positivity)
            exact inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hr_le _)
      _ = (r ^ n)⁻¹ * ((Nat.choose (n - 1 + d) d : ℝ) * (δ / r) ^ d) := by
            rw [pow_add, mul_inv, div_pow]
            ring

/-- Multi-cluster complex rational generating identity at real frequency `q`: when `0 < r k` and
`|η k j| < r k` for all `k, j`, the product of shifted poles expands as an absolutely convergent
multi-index series over `d : κ → ℕ`. -/
theorem hasSum_multi_cluster_prod_inv_add_I_mul {κ : Type*} [Fintype κ] {n : κ → ℕ} (q : ℝ)
    {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} (hr : ∀ k, 0 < r k) (hη : ∀ k j, |η k j| < r k) :
    HasSum (fun d : κ → ℕ ↦ ∏ k : κ,
        ((clusterSymCoeff (η k) (d k) : ℂ) * Complex.I ^ (d k) /
          ((q : ℂ) + Complex.I * r k) ^ (n k + d k)))
      (∏ k : κ, ∏ j : Fin (n k), (1 / ((q : ℂ) + Complex.I * ((r k : ℂ) + η k j)))) :=
  (hasSum_fintype_prod_of_summable_norm
    (fun k ↦ hasSum_inv_add_I_mul_clusterSymCoeff q (hr k) (hη k))
    (fun k ↦ summable_norm_inv_add_I_mul_clusterSymCoeff q (hr k) (hη k))).1

end MultiClusterSeries

/-! ### Section 3: Unclustered Fourier Integral Eq. (26) and Convergent Density Series -/

section ConvergentDensitySeries

/-- **Unclustered Fourier-integral representation Eq. (26)**: when total multiplicity is at
least `2`, all shifted inverse weights `r k + η k j` are positive, and `τ ∈ (0, 1)`,
`(clusteredFlatPDF τ r η : ℂ)` equals `(∏ k, ∏ j, (r k + η k j)) * I ^ (∑ k, n k)` times the
Fourier integral of the shifted pole product. -/
theorem ofReal_clusteredFlatPDF_eq_fourier_integral {κ : Type*} [Fintype κ] {n : κ → ℕ}
    {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hcard : 2 ≤ ∑ k, n k) (hpos : ∀ k j, 0 < r k + η k j) (hτ : τ ∈ Ioo 0 1) :
    (clusteredFlatPDF τ r η : ℂ) =
      (∏ k, ∏ j : Fin (n k), ((r k + η k j : ℝ) : ℂ)) * Complex.I ^ (∑ k, n k) *
        ∫ q : ℝ, (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-Complex.I * (-Real.log τ) * (q + Complex.I)) *
          ∏ k, ∏ j : Fin (n k), (1 / ((q : ℂ) + Complex.I * (r k + η k j))) := by
  have hcard_sigma : Fintype.card (Σ k : κ, Fin (n k)) = ∑ k, n k := by simp [Fintype.card_sigma]
  have h2 : 2 ≤ Fintype.card (Σ k : κ, Fin (n k)) := by omega
  have hrpos : ∀ idx, 0 < clusteredFlatRates r η idx := fun idx ↦ hpos idx.1 idx.2
  rw [clusteredFlatPDF_def, Complex.ofReal_mul,
    ofReal_hypoexponentialPDFReal_eq_fourier_integral h2 hrpos (-Real.log τ), hcard_sigma]
  have hprod_r : (∏ idx : Σ k : κ, Fin (n k), (clusteredFlatRates r η idx : ℂ)) =
      ∏ k, ∏ j : Fin (n k), ((r k + η k j : ℝ) : ℂ) := by
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      simp [clusteredFlatRates_apply]
  have htau_exp : ((τ⁻¹ : ℝ) : ℂ) = Complex.exp ((-Real.log τ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hτ.1]
  rw [hprod_r, htau_exp, mul_left_comm (Complex.exp _), ← mul_assoc,
    mul_assoc ((∏ k, ∏ j : Fin (n k), ((r k + η k j : ℝ) : ℂ)) * Complex.I ^ (∑ k, n k)),
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  have hprod_q : (∏ idx : Σ k : κ, Fin (n k),
      (1 / ((q : ℂ) + Complex.I * (clusteredFlatRates r η idx : ℂ)))) =
      ∏ k, ∏ j : Fin (n k), (1 / ((q : ℂ) + Complex.I * (r k + η k j))) := by
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      simp [clusteredFlatRates_apply]
  have hexp_q : Complex.exp ((-Real.log τ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((-Real.log τ : ℝ) : ℂ) * (q : ℂ)) =
      Complex.exp (-Complex.I * -↑(Real.log τ) * ((q : ℂ) + Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hprod_q, ← hexp_q]; ring

/-- Normalized Fourier-integral representation of `clusteredTildePDF τ r η`. -/
theorem ofReal_clusteredTildePDF_eq_fourier_integral {κ : Type*} [Fintype κ] {n : κ → ℕ}
    {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hcard : 2 ≤ ∑ k, n k) (hpos : ∀ k j, 0 < r k + η k j) (hτ : τ ∈ Ioo 0 1) :
    (clusteredTildePDF τ r η : ℂ) =
      Complex.I ^ (∑ k, n k) *
        ∫ q : ℝ, (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-Complex.I * (-Real.log τ) * (q + Complex.I)) *
          ∏ k, ∏ j : Fin (n k), (1 / ((q : ℂ) + Complex.I * (r k + η k j))) := by
  have hprod_ne : (∏ k, ∏ j : Fin (n k), ((r k + η k j : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦
      Complex.ofReal_ne_zero.2 (hpos k j).ne'
  have hflat := ofReal_clusteredFlatPDF_eq_fourier_integral hcard hpos hτ
  rw [← prod_mul_clusteredTildePDF_eq τ fun k j ↦ (hpos k j).ne', Complex.ofReal_mul] at hflat
  have hcast : (((∏ k, ∏ j : Fin (n k), (r k + η k j) : ℝ) : ℂ)) =
      ∏ k, ∏ j : Fin (n k), ((r k + η k j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, mul_assoc] at hflat
  exact mul_left_cancel₀ hprod_ne hflat

private lemma norm_exp_fourier_factor {τ : ℝ} (hτ : τ ∈ Ioo 0 1) (q : ℝ) :
    ‖Complex.exp (-Complex.I * (-Real.log τ) * ((q : ℂ) + Complex.I))‖ = τ⁻¹ := by
  have hre : (-Complex.I * (-Real.log τ : ℂ) * ((q : ℂ) + Complex.I)).re = -Real.log τ := by
    simp [Complex.mul_re, Complex.add_re]
  rw [Complex.norm_exp, hre, Real.exp_neg, Real.exp_log hτ.1]

private lemma hasSum_clusteredTildePDF_groupedTildePDF_single {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Unique κ] {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : n default = 1) (hpos : 0 < r default + η default ⟨0, by omega⟩) (hτ : τ ∈ Ioo 0 1) :
    HasSum (fun d : κ → ℕ ↦
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildePDF τ r (fun k ↦ n k + d k))
      (clusteredTildePDF τ r η) := by
  let _ : Subsingleton (Fin (n default)) := by rw [hn]; infer_instance
  let _ : Unique (Σ k : κ, Fin (n k)) :=
    { default := ⟨default, ⟨0, by omega⟩⟩
      uniq := fun ⟨k, j⟩ ↦ by
        obtain rfl := Unique.eq_default k
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)) }
  have ht : 0 < -Real.log τ := neg_pos.2 (Real.log_neg hτ.1 hτ.2)
  have hflat : clusteredTildePDF τ r η =
      τ⁻¹ * Real.exp (-(r default * (-Real.log τ))) *
        Real.exp ((-η default ⟨0, by omega⟩) * (-Real.log τ)) := by
    have hconst : clusteredFlatRates r η = fun _ ↦ r default + η default ⟨0, by omega⟩ := by
      ext idx; rw [Unique.eq_default idx]; rfl
    have hhypo := TauCeti.Probability.hypoexponentialPDFReal_const
      (ι := Σ k : κ, Fin (n k)) hpos ht.ne'
    rw [Fintype.card_unique, TauCeti.Probability.gammaPDFReal_nat_eq le_rfl ht.le] at hhypo
    have hfin : (Finset.univ : Finset (Fin (n default))) = {⟨0, by omega⟩} := by
      ext j; simp [Subsingleton.elim j ⟨0, by omega⟩]
    have hprod_eq : (∏ k : κ, ∏ j : Fin (n k), (r k + η k j)) =
        r default + η default ⟨0, by omega⟩ := by
      rw [Fintype.prod_unique, hfin, Finset.prod_singleton]
    rw [clusteredTildePDF_def, clusteredFlatPDF_def, hconst, hhypo, hprod_eq]
    have hne : r default + η default ⟨0, by omega⟩ ≠ 0 := hpos.ne'
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_zero, pow_one, div_one,
      mul_one]
    have hexp : Real.exp (-((r default + η default ⟨0, by omega⟩) * (-Real.log τ))) =
        Real.exp (-(r default * (-Real.log τ))) *
          Real.exp ((-η default ⟨0, by omega⟩) * (-Real.log τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    field_simp [hne]
  have hexp_series : HasSum (fun m : ℕ ↦
      ((-η default ⟨0, by omega⟩) * (-Real.log τ)) ^ m / (m.factorial : ℝ))
      (Real.exp ((-η default ⟨0, by omega⟩) * (-Real.log τ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hmul := hexp_series.mul_left (τ⁻¹ * Real.exp (-(r default * (-Real.log τ))))
  rw [← hflat] at hmul
  let e : ℕ ≃ (κ → ℕ) :=
    { toFun := fun m _ ↦ m
      invFun := fun d ↦ d default
      left_inv := fun _ ↦ rfl
      right_inv := fun d ↦ funext fun k ↦ by rw [Unique.eq_default k] }
  refine (e.symm.hasSum_iff.2 hmul).congr_fun fun d ↦ ?_
  have hsym : clusterSymCoeff (η default) (d default) =
      (-η default ⟨0, by omega⟩) ^ (d default) := by
    rw [clusterSymCoeff_def]
    let g0 : Fin (n default) → ℕ := fun _ ↦ d default
    have hfin : (Finset.univ : Finset (Fin (n default))) = {⟨0, by omega⟩} := by
      ext j; simp [Subsingleton.elim j ⟨0, by omega⟩]
    have hmem : g0 ∈ (Finset.univ : Finset (Fin (n default))).piAntidiag (d default) := by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
      rw [hfin, Finset.sum_singleton]
    rw [Finset.sum_eq_single g0]
    · rw [hfin, Finset.prod_singleton]
    · intro g hg hne
      exfalso
      apply hne
      ext j
      have h1 := (Finset.mem_piAntidiag.1 hg).1
      rw [hfin, Finset.sum_singleton] at h1
      rw [Subsingleton.elim j ⟨0, by omega⟩, h1]
    · intro habs; exact absurd hmem habs
  have hpdf : groupedTildePDF τ r (fun k ↦ n k + d k) =
      τ⁻¹ * ((-Real.log τ) ^ (d default) / ((d default).factorial : ℝ) *
        Real.exp (-(r default * (-Real.log τ)))) := by
    rw [groupedTildePDF_def, Fintype.sum_unique]
    have herase : (Finset.univ : Finset κ).erase default = ∅ := by
      ext k; simp [Unique.eq_default k]
    have hexp_inv : Real.exp (-Real.log τ) = τ⁻¹ := by rw [Real.exp_neg, Real.exp_log hτ.1]
    have huniq_g : ((Finset.univ : Finset κ).piAntidiag (n default + d default - 1)) =
        {fun _ ↦ d default} := by
      ext g
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Fintype.sum_unique, hn, Finset.mem_singleton, Nat.add_sub_cancel_left]
      exact ⟨fun hg ↦ funext fun k ↦ by rw [Unique.eq_default k, hg], fun hg ↦ hg ▸ rfl⟩
    rw [huniq_g, Finset.sum_singleton, herase, Finset.prod_empty, mul_one, hexp_inv]
  rw [Fintype.prod_unique, hsym, hpdf]
  simp only [e, Function.comp_apply, Equiv.coe_fn_symm_mk]
  rw [mul_pow]
  ring

/-- **Convergent expansion of `clusteredTildePDF`**: for any nonempty cluster index type `κ` with
positive cluster sizes `n`, positive injective cluster centers `r`, within-cluster deviations
satisfying `|η k j| < r k`, and `τ ∈ (0, 1)`, the normalized density `clusteredTildePDF τ r η`
equals the unconditionally convergent multi-index series
`∑' d : κ → ℕ, (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildePDF τ r (fun k ↦ n k + d k)`. -/
theorem hasSum_clusteredTildePDF_groupedTildePDF {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {n : κ → ℕ} {r : κ → ℝ} {η : ∀ k, Fin (n k) → ℝ} {τ : ℝ}
    (hn : ∀ k, 0 < n k) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r)
    (hη : ∀ k j, |η k j| < r k) (hτ : τ ∈ Ioo 0 1) :
    HasSum (fun d : κ → ℕ ↦
        (∏ k, clusterSymCoeff (η k) (d k)) * groupedTildePDF τ r (fun k ↦ n k + d k))
      (clusteredTildePDF τ r η) := by
  by_cases hcard : 2 ≤ ∑ k, n k
  · have hpos : ∀ k j, 0 < r k + η k j := fun k j ↦ by
      linarith [neg_abs_le (η k j), hη k j]
    have hτ_pos : 0 < τ⁻¹ := inv_pos.2 hτ.1
    have hπ_pos : 0 < Real.pi := Real.pi_pos
    let B₀ : ℝ → ℝ := fun q ↦ ‖∏ k, (1 / ((q : ℂ) + Complex.I * r k)) ^ n k‖
    have hcard_sigma : 2 ≤ Fintype.card (Σ k : κ, Fin (n k)) := by
      simpa [Fintype.card_sigma] using hcard
    have hB₀_int : Integrable B₀ volume := by
      refine (integrable_prod_one_div_add_I_mul hcard_sigma
        (fun idx : Σ k : κ, Fin (n k) ↦ hr idx.1)).norm.congr (ae_of_all _ fun q ↦ ?_)
      simp only [B₀, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let M₀ : ℝ := ∫ q : ℝ, B₀ q
    have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ norm_nonneg _
    let F : (κ → ℕ) → ℝ → ℂ := fun d q ↦
      Complex.I ^ (∑ k, (n k + d k)) * (1 / (2 * Real.pi : ℂ)) *
        Complex.exp (-Complex.I * (-Real.log τ) * ((q : ℂ) + Complex.I)) *
        ∏ k, ((clusterSymCoeff (η k) (d k) : ℂ) *
          (1 / ((q : ℂ) + Complex.I * r k)) ^ (n k + d k))
    have hF_bound_pt : ∀ (d : κ → ℕ) (q : ℝ),
        ‖F d q‖ ≤ (τ⁻¹ / (2 * Real.pi)) *
          (∏ k, |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) * B₀ q := by
      intro d q
      have hnorm_prod : ‖∏ k, ((clusterSymCoeff (η k) (d k) : ℂ) *
            (1 / ((q : ℂ) + Complex.I * r k)) ^ (n k + d k))‖ ≤
          (∏ k, |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) * B₀ q := by
        rw [norm_prod]
        dsimp only [B₀]
        rw [norm_prod]
        have hterm : ∀ k : κ,
            ‖(clusterSymCoeff (η k) (d k) : ℂ) *
              (1 / ((q : ℂ) + Complex.I * r k)) ^ (n k + d k)‖ ≤
            (|clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) *
              ‖(1 / ((q : ℂ) + Complex.I * r k)) ^ n k‖ := by
          intro k
          have him : ((q : ℂ) + Complex.I * r k).im = r k := by simp
          have hr_le : r k ≤ ‖(q : ℂ) + Complex.I * r k‖ := by
            simpa [him, abs_of_pos (hr k)] using
              Complex.abs_im_le_norm ((q : ℂ) + Complex.I * r k)
          have hinv_le : ‖1 / ((q : ℂ) + Complex.I * r k)‖ ≤ (r k)⁻¹ := by
            rw [norm_div, norm_one, one_div]
            exact inv_anti₀ (hr k) hr_le
          have hpow_le : ‖1 / ((q : ℂ) + Complex.I * r k)‖ ^ d k ≤ (r k)⁻¹ ^ d k :=
            pow_le_pow_left₀ (norm_nonneg _) hinv_le (d k)
          conv_lhs =>
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_add, norm_mul, norm_pow,
              norm_pow]
          calc
            |clusterSymCoeff (η k) (d k)| *
                (‖1 / ((q : ℂ) + Complex.I * r k)‖ ^ n k *
                  ‖1 / ((q : ℂ) + Complex.I * r k)‖ ^ d k)
              ≤ |clusterSymCoeff (η k) (d k)| *
                  (‖1 / ((q : ℂ) + Complex.I * r k)‖ ^ n k * (r k)⁻¹ ^ d k) := by gcongr
            _ = (|clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) *
                  ‖(1 / ((q : ℂ) + Complex.I * r k)) ^ n k‖ := by
                rw [norm_pow]; ring
        calc
          ∏ k : κ, ‖(clusterSymCoeff (η k) (d k) : ℂ) *
              (1 / ((q : ℂ) + Complex.I * r k)) ^ (n k + d k)‖
            ≤ ∏ k : κ, (|clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) *
                ‖(1 / ((q : ℂ) + Complex.I * r k)) ^ n k‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hterm k
          _ = (∏ k, |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) *
                ∏ k, ‖(1 / ((q : ℂ) + Complex.I * r k)) ^ n k‖ := Finset.prod_mul_distrib
      have hπ_norm : ‖(1 / (2 * Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_div, norm_one, one_div,
          show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpre_nn : 0 ≤ τ⁻¹ / (2 * Real.pi) :=
        div_nonneg hτ_pos.le (mul_pos zero_lt_two hπ_pos).le
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hπ_norm,
        norm_exp_fourier_factor hτ q, mul_comm (2 * Real.pi)⁻¹ τ⁻¹, ← div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm_prod hpre_nn
    have hF_int : ∀ d : κ → ℕ, Integrable (F d) volume := by
      intro d
      have hcont : Continuous (F d) := by
        refine Continuous.mul ?_ (continuous_finsetProd _ fun k _ ↦ Continuous.mul continuous_const
          (Continuous.pow (Continuous.div continuous_const (by fun_prop)
            fun q ↦ add_I_mul_ofReal_ne_zero (hr k)) _))
        exact Continuous.mul continuous_const (Complex.continuous_exp.comp (by fun_prop))
      exact (hB₀_int.const_mul _).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun q ↦ hF_bound_pt d q)
    let δ : κ → ℝ := fun k ↦
      Finset.univ.sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ fun j ↦ |η k j|
    have hδ_lt : ∀ k, δ k < r k := fun k ↦ by
      obtain ⟨j₀, -, hj₀⟩ :=
        Finset.exists_mem_eq_sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ fun j ↦ |η k j|
      rw [show δ k = |η k j₀| from hj₀]; exact hη k j₀
    have hη_le : ∀ k j, |η k j| ≤ δ k := fun k j ↦
      Finset.le_sup' (fun j ↦ |η k j|) (Finset.mem_univ j)
    have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ (abs_nonneg _).trans (hη_le k ⟨0, hn k⟩)
    have hsum_maj : Summable fun d : κ → ℕ ↦
        ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k := by
      have hprod := hasSum_fintype_prod_of_summable_norm
        (a := fun k m ↦ (Nat.choose (n k - 1 + m) m : ℝ) * (δ k / r k) ^ m)
        (s := fun k ↦ (1 - δ k / r k)⁻¹ ^ n k)
        (fun k ↦ hasSum_choose_mul_pow_of_lt_one (hn k) (by
          rw [abs_of_nonneg (div_nonneg (hδ_nn k) (hr k).le)]
          exact (div_lt_one (hr k)).2 (hδ_lt k)))
        (fun k ↦ by
          refine ((hasSum_choose_mul_pow_of_lt_one (hn k) (by
            rw [abs_of_nonneg (div_nonneg (hδ_nn k) (hr k).le)]
            exact (div_lt_one (hr k)).2 (hδ_lt k))).summable).congr fun m ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (div_nonneg (hδ_nn k) (hr k).le) m))])
      exact hprod.1.summable
    have hF_sum_norm : Summable fun d : κ → ℕ ↦ ∫ q : ℝ, ‖F d q‖ := by
      refine (hsum_maj.mul_left ((τ⁻¹ / (2 * Real.pi)) * M₀)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun d ↦ ?_
      have hle1 : (∫ q : ℝ, ‖F d q‖) ≤
          ((τ⁻¹ / (2 * Real.pi)) *
            (∏ k, |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k)) * M₀ := by
        simpa [M₀, integral_const_mul] using integral_mono (hF_int d).norm
          (hB₀_int.const_mul _) (hF_bound_pt d)
      have hcoeff_le : (∏ k, |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k) ≤
          ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k := by
        refine Finset.prod_le_prod₀
          (fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.2 (hr k).le) _))
          fun k _ ↦ ?_
        calc
          |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k
              ≤ ((Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k) ^ d k) * (r k)⁻¹ ^ d k :=
                mul_le_mul_of_nonneg_right (abs_clusterSymCoeff_le (hn k) (hη_le k))
                  (pow_nonneg (inv_nonneg.2 (hr k).le) _)
          _ = (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k := by
                rw [div_pow]; ring
      have hpre_nn : 0 ≤ τ⁻¹ / (2 * Real.pi) :=
        div_nonneg hτ_pos.le (mul_pos zero_lt_two hπ_pos).le
      calc
        (∫ q : ℝ, ‖F d q‖)
            ≤ ((τ⁻¹ / (2 * Real.pi)) *
                (∏ k, |clusterSymCoeff (η k) (d k)| * (r k)⁻¹ ^ d k)) * M₀ := hle1
        _ ≤ ((τ⁻¹ / (2 * Real.pi)) *
                (∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k)) * M₀ := by
              gcongr
        _ = (τ⁻¹ / (2 * Real.pi)) * M₀ *
              ∏ k, (Nat.choose (n k - 1 + d k) (d k) : ℝ) * (δ k / r k) ^ d k := by ring
    have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
    have hRHS_eq : (∫ q : ℝ, ∑' d : κ → ℕ, F d q) = (clusteredTildePDF τ r η : ℂ) := by
      have hpt : ∀ q : ℝ,
          (∑' d : κ → ℕ, F d q) =
            Complex.I ^ (∑ k, n k) * ((1 / (2 * Real.pi : ℂ)) *
              Complex.exp (-Complex.I * (-Real.log τ) * ((q : ℂ) + Complex.I)) *
              ∏ k, ∏ j : Fin (n k), (1 / ((q : ℂ) + Complex.I * (r k + η k j)))) := by
        intro q
        have hbase := (hasSum_multi_cluster_prod_inv_add_I_mul q hr hη).mul_left
          (Complex.I ^ (∑ k, n k) * (1 / (2 * Real.pi : ℂ)) *
            Complex.exp (-Complex.I * (-Real.log τ) * ((q : ℂ) + Complex.I)))
        have hcongr : (fun d : κ → ℕ ↦
            Complex.I ^ (∑ k, n k) * (1 / (2 * Real.pi : ℂ)) *
              Complex.exp (-Complex.I * (-Real.log τ) * ((q : ℂ) + Complex.I)) *
              ∏ k, (clusterSymCoeff (η k) (d k) : ℂ) * Complex.I ^ d k /
                ((q : ℂ) + Complex.I * r k) ^ (n k + d k)) = fun d ↦ F d q := by
          ext d
          dsimp only [F]
          have hprod_eq :
              (∏ k, (clusterSymCoeff (η k) (d k) : ℂ) * Complex.I ^ d k /
                ((q : ℂ) + Complex.I * r k) ^ (n k + d k)) =
              Complex.I ^ (∑ k, d k) *
                ∏ k, (clusterSymCoeff (η k) (d k) : ℂ) *
                  (1 / ((q : ℂ) + Complex.I * r k)) ^ (n k + d k) := by
            rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [one_div_pow, div_eq_mul_inv]
            ring
          rw [hprod_eq, Finset.sum_add_distrib, pow_add]
          ring
        rw [← hcongr, hbase.tsum_eq]
        ring
      simp_rw [hpt]
      rw [integral_const_mul, ← ofReal_clusteredTildePDF_eq_fourier_integral hcard hpos hτ]
    have hLHS_eq : ∀ d : κ → ℕ,
        (((∏ k, clusterSymCoeff (η k) (d k)) *
          groupedTildePDF τ r (fun k ↦ n k + d k) : ℝ) : ℂ) = ∫ q : ℝ, F d q := by
      intro d
      have hcard_d : 2 ≤ ∑ k, (n k + d k) := hcard.trans (Finset.sum_le_sum fun k _ ↦ by omega)
      have hn_d : ∀ k, 0 < n k + d k := fun k ↦ Nat.add_pos_left (hn k) (d k)
      have hfour := ofReal_groupedTildePDF_eq_fourier_integral hcard_d hn_d hr hinj hτ
      have hF_rew : (fun q : ℝ ↦ F d q) = fun q : ℝ ↦
          ((∏ k, (clusterSymCoeff (η k) (d k) : ℂ)) * Complex.I ^ (∑ k, (n k + d k))) *
            ((1 / (2 * Real.pi : ℂ)) *
              Complex.exp (-Complex.I * (-Real.log τ) * ((q : ℂ) + Complex.I)) *
              ∏ k, (1 / ((q : ℂ) + Complex.I * r k)) ^ (n k + d k)) := by
        ext q
        dsimp only [F]
        rw [Finset.prod_mul_distrib]
        ring
      rw [hF_rew, integral_const_mul, mul_assoc, ← hfour]
      push_cast; rfl
    rw [hRHS_eq] at hswap
    exact Complex.hasSum_ofReal.1 (hswap.congr_fun hLHS_eq)
  · have hsum_le : ∑ k, n k ≤ 1 := by omega
    have hsum_pos : 1 ≤ ∑ k, n k := by
      let k₀ : κ := Classical.arbitrary κ
      exact (hn k₀).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
    have hsum_eq : ∑ k, n k = 1 := le_antisymm hsum_le hsum_pos
    have hcard_le : Fintype.card κ ≤ 1 := by
      calc
        Fintype.card κ = ∑ _k : κ, 1 := by simp
        _ ≤ ∑ k, n k := Finset.sum_le_sum fun k _ ↦ hn k
        _ = 1 := hsum_eq
    have _ : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 hcard_le
    let _ : Unique κ := uniqueOfSubsingleton (Classical.arbitrary κ)
    have hn_def : n default = 1 := by simpa [Fintype.sum_unique] using hsum_eq
    have hpos_def : 0 < r default + η default ⟨0, by omega⟩ := by
      linarith [neg_abs_le (η default ⟨0, by omega⟩), hη default ⟨0, by omega⟩]
    exact hasSum_clusteredTildePDF_groupedTildePDF_single hn_def hpos_def hτ

end ConvergentDensitySeries

end Papers.arxiv_1011_6627

end
