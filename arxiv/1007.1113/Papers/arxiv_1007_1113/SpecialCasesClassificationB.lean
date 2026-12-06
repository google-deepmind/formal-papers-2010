module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Saeed Dodangeh, "Group
   analysis for generalized reaction-diffusion convection equation", arXiv:1007.1113v1,
   https://arxiv.org/abs/1007.1113v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_1113.SpecialCases
import Papers.arxiv_1007_1113.SpecialCasesHelpers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Necessity, Exhaustiveness, and Uniqueness for Case B (Section 3)

Full bidirectional (`↔`) characterizations and coefficient-uniqueness theorems for Case B
(`f(x, u) = a x⁴ u`, `h(x, u) = b x / u`, `k(x, u) = x u` on `domainB = {u ≠ 0}`, `a ≠ 0`):

* Componentwise classifications on `domainBPos` (`0 < u`) and `domainBNeg` (`u < 0`).
* Global `C²` classification `isSymmetry_caseB_iff`: every `C²` vector field `X` on `ℝ × ℝ × ℝ`
  is a symmetry of Case B on `domainB` if and only if `X = c₁ • caseBX1 + c₂ • caseBX2`.
* Coefficient uniqueness `caseB_comb_unique`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

/-- Upper-`u` connected component `{(x, t, u) | 0 < u}` of `domainB`. -/
def domainBPos : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.2}

/-- Lower-`u` connected component `{(x, t, u) | u < 0}` of `domainB`. -/
def domainBNeg : Set (ℝ × ℝ × ℝ) := {p | p.2.2 < 0}

lemma domainBPos_def : domainBPos = {p : ℝ × ℝ × ℝ | 0 < p.2.2} := by rfl
lemma domainBNeg_def : domainBNeg = {p : ℝ × ℝ × ℝ | p.2.2 < 0} := by rfl
lemma mem_domainBPos_iff (p : ℝ × ℝ × ℝ) : p ∈ domainBPos ↔ 0 < p.2.2 := by rfl
lemma mem_domainBNeg_iff (p : ℝ × ℝ × ℝ) : p ∈ domainBNeg ↔ p.2.2 < 0 := by rfl

theorem isOpen_domainBPos : IsOpen domainBPos :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

theorem isOpen_domainBNeg : IsOpen domainBNeg :=
  isOpen_lt (continuous_snd.comp continuous_snd) continuous_const

lemma domainBPos_subset_domainB : domainBPos ⊆ domainB := fun p hp ↦
  (mem_domainB_iff p).mpr ((mem_domainBPos_iff p).mp hp).ne'
lemma domainBNeg_subset_domainB : domainBNeg ⊆ domainB := fun p hp ↦
  (mem_domainB_iff p).mpr ((mem_domainBNeg_iff p).mp hp).ne

section CaseBPrivateHelpers

private lemma contDiffAt_caseBF_h (a : ℝ) (q : ℝ × ℝ) : ContDiffAt ℝ 2 (caseBF a) q := by
  rw [show caseBF a = fun z : ℝ × ℝ ↦ a * z.1 ^ 4 * z.2 from funext (caseBF_def a)]
  exact (contDiffAt_const.mul (contDiffAt_fst.pow 4)).mul contDiffAt_snd
private lemma differentiableAt_caseBH_h (b : ℝ) {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    DifferentiableAt ℝ (caseBH b) q := by
  rw [show caseBH b = fun z : ℝ × ℝ ↦ (b * z.1) * z.2⁻¹ from
    funext fun z ↦ by rw [caseBH_def, div_eq_mul_inv]]
  exact ((differentiableAt_const b).mul differentiableAt_fst).mul (differentiableAt_snd.inv hu)
private lemma differentiableAt_caseBK_h (q : ℝ × ℝ) : DifferentiableAt ℝ caseBK q := by
  rw [show caseBK = fun z : ℝ × ℝ ↦ z.1 * z.2 from funext caseBK_def]
  exact differentiableAt_fst.fun_mul differentiableAt_snd
private lemma partial1_caseBF_h (a : ℝ) (q : ℝ × ℝ) :
    partial1 (caseBF a) q = 4 * a * q.1 ^ 3 * q.2 := by
  rw [partial1_def]; simp only [caseBF_def]
  rw [(((hasDerivAt_pow 4 q.1).const_mul a).mul_const q.2).deriv]; ring
private lemma partial2_caseBF_h (a : ℝ) (q : ℝ × ℝ) :
    partial2 (caseBF a) q = a * q.1 ^ 4 := by
  rw [partial2_def]; simp only [caseBF_def]
  rw [((hasDerivAt_id' q.2).const_mul (a * q.1 ^ 4)).deriv]; ring
private lemma partial1_partial2_caseBF_h (a : ℝ) (q : ℝ × ℝ) :
    partial1 (partial2 (caseBF a)) q = 4 * a * q.1 ^ 3 := by
  have hev : partial2 (caseBF a) = fun z : ℝ × ℝ ↦ a * z.1 ^ 4 := funext (partial2_caseBF_h a)
  rw [hev, partial1_def]; dsimp only
  rw [((hasDerivAt_pow 4 q.1).const_mul a).deriv]; ring
private lemma partial2_partial2_caseBF_h (a : ℝ) (q : ℝ × ℝ) :
    partial2 (partial2 (caseBF a)) q = 0 := by
  have hev : partial2 (caseBF a) = fun z : ℝ × ℝ ↦ a * z.1 ^ 4 := funext (partial2_caseBF_h a)
  rw [hev, partial2_def]; simp
private lemma partial1_caseBK_h (q : ℝ × ℝ) : partial1 caseBK q = q.2 := by
  rw [partial1_def]; simp only [caseBK_def]; simp [((hasDerivAt_id' q.1).mul_const q.2).deriv]
private lemma partial2_caseBK_h (q : ℝ × ℝ) : partial2 caseBK q = q.1 := by
  rw [partial2_def]; simp only [caseBK_def]; simp [((hasDerivAt_id' q.2).const_mul q.1).deriv]

private lemma caseB_solve_on_half {U : Set (ℝ × ℝ × ℝ)} {a b u0 : ℝ} {X : PointVectorField2D}
    (ha : a ≠ 0) (hu0 : u0 ≠ 0) (hU : IsOpen U) (hsub : U ⊆ domainB)
    (hU_x : ∀ {q : ℝ × ℝ × ℝ} (x : ℝ), q ∈ U → (x, q.2.1, q.2.2) ∈ U)
    (h1_in : ∀ x t : ℝ, (x, t, u0) ∈ U)
    (h2_in : ∀ x t : ℝ, (x, t, 2 * u0) ∈ U)
    (h3_in : ∀ x t : ℝ, (x, t, 3 * u0) ∈ U)
    (hu_eq : ∀ {G : ℝ × ℝ × ℝ → ℝ}, (∀ q ∈ U, DifferentiableAt ℝ G q) →
      (∀ q ∈ U, partialU G q = 0) → ∀ p ∈ U, G p = G (p.1, p.2.1, u0))
    (hsym : IsSecondOrderPdeSymmetryOn U X (grdcDelta (caseBF a) (caseBH b) caseBK))
    (hxi : ∀ q ∈ U, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ U, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ U, ContDiffAt ℝ 2 X.phi q) :
    ∃ c₁ c₂ : ℝ, ∀ p ∈ U,
      X.xi p = c₁ * p.1 ∧ X.eta p = -c₁ * p.2.1 + c₂ ∧ X.phi p = -c₁ * p.2.2 := by
  have hsub' : ∀ {q}, q ∈ U → q.2.2 ≠ 0 := fun hq ↦ (mem_domainB_iff _).mp (hsub hq)
  let U0 : Set (ℝ × ℝ × ℝ) := {q ∈ U | q.1 ≠ 0}
  have hU0 : IsOpen U0 := hU.inter (isOpen_ne.preimage continuous_fst)
  have hdet0 := (isSecondOrderPdeSymmetryOn_grdcDelta_iff hU0
    (fun q hq ↦ by
      rw [caseBF_def]
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 4 hq.2)) (hsub' hq.1))
    (fun q _ ↦ contDiffAt_caseBF_h a (q.1, q.2.2))
    (fun q hq ↦ differentiableAt_caseBH_h b (hsub' hq.1))
    (fun q _ ↦ differentiableAt_caseBK_h (q.1, q.2.2))
    (fun q hq ↦ hxi q hq.1) (fun q hq ↦ heta q hq.1) (fun q hq ↦ hphi q hq.1)).mp
    (isSymmetry_mono (fun _ hq ↦ hq.1) hsym)
  have hdet : ∀ q ∈ U0, _ := fun q hq ↦
    (isGrdcDeterminingAt_iff (caseBF a) (caseBH b) caseBK X q).mp (hdet0 q hq)
  have dense_x : ∀ {F : ℝ × ℝ × ℝ → ℝ},
      (∀ q ∈ U, ContinuousAt F q) → (∀ q ∈ U0, F q = 0) → ∀ q ∈ U, F q = 0 := by
    intro F hFc hF0 q hq
    by_cases hqx : q.1 = 0
    · have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, q.2.1, q.2.2)) atTop (𝓝 q) := by
        have hq' : ((0 : ℝ), q.2.1, q.2.2) = q := by rw [← hqx]
        rw [← hq']
        exact tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
      have hlim := (hFc q hq).tendsto.comp ht
      have hconst : (fun n : ℕ ↦ F (((n : ℝ) + 1)⁻¹, q.2.1, q.2.2)) = fun _ ↦ 0 := by
        ext n
        exact hF0 _ ⟨hU_x _ hq, by positivity⟩
      change Tendsto (fun n : ℕ ↦ F (((n : ℝ) + 1)⁻¹, q.2.1, q.2.2)) atTop _ at hlim
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hF0 q ⟨hq, hqx⟩
  have hηx : ∀ q ∈ U, partialX X.eta q = 0 :=
    dense_x (fun q hq ↦ (contDiffAt_partialX (n := 1) (heta q hq)).continuousAt)
      fun q hq ↦ (hdet q hq).1
  have hηu : ∀ q ∈ U, partialU X.eta q = 0 :=
    dense_x (fun q hq ↦ (contDiffAt_partialU (n := 1) (heta q hq)).continuousAt)
      fun q hq ↦ (hdet q hq).2.1
  have hξu : ∀ q ∈ U, partialU X.xi q = 0 :=
    dense_x (fun q hq ↦ (contDiffAt_partialU (n := 1) (hxi q hq)).continuousAt)
      fun q hq ↦ (hdet q hq).2.2.1
  have hφuu : ∀ q ∈ U, partialU (partialU X.phi) q = 0 :=
    dense_x (fun q hq ↦ (contDiffAt_partialU (n := 0) (contDiffAt_partialU (n := 1)
      (hphi q hq))).continuousAt) fun q hq ↦ (hdet q hq).2.2.2.1
  have hη_at_0 : ∀ p ∈ U, X.eta p = X.eta (0, p.2.1, u0) := fun p hp ↦ by
    have h1 := hu_eq (fun q hq ↦ (heta q hq).differentiableAt (by norm_num)) hηu p hp
    have h2 : X.eta (p.1, p.2.1, u0) = X.eta (0, p.2.1, u0) := by
      refine eq_of_deriv_eq_zero_uIcc_h (g := fun τ ↦ X.eta (τ, p.2.1, u0))
        (fun τ _ ↦ ((heta _ (h1_in τ p.2.1)).differentiableAt (by norm_num)).comp τ
          (differentiableAt_id.prodMk (differentiableAt_const _)))
        (fun τ _ ↦ by
          change deriv (fun s ↦ X.eta (s, p.2.1, u0)) τ = 0
          simpa [partialX_def] using hηx _ (h1_in τ p.2.1))
    exact h1.trans h2
  let g : ℝ → ℝ := fun τ ↦ X.eta (0, τ, u0)
  have hg_c2 : ContDiff ℝ 2 g :=
    contDiff_iff_contDiffAt.mpr fun τ ↦ contDiffAt_sliceT (heta _ (h1_in 0 τ))
  have hη_t_eq : ∀ p ∈ U, partialT X.eta p = deriv g p.2.1 := fun p hp ↦ by
    have hev : X.eta =ᶠ[𝓝 p] fun q ↦ g q.2.1 :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hη_at_0
    rw [partialT_congr_nhds hev, partialT_def]
  have hξ_at_u0 : ∀ p ∈ U, X.xi p = X.xi (p.1, p.2.1, u0) :=
    hu_eq (fun q hq ↦ (hxi q hq).differentiableAt (by norm_num)) hξu
  have hφ_eq_uφu : ∀ q ∈ U, X.phi q = q.2.2 * partialU X.phi q := by
    refine fun q hq ↦ ?_
    have hsub0 : ∀ r ∈ U0, X.phi r - r.2.2 * partialU X.phi r = 0 := fun r hr ↦ by
      have h5 := (hdet r hr).2.2.2.2.1
      have h6 := (hdet r hr).2.2.2.2.2.1
      rw [partial1_caseBF_h, partial2_caseBF_h, caseBF_def] at h5
      rw [partial1_partial2_caseBF_h, partial2_partial2_caseBF_h, partial2_caseBF_h] at h6
      have hax : a * r.1 ^ 3 ≠ 0 := mul_ne_zero ha (pow_ne_zero 3 hr.2)
      have h5' : 4 * r.2.2 * X.xi r + r.1 * X.phi r +
          r.1 * r.2.2 * (partialT X.eta r - 2 * partialX X.xi r) = 0 := by
        have hlin : (a * r.1 ^ 3) * (4 * r.2.2 * X.xi r + r.1 * X.phi r +
            r.1 * r.2.2 * (partialT X.eta r - 2 * partialX X.xi r)) = 0 := by
          linear_combination h5
        exact (mul_eq_zero.mp hlin).resolve_left hax
      have h6' : 4 * X.xi r + r.1 * (partialU X.phi r + partialT X.eta r -
          2 * partialX X.xi r) = 0 := by
        have hlin : (a * r.1 ^ 3) * (4 * X.xi r + r.1 * (partialU X.phi r +
            partialT X.eta r - 2 * partialX X.xi r)) = 0 := by
          linear_combination h6
        exact (mul_eq_zero.mp hlin).resolve_left hax
      have hprod : r.1 * (X.phi r - r.2.2 * partialU X.phi r) = 0 := by
        linear_combination h5' - r.2.2 * h6'
      exact (mul_eq_zero.mp hprod).resolve_left hr.2
    have hcont : ∀ r ∈ U, ContinuousAt (fun s ↦ X.phi s - s.2.2 * partialU X.phi s) r :=
      fun r hr ↦ (hphi r hr).continuousAt.sub
        (continuousAt_snd.snd.mul (contDiffAt_partialU (n := 1) (hphi r hr)).continuousAt)
    exact sub_eq_zero.mp (dense_x hcont hsub0 q hq)
  have hφu_at_u0 : ∀ p ∈ U, partialU X.phi p = partialU X.phi (p.1, p.2.1, u0) :=
    hu_eq (fun q hq ↦ differentiableAt_partialU (hphi q hq)) hφuu
  let α : ℝ × ℝ → ℝ := fun z ↦ X.phi (z.1, z.2, u0) / u0
  have hα_c2 : ContDiff ℝ 2 α := contDiff_iff_contDiffAt.mpr fun z ↦
    ((hphi (z.1, z.2, u0) (h1_in z.1 z.2)).comp z
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).div_const u0
  have hφu_eq_α : ∀ p ∈ U, partialU X.phi p = α (p.1, p.2.1) := fun p hp ↦ by
    have h1 := hφu_at_u0 p hp
    have h2 := hφ_eq_uφu (p.1, p.2.1, u0) (h1_in p.1 p.2.1)
    dsimp only at h2
    rw [h1]; dsimp only [α]; field_simp [hu0]; linarith
  have hφ_eq_α : ∀ p ∈ U, X.phi p = p.2.2 * α (p.1, p.2.1) := fun p hp ↦ by
    rw [hφ_eq_uφu p hp, hφu_eq_α p hp]
  have hφx_eq : ∀ p ∈ U, partialX X.phi p = p.2.2 * partial1 α (p.1, p.2.1) := fun p hp ↦ by
    have hev : X.phi =ᶠ[𝓝 p] fun q ↦ q.2.2 * α (q.1, q.2.1) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hφ_eq_α
    rw [partialX_congr_nhds hev, partialX_def]; dsimp only
    have hda : DifferentiableAt ℝ (fun τ : ℝ ↦ α (τ, p.2.1)) p.1 :=
      ((hα_c2.contDiffAt).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by norm_num)
    simp [partial1_def, (hda.hasDerivAt.const_mul p.2.2).deriv]
  have hφxx_eq : ∀ p ∈ U,
      partialX (partialX X.phi) p = p.2.2 * partial1 (partial1 α) (p.1, p.2.1) := fun p hp ↦ by
    have hev : partialX X.phi =ᶠ[𝓝 p] fun q ↦ q.2.2 * partial1 α (q.1, q.2.1) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hφx_eq
    rw [partialX_congr_nhds hev, partialX_def]; dsimp only
    have hd1 : DifferentiableAt ℝ (partial1 α) (p.1, p.2.1) :=
      (contDiffAt_partial1 (hα_c2.contDiffAt)).differentiableAt one_ne_zero
    have hda : DifferentiableAt ℝ (fun τ : ℝ ↦ partial1 α (τ, p.2.1)) p.1 :=
      hd1.comp p.1
        ((hasDerivAt_id' p.1).differentiableAt.prodMk (differentiableAt_const p.2.1))
    rw [partial1_def, (hda.hasDerivAt.const_mul p.2.2).deriv]
  have hφt_eq : ∀ p ∈ U, partialT X.phi p = p.2.2 * partial2 α (p.1, p.2.1) := fun p hp ↦ by
    have hev : X.phi =ᶠ[𝓝 p] fun q ↦ q.2.2 * α (q.1, q.2.1) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hφ_eq_α
    rw [partialT_congr_nhds hev, partialT_def]; dsimp only
    have hda : DifferentiableAt ℝ (fun τ : ℝ ↦ α (p.1, τ)) p.2.1 :=
      (hα_c2.differentiable (by norm_num) (p.1, p.2.1)).comp p.2.1
        ((differentiableAt_const p.1).prodMk (hasDerivAt_id' p.2.1).differentiableAt)
    simp [partial2_def, (hda.hasDerivAt.const_mul p.2.2).deriv]
  have hEq8_split : ∀ {x t : ℝ}, x ≠ 0 →
      (a * x ^ 4 * partial1 (partial1 α) (x, t) + 4 * a * x ^ 3 * partial1 α (x, t) = 0) ∧
      (partial2 α (x, t) - X.xi (x, t, u0) - x * deriv g t = 0) := by
    intro x t hx
    have h_eval : ∀ k : ℝ, k ≠ 0 → (x, t, k * u0) ∈ U0 →
        (-a * x ^ 4 * partial1 (partial1 α) (x, t) - 4 * a * x ^ 3 * partial1 α (x, t)) *
          (k * u0) ^ 2 +
        (partial2 α (x, t) - X.xi (x, t, u0) - x * deriv g t) * (k * u0) -
        b * x * partial1 α (x, t) = 0 := fun k hk0 hk ↦ by
      have h8 := (hdet _ hk).2.2.2.2.2.2.2
      rw [partial1_caseBF_h, caseBH_def, caseBF_def, partial1_caseBK_h, partial2_caseBK_h,
        caseBK_def, hφ_eq_α _ hk.1, hφu_eq_α _ hk.1, hφx_eq _ hk.1, hφxx_eq _ hk.1,
        hφt_eq _ hk.1, hη_t_eq _ hk.1, hξ_at_u0 _ hk.1] at h8
      dsimp only at h8
      field_simp [hk0, hu0] at h8 ⊢; linarith
    have e1 := h_eval 1 one_ne_zero ⟨by simpa using h1_in x t, hx⟩
    have e2 := h_eval 2 two_ne_zero ⟨h2_in x t, hx⟩
    have e3 := h_eval 3 (by norm_num) ⟨h3_in x t, hx⟩
    have hC2_mul : (-a * x ^ 4 * partial1 (partial1 α) (x, t) -
        4 * a * x ^ 3 * partial1 α (x, t)) * (2 * u0 ^ 2) = 0 := by
      linear_combination e3 - 2 * e2 + e1
    have hC2 : -a * x ^ 4 * partial1 (partial1 α) (x, t) -
        4 * a * x ^ 3 * partial1 α (x, t) = 0 :=
      (mul_eq_zero.mp hC2_mul).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0))
    rw [hC2, zero_mul, zero_add] at e1 e2
    have hC1_mul : (partial2 α (x, t) - X.xi (x, t, u0) - x * deriv g t) * u0 = 0 := by
      linear_combination e2 - e1
    have hC1 : partial2 α (x, t) - X.xi (x, t, u0) - x * deriv g t = 0 :=
      (mul_eq_zero.mp hC1_mul).resolve_right hu0
    exact ⟨by linarith, hC1⟩
  have hα_x0 : ∀ x t : ℝ, partial1 α (x, t) = 0 := by
    intro x t
    let ψ : ℝ → ℝ := fun τ ↦ α (τ, t)
    have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.mpr fun τ ↦
      hα_c2.contDiffAt.comp τ (contDiffAt_id.prodMk contDiffAt_const)
    have hψ_ode : ∀ τ : ℝ, τ ≠ 0 → deriv (fun s ↦ s ^ 4 * deriv ψ s) τ = 0 := fun τ hτ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * τ ^ 3) τ := by
        simpa using hasDerivAt_pow 4 τ
      have hd2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) τ) τ :=
        (hψ_c2.fderiv_right (m := 1) (by norm_num) |> fun h ↦ by
          have : deriv ψ = fun y ↦ fderiv ℝ ψ y 1 := by ext y; rfl
          rw [this]
          exact ((h.clm_apply contDiff_const).differentiable one_ne_zero τ).hasDerivAt)
      have heq := (hd1.mul hd2).deriv
      change deriv (fun s : ℝ ↦ s ^ 4 * deriv ψ s) τ =
        4 * τ ^ 3 * deriv ψ τ + τ ^ 4 * deriv (deriv ψ) τ at heq
      have h8 := (hEq8_split (x := τ) (t := t) hτ).1
      have h1 : partial1 α (τ, t) = deriv ψ τ := by rw [partial1_def]
      have h2 : partial1 (partial1 α) (τ, t) = deriv (deriv ψ) τ := by
        have hev : (fun s ↦ partial1 α (s, t)) = deriv ψ := funext fun s ↦ by rw [partial1_def]
        rw [partial1_def, hev]
      rw [h1, h2] at h8
      have hdiv : a * (τ ^ 4 * deriv (deriv ψ) τ + 4 * τ ^ 3 * deriv ψ τ) = 0 := by
        linear_combination h8
      have hsum := (mul_eq_zero.mp hdiv).resolve_left ha
      linarith
    have hc_pos : ∀ τ : ℝ, 0 < τ → τ ^ 4 * deriv ψ τ = deriv ψ 1 := fun τ hτ ↦ by
      simpa using eq_const_of_deriv_eq_zero_Ioi
        (fun s hs ↦ (hasDerivAt_pow 4 s).differentiableAt.mul
          ((hψ_c2.fderiv_right (m := 1) (by norm_num) |> fun h ↦ by
            have : deriv ψ = fun y ↦ fderiv ℝ ψ y 1 := by ext y; rfl
            rw [this]
            exact (h.clm_apply contDiff_const).differentiable one_ne_zero s)))
        (fun s hs ↦ hψ_ode s hs.ne') hτ
    have hdψ_cont : Continuous (deriv ψ) := by
      have : deriv ψ = fun y ↦ fderiv ℝ ψ y 1 := by ext y; rfl
      rw [this]
      exact ((hψ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hdψ1 : deriv ψ 1 = 0 := by
      have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 4 * deriv ψ (((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (0 ^ 4 * deriv ψ 0)) :=
        (tendsto_inv_nat_add_one_pos.pow 4).mul (hdψ_cont.continuousAt.tendsto.comp
          tendsto_inv_nat_add_one_pos)
      have hconst : (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 4 * deriv ψ (((n : ℝ) + 1)⁻¹)) =
          fun _ ↦ deriv ψ 1 := by
        ext n; exact hc_pos _ (by positivity)
      rw [hconst, zero_pow (by norm_num), zero_mul] at hlim
      exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm
    have hc_neg : ∀ τ : ℝ, τ < 0 → τ ^ 4 * deriv ψ τ = deriv ψ (-1) := fun τ hτ ↦ by
      have h0 := eq_const_of_deriv_eq_zero_Iio
        (fun s hs ↦ (hasDerivAt_pow 4 s).differentiableAt.mul
          ((hψ_c2.fderiv_right (m := 1) (by norm_num) |> fun h ↦ by
            have : deriv ψ = fun y ↦ fderiv ℝ ψ y 1 := by ext y; rfl
            rw [this]
            exact (h.clm_apply contDiff_const).differentiable one_ne_zero s)))
        (fun s hs ↦ hψ_ode s hs.ne) hτ
      dsimp only [Pi.mul_apply] at h0
      have hpow : ((-1 : ℝ) ^ 4) = 1 := by norm_num
      rw [hpow, one_mul] at h0
      exact h0
    have hdψneg1 : deriv ψ (-1) = 0 := by
      have hlim : Tendsto (fun n : ℕ ↦ (-(((n : ℝ) + 1)⁻¹)) ^ 4 * deriv ψ (-(((n : ℝ) + 1)⁻¹)))
          atTop (𝓝 (0 ^ 4 * deriv ψ 0)) :=
        (tendsto_neg_inv_nat_add_one.pow 4).mul (hdψ_cont.continuousAt.tendsto.comp
          tendsto_neg_inv_nat_add_one)
      have hconst : (fun n : ℕ ↦ (-(((n : ℝ) + 1)⁻¹)) ^ 4 * deriv ψ (-(((n : ℝ) + 1)⁻¹))) =
          fun _ ↦ deriv ψ (-1) := by
        ext n; exact hc_neg _ (neg_lt_zero.mpr (by positivity))
      rw [hconst, zero_pow (by norm_num), zero_mul] at hlim
      exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm
    have hder0 : deriv ψ x = 0 := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hmul := hc_neg x hx
        rw [hdψneg1] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hx.ne)
      · have hlim : Tendsto (fun n : ℕ ↦ deriv ψ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (deriv ψ 0)) :=
          hdψ_cont.continuousAt.tendsto.comp tendsto_inv_nat_add_one_pos
        have hconst : (fun n : ℕ ↦ deriv ψ (((n : ℝ) + 1)⁻¹)) = fun _ ↦ 0 := by
          ext n
          have hmul := hc_pos (((n : ℝ) + 1)⁻¹) (by positivity)
          rw [hdψ1] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (by positivity))
        rw [hconst] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · have hmul := hc_pos x hx
        rw [hdψ1] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hx.ne')
    rw [partial1_def]; exact hder0
  have hα_const_x : ∀ x t : ℝ, α (x, t) = α (0, t) := fun x t ↦
    eq_of_deriv_eq_zero_uIcc_h (g := fun τ : ℝ ↦ α (τ, t))
      (fun τ _ ↦ ((hα_c2.contDiffAt).comp τ
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      (fun τ _ ↦ by simpa [partial1_def] using hα_x0 τ t)
    |>.symm
  let α0 : ℝ → ℝ := fun t ↦ α (0, t)
  have hα_t_eq : ∀ x t : ℝ, partial2 α (x, t) = deriv α0 t := fun x t ↦ by
    have hev : (fun τ ↦ α (x, τ)) = fun τ ↦ α0 τ := funext (fun τ ↦ hα_const_x x τ)
    rw [partial2_def]; dsimp only; rw [hev]
  have hξ_eq_u0 : ∀ x t : ℝ, X.xi (x, t, u0) = deriv α0 t - x * deriv g t := by
    intro x t
    by_cases hx : x = 0
    · have hlim : Tendsto (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, t, u0)) atTop
          (𝓝 (X.xi (0, t, u0))) := by
        have hc := (hxi (0, t, u0) (h1_in 0 t)).continuousAt.tendsto
        exact hc.comp (tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds)
      have heq : (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, t, u0)) =
          fun n : ℕ ↦ deriv α0 t - (((n : ℝ) + 1)⁻¹) * deriv g t := by
        ext n
        have h8 := (hEq8_split (x := ((n : ℝ) + 1)⁻¹) (t := t) (by positivity)).2
        rw [hα_t_eq] at h8; linarith
      have hrhs : Tendsto (fun n : ℕ ↦ deriv α0 t - (((n : ℝ) + 1)⁻¹) * deriv g t) atTop
          (𝓝 (deriv α0 t - 0 * deriv g t)) :=
        tendsto_const_nhds.sub (tendsto_inv_nat_add_one_pos.mul tendsto_const_nhds)
      change Tendsto (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, t, u0)) atTop _ at hlim
      rw [heq] at hlim
      have h0 := tendsto_nhds_unique hlim hrhs
      rw [hx]; linarith
    · have h8 := (hEq8_split (x := x) (t := t) hx).2
      rw [hα_t_eq] at h8; linarith
  have hξ_x_eq : ∀ x t : ℝ, partialX X.xi (x, t, u0) = -deriv g t := fun x t ↦ by
    have hev : (fun τ ↦ X.xi (τ, t, u0)) = fun τ ↦ deriv α0 t - τ * deriv g t :=
      funext fun τ ↦ hξ_eq_u0 τ t
    rw [partialX_def]; dsimp only; rw [hev]
    have hd : HasDerivAt (fun τ : ℝ ↦ deriv α0 t - τ * deriv g t) (0 - 1 * deriv g t) x :=
      (hasDerivAt_const x (deriv α0 t)).sub ((hasDerivAt_id' x).mul_const (deriv g t))
    rw [hd.deriv]; ring
  have hα0_eq_dg : ∀ t : ℝ, α0 t = deriv g t := fun t ↦ by
    have h6_1 := (hdet (1, t, u0) ⟨h1_in 1 t, one_ne_zero⟩).2.2.2.2.2.1
    have h6_2 := (hdet (2, t, u0) ⟨h1_in 2 t, two_ne_zero⟩).2.2.2.2.2.1
    rw [partial1_partial2_caseBF_h, partial2_partial2_caseBF_h, partial2_caseBF_h,
      hφu_eq_α _ (h1_in 1 t), hη_t_eq _ (h1_in 1 t), hξ_x_eq 1 t, hξ_eq_u0 1 t, hα_const_x 1 t]
      at h6_1
    rw [partial1_partial2_caseBF_h, partial2_partial2_caseBF_h, partial2_caseBF_h,
      hφu_eq_α _ (h1_in 2 t), hη_t_eq _ (h1_in 2 t), hξ_x_eq 2 t, hξ_eq_u0 2 t, hα_const_x 2 t]
      at h6_2
    have h1' : 4 * (deriv α0 t - deriv g t) + 1 * (α0 t + 3 * deriv g t) = 0 := by
      have hlin : (a * 1 ^ 3) * (4 * (deriv α0 t - deriv g t) + 1 * (α0 t + 3 * deriv g t)) =
          0 := by
        linear_combination h6_1
      exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero ha (by norm_num))
    have h2' : 4 * (deriv α0 t - 2 * deriv g t) + 2 * (α0 t + 3 * deriv g t) = 0 := by
      have hlin : (a * 2 ^ 3) * (4 * (deriv α0 t - 2 * deriv g t) +
          2 * (α0 t + 3 * deriv g t)) = 0 := by
        linear_combination h6_2
      exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero ha (by norm_num))
    linarith
  have hg_dd0 : ∀ t : ℝ, deriv (deriv g) t = 0 := fun t ↦ by
    have h6_1 := (hdet (1, t, u0) ⟨h1_in 1 t, one_ne_zero⟩).2.2.2.2.2.1
    rw [partial1_partial2_caseBF_h, partial2_partial2_caseBF_h, partial2_caseBF_h,
      hφu_eq_α _ (h1_in 1 t), hη_t_eq _ (h1_in 1 t), hξ_x_eq 1 t, hξ_eq_u0 1 t, hα_const_x 1 t]
      at h6_1
    have h1' : 4 * (deriv α0 t - deriv g t) + 1 * (α0 t + 3 * deriv g t) = 0 := by
      have hlin : (a * 1 ^ 3) * (4 * (deriv α0 t - deriv g t) + 1 * (α0 t + 3 * deriv g t)) =
          0 := by
        linear_combination h6_1
      exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero ha (by norm_num))
    rw [hα0_eq_dg t] at h1'
    have hdα0 : deriv α0 t = 0 := by linarith
    have heq : deriv g = α0 := (funext hα0_eq_dg).symm
    rw [heq]; exact hdα0
  have hg_sol : ∀ t : ℝ, g t = g 0 + deriv g 0 * t := ode_second_deriv_eq_zero_univ hg_c2 hg_dd0
  have hdg_sol : ∀ t : ℝ, deriv g t = deriv g 0 := fun t ↦ by
    have heq : g = fun τ ↦ g 0 + deriv g 0 * τ := funext hg_sol
    conv_lhs => rw [heq]
    simp [((hasDerivAt_id' t).const_mul (deriv g 0)).const_add (g 0) |>.deriv]
  have hdα0_sol : ∀ t : ℝ, deriv α0 t = 0 := fun t ↦ by
    have heq : α0 = deriv g := funext fun s ↦ hα0_eq_dg s
    rw [heq]; exact hg_dd0 t
  refine ⟨-deriv g 0, g 0, fun p hp ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hξ_at_u0 p hp, hξ_eq_u0 p.1 p.2.1, hdα0_sol p.2.1, hdg_sol p.2.1]; ring
  · rw [hη_at_0 p hp]; change g p.2.1 = _; rw [hg_sol p.2.1]; ring
  · rw [hφ_eq_α p hp, hα_const_x p.1 p.2.1]; change p.2.2 * α0 p.2.1 = _
    rw [hα0_eq_dg p.2.1, hdg_sol p.2.1]; ring

end CaseBPrivateHelpers

/-- Full classification of `C²` symmetries of Case B on `domainBPos` (`0 < u`) for `a ≠ 0`. -/
theorem isSymmetry_caseB_pos_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainBPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainBPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainBPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainBPos X (grdcDelta (caseBF a) (caseBH b) caseBK) ↔
      ∃ c₁ c₂ : ℝ,
        Set.EqOn X.xi (c₁ • caseBX1 + c₂ • caseBX2).xi domainBPos ∧
        Set.EqOn X.eta (c₁ • caseBX1 + c₂ • caseBX2).eta domainBPos ∧
        Set.EqOn X.phi (c₁ • caseBX1 + c₂ • caseBX2).phi domainBPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, hform⟩ := caseB_solve_on_half ha one_ne_zero isOpen_domainBPos
      domainBPos_subset_domainB (fun _ hq ↦ hq)
      (fun _ _ ↦ (mem_domainBPos_iff _).mpr one_pos)
      (fun _ _ ↦ (mem_domainBPos_iff _).mpr (by norm_num))
      (fun _ _ ↦ (mem_domainBPos_iff _).mpr (by norm_num))
      (fun hGd hGu p hp ↦ eq_at_one_u_of_partialU_eq_zero_pos
        (fun τ hτ ↦ hGd _ ((mem_domainBPos_iff _).mpr hτ))
        (fun τ hτ ↦ hGu _ ((mem_domainBPos_iff _).mpr hτ)) ((mem_domainBPos_iff _).mp hp))
      hsym hxi heta hphi
    refine ⟨c₁, c₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1]; simp [caseBX1_def, caseBX2_def]
    · rw [(hform p hp).2.1]; simp [caseBX1_def, caseBX2_def]
    · rw [(hform p hp).2.2]; simp [caseBX1_def, caseBX2_def]
  · rintro ⟨c₁, c₂, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainBPos h1 h2 h3
      (isSymmetry_mono domainBPos_subset_domainB (isSymmetry_caseB_comb a b c₁ c₂))

/-- Full classification of `C²` symmetries of Case B on `domainBNeg` (`u < 0`) for `a ≠ 0`. -/
theorem isSymmetry_caseB_neg_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainBNeg, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainBNeg, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainBNeg, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainBNeg X (grdcDelta (caseBF a) (caseBH b) caseBK) ↔
      ∃ c₁ c₂ : ℝ,
        Set.EqOn X.xi (c₁ • caseBX1 + c₂ • caseBX2).xi domainBNeg ∧
        Set.EqOn X.eta (c₁ • caseBX1 + c₂ • caseBX2).eta domainBNeg ∧
        Set.EqOn X.phi (c₁ • caseBX1 + c₂ • caseBX2).phi domainBNeg := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, hform⟩ := caseB_solve_on_half ha (by norm_num : (-1 : ℝ) ≠ 0) isOpen_domainBNeg
      domainBNeg_subset_domainB (fun _ hq ↦ hq)
      (fun _ _ ↦ (mem_domainBNeg_iff _).mpr (by norm_num))
      (fun _ _ ↦ (mem_domainBNeg_iff _).mpr (by norm_num))
      (fun _ _ ↦ (mem_domainBNeg_iff _).mpr (by norm_num))
      (fun hGd hGu p hp ↦ eq_at_neg_one_u_of_partialU_eq_zero_neg
        (fun τ hτ ↦ hGd _ ((mem_domainBNeg_iff _).mpr hτ))
        (fun τ hτ ↦ hGu _ ((mem_domainBNeg_iff _).mpr hτ)) ((mem_domainBNeg_iff _).mp hp))
      hsym hxi heta hphi
    refine ⟨c₁, c₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1]; simp [caseBX1_def, caseBX2_def]
    · rw [(hform p hp).2.1]; simp [caseBX1_def, caseBX2_def]
    · rw [(hform p hp).2.2]; simp [caseBX1_def, caseBX2_def]
  · rintro ⟨c₁, c₂, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainBNeg h1 h2 h3
      (isSymmetry_mono domainBNeg_subset_domainB (isSymmetry_caseB_comb a b c₁ c₂))

/-- Global classification of `C²` symmetries of Case B (`a ≠ 0`): every `C²` vector field `X`
on `ℝ × ℝ × ℝ` is a symmetry of Case B on `domainB` if and only if
`X = c₁ • caseBX1 + c₂ • caseBX2`. -/
theorem isSymmetry_caseB_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {X : PointVectorField2D}
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi) :
    IsSecondOrderPdeSymmetryOn domainB X (grdcDelta (caseBF a) (caseBH b) caseBK) ↔
      ∃ c₁ c₂ : ℝ, X = c₁ • caseBX1 + c₂ • caseBX2 := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, hp1, hp2, hp3⟩ :=
      (isSymmetry_caseB_pos_iff ha b (fun q _ ↦ hxi.contDiffAt) (fun q _ ↦ heta.contDiffAt)
        (fun q _ ↦ hphi.contDiffAt)).mp (isSymmetry_mono domainBPos_subset_domainB hsym)
    obtain ⟨d₁, d₂, hn1, hn2, hn3⟩ :=
      (isSymmetry_caseB_neg_iff ha b (fun q _ ↦ hxi.contDiffAt) (fun q _ ↦ heta.contDiffAt)
        (fun q _ ↦ hphi.contDiffAt)).mp (isSymmetry_mono domainBNeg_subset_domainB hsym)
    have hc1 : d₁ = c₁ := by
      have hlim := (hxi.continuous.continuousAt (x := (1, 0, 0))).tendsto
      have hp_lim : Tendsto (fun _ : ℕ ↦ c₁) atTop (𝓝 (X.xi (1, 0, 0))) := by
        have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (1, 0, 0)) :=
          tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) = fun _ ↦ c₁ := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hp1 ((mem_domainBPos_iff ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)).mpr (by positivity))
        change Tendsto (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rwa [heq] at hc
      have hn_lim : Tendsto (fun _ : ℕ ↦ d₁) atTop (𝓝 (X.xi (1, 0, 0))) := by
        have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) atTop
            (𝓝 (1, 0, 0)) :=
          tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_neg_inv_nat_add_one)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) = fun _ ↦ d₁ := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hn1 ((mem_domainBNeg_iff ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))).mpr
              (neg_lt_zero.mpr (by positivity)))
        change Tendsto (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) atTop _ at hc
        rwa [heq] at hc
      have hc1' : c₁ = X.xi (1, 0, 0) := tendsto_nhds_unique tendsto_const_nhds hp_lim
      have hd1' : d₁ = X.xi (1, 0, 0) := tendsto_nhds_unique tendsto_const_nhds hn_lim
      exact hd1'.trans hc1'.symm
    have hc2 : d₂ = c₂ := by
      have hlim := (heta.continuous.continuousAt (x := (0, 0, 0))).tendsto
      have hp_lim : Tendsto (fun _ : ℕ ↦ c₂) atTop (𝓝 (X.eta (0, 0, 0))) := by
        have ht : Tendsto (fun n : ℕ ↦ ((0 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0, 0, 0)) :=
          tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta ((0 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) = fun _ ↦ c₂ := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hp2 ((mem_domainBPos_iff ((0 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)).mpr (by positivity))
        change Tendsto (fun n : ℕ ↦ X.eta ((0 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rwa [heq] at hc
      have hn_lim : Tendsto (fun _ : ℕ ↦ d₂) atTop (𝓝 (X.eta (0, 0, 0))) := by
        have ht : Tendsto (fun n : ℕ ↦ ((0 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) atTop
            (𝓝 (0, 0, 0)) :=
          tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_neg_inv_nat_add_one)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta ((0 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) = fun _ ↦ d₂ := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hn2 ((mem_domainBNeg_iff ((0 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))).mpr
              (neg_lt_zero.mpr (by positivity)))
        change Tendsto (fun n : ℕ ↦ X.eta ((0 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) atTop _ at hc
        rwa [heq] at hc
      have hc2' : c₂ = X.eta (0, 0, 0) := tendsto_nhds_unique tendsto_const_nhds hp_lim
      have hd2' : d₂ = X.eta (0, 0, 0) := tendsto_nhds_unique tendsto_const_nhds hn_lim
      exact hd2'.trans hc2'.symm
    refine ⟨c₁, c₂, PointVectorField2D.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
      (funext fun p ↦ ?_)⟩
    · rcases lt_trichotomy p.2.2 0 with hu | hu | hu
      · simpa [hc1, caseBX1_def, caseBX2_def] using hn1 ((mem_domainBNeg_iff _).mpr hu)
      · have hlim := (hxi.continuous.continuousAt (x := p)).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
          have : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hu]
          rw [← this]
          exact tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.xi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) = fun _ ↦ c₁ * p.1 := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hp1 ((mem_domainBPos_iff (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)).mpr (by positivity))
        change Tendsto (fun n : ℕ ↦ X.xi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc
        simpa [caseBX1_def, caseBX2_def] using (tendsto_nhds_unique hc tendsto_const_nhds)
      · exact hp1 ((mem_domainBPos_iff _).mpr hu)
    · rcases lt_trichotomy p.2.2 0 with hu | hu | hu
      · simpa [hc1, hc2, caseBX1_def, caseBX2_def] using hn2 ((mem_domainBNeg_iff _).mpr hu)
      · have hlim := (heta.continuous.continuousAt (x := p)).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
          have : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hu]
          rw [← this]
          exact tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) =
            fun _ ↦ -c₁ * p.2.1 + c₂ := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hp2 ((mem_domainBPos_iff (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)).mpr (by positivity))
        change Tendsto (fun n : ℕ ↦ X.eta (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc
        simpa [caseBX1_def, caseBX2_def] using (tendsto_nhds_unique hc tendsto_const_nhds)
      · exact hp2 ((mem_domainBPos_iff _).mpr hu)
    · rcases lt_trichotomy p.2.2 0 with hu | hu | hu
      · simpa [hc1, caseBX1_def, caseBX2_def] using hn3 ((mem_domainBNeg_iff _).mpr hu)
      · have hlim := (hphi.continuous.continuousAt (x := p)).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
          have : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hu]
          rw [← this]
          exact tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.phi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) =
            fun n : ℕ ↦ -c₁ * ((n : ℝ) + 1)⁻¹ := by
          ext n; simpa [caseBX1_def, caseBX2_def] using
            hp3 ((mem_domainBPos_iff (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)).mpr (by positivity))
        have hrhs : Tendsto (fun n : ℕ ↦ -c₁ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_nat_add_one_pos.const_mul (-c₁)
        change Tendsto (fun n : ℕ ↦ X.phi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc
        have h0 := tendsto_nhds_unique hc hrhs
        simp [hu, caseBX1_def, caseBX2_def, h0]
      · exact hp3 ((mem_domainBPos_iff _).mpr hu)
  · rintro ⟨c₁, c₂, rfl⟩
    exact isSymmetry_caseB_comb a b c₁ c₂

/-- Coefficient uniqueness for Case B on `domainBPos` (and hence on `domainB` / `Set.univ`). -/
theorem caseB_comb_unique {c₁ c₂ : ℝ}
    (hxi : Set.EqOn (c₁ • caseBX1 + c₂ • caseBX2).xi 0 domainBPos)
    (heta : Set.EqOn (c₁ • caseBX1 + c₂ • caseBX2).eta 0 domainBPos) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hx := hxi (show ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ domainBPos from
    (mem_domainBPos_iff ((1 : ℝ), (0 : ℝ), (1 : ℝ))).mpr one_pos)
  have ht := heta (show ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ domainBPos from
    (mem_domainBPos_iff ((1 : ℝ), (0 : ℝ), (1 : ℝ))).mpr one_pos)
  simp only [Pi.zero_apply, PointVectorField2D.add_xi, PointVectorField2D.smul_xi,
    PointVectorField2D.add_eta, PointVectorField2D.smul_eta, caseBX1_def, caseBX2_def,
    PointVectorField2D.scaleX_xi, PointVectorField2D.scaleU_xi,
    PointVectorField2D.transT_xi, PointVectorField2D.scaleX_eta,
    PointVectorField2D.scaleU_eta, PointVectorField2D.transT_eta, PointVectorField2D.sub_xi,
    PointVectorField2D.sub_eta, PointVectorField2D.neg_xi, PointVectorField2D.neg_eta,
    PointVectorField2D.scaleT_xi, PointVectorField2D.scaleT_eta] at hx ht
  norm_num at hx ht
  exact ⟨hx, ht⟩

end Papers.arxiv_1007_1113
