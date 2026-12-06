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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Necessity, Exhaustiveness, and Uniqueness for Case A (Section 3)

Full bidirectional (`↔`) characterizations and coefficient-uniqueness theorems for Case A
(`f(x, u) = x / u`, `h(x, u) = -2 / u`, `k(x, u) = a u + b` on `domainA = {0 < x ∧ u ≠ 0}`):

* Componentwise classifications on `domainAPos` (`0 < x ∧ 0 < u`) and `domainANeg`
  (`0 < x ∧ u < 0`) across all four parameter regimes `(a ≠ 0 / a = 0) × (b ≠ 0 / b = 0)`.
* Global `C²` classification on `domainAPosX = {0 < x}` (`isSymmetry_caseA_posX_iff_of_ne_zero`).
* Coefficient uniqueness (`caseA_comb_unique_on`, `caseA_comb_a0_unique_on`).

See `SpecialCasesClassificationB.lean` for Case B and `SpecialCasesClassificationCD.lean` for
Cases C and D.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

/-- Upper-`u` connected component `{(x, t, u) | 0 < x ∧ 0 < u}` of `domainA`. -/
def domainAPos : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.2}

/-- Lower-`u` connected component `{(x, t, u) | 0 < x ∧ u < 0}` of `domainA`. -/
def domainANeg : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.2.2 < 0}

/-- Half-space `{(x, t, u) | 0 < x}` containing `domainA`. -/
def domainAPosX : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1}

lemma domainAPos_def : domainAPos = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.2} := by rfl
lemma domainANeg_def : domainANeg = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.2.2 < 0} := by rfl
lemma domainAPosX_def : domainAPosX = {p : ℝ × ℝ × ℝ | 0 < p.1} := by rfl
lemma mem_domainAPos_iff (p : ℝ × ℝ × ℝ) : p ∈ domainAPos ↔ 0 < p.1 ∧ 0 < p.2.2 := by rfl
lemma mem_domainANeg_iff (p : ℝ × ℝ × ℝ) : p ∈ domainANeg ↔ 0 < p.1 ∧ p.2.2 < 0 := by rfl
lemma mem_domainAPosX_iff (p : ℝ × ℝ × ℝ) : p ∈ domainAPosX ↔ 0 < p.1 := by rfl

theorem isOpen_domainAPos : IsOpen domainAPos :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))

theorem isOpen_domainANeg : IsOpen domainANeg :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)

theorem isOpen_domainAPosX : IsOpen domainAPosX :=
  isOpen_lt continuous_const continuous_fst

lemma domainAPos_subset_domainA : domainAPos ⊆ domainA := fun p hp ↦
  (mem_domainA_iff p).mpr ⟨((mem_domainAPos_iff p).mp hp).1, ((mem_domainAPos_iff p).mp hp).2.ne'⟩
lemma domainANeg_subset_domainA : domainANeg ⊆ domainA := fun p hp ↦
  (mem_domainA_iff p).mpr ⟨((mem_domainANeg_iff p).mp hp).1, ((mem_domainANeg_iff p).mp hp).2.ne⟩
lemma domainA_subset_domainAPosX : domainA ⊆ domainAPosX := fun p hp ↦
  (mem_domainAPosX_iff p).mpr ((mem_domainA_iff p).mp hp).1
lemma domainAPos_subset_domainAPosX : domainAPos ⊆ domainAPosX := fun p hp ↦
  (mem_domainAPosX_iff p).mpr ((mem_domainAPos_iff p).mp hp).1
lemma domainANeg_subset_domainAPosX : domainANeg ⊆ domainAPosX := fun p hp ↦
  (mem_domainAPosX_iff p).mpr ((mem_domainANeg_iff p).mp hp).1

section CaseAPrivateHelpers

private lemma caseAF_ne_zero_h {q : ℝ × ℝ} (hx : q.1 ≠ 0) (hu : q.2 ≠ 0) : caseAF q ≠ 0 := by
  rw [caseAF_def]; exact mul_ne_zero hx (inv_ne_zero hu)
private lemma contDiffAt_caseAF_h {q : ℝ × ℝ} (hu : q.2 ≠ 0) : ContDiffAt ℝ 2 caseAF q := by
  rw [show caseAF = fun z : ℝ × ℝ ↦ z.1 * z.2⁻¹ from funext caseAF_def]
  exact contDiffAt_fst.mul (contDiffAt_snd.inv hu)
private lemma differentiableAt_caseAH_h {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    DifferentiableAt ℝ caseAH q := by
  rw [show caseAH = fun z : ℝ × ℝ ↦ (-2 : ℝ) * z.2⁻¹ from
    funext fun z ↦ by rw [caseAH_def, div_eq_mul_inv]]
  exact (differentiableAt_const (-2 : ℝ)).mul (differentiableAt_snd.inv hu)
private lemma differentiableAt_caseAK_h (a b : ℝ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (caseAK a b) q := by
  rw [show caseAK a b = fun z : ℝ × ℝ ↦ a * z.2 + b from funext (caseAK_def a b)]
  exact ((differentiableAt_const a).fun_mul differentiableAt_snd).fun_add (differentiableAt_const b)
private lemma partial1_caseAF_h (q : ℝ × ℝ) : partial1 caseAF q = q.2⁻¹ := by
  rw [partial1_def]; simp only [caseAF_def]
  simp [((hasDerivAt_id' q.1).mul_const q.2⁻¹).deriv]
private lemma partial2_caseAF_h {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial2 caseAF q = -q.1 / q.2 ^ 2 := by
  rw [partial2_def]; simp only [caseAF_def]
  have hd : HasDerivAt (fun τ : ℝ ↦ q.1 * τ⁻¹) (q.1 * (-1 / q.2 ^ 2)) q.2 := by
    simpa [neg_div, one_div] using ((hasDerivAt_id' q.2).inv hu).const_mul q.1
  rw [hd.deriv]; ring
private lemma partial1_partial2_caseAF_h {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial1 (partial2 caseAF) q = -(1 / q.2 ^ 2) := by
  have hev : partial2 caseAF =ᶠ[𝓝 q] fun z : ℝ × ℝ ↦ -z.1 / z.2 ^ 2 :=
    Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hu)
      fun _ hz ↦ partial2_caseAF_h hz
  rw [partial1_congr_nhds hev, partial1_def]; dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ -τ / q.2 ^ 2) (-1 / q.2 ^ 2) q.1 := by
    simpa using (((hasDerivAt_id' q.1).neg).div_const (q.2 ^ 2))
  rw [hd.deriv]; ring
private lemma partial2_partial2_caseAF_h {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial2 (partial2 caseAF) q = 2 * q.1 / q.2 ^ 3 := by
  have hev : partial2 caseAF =ᶠ[𝓝 q] fun z : ℝ × ℝ ↦ -z.1 / z.2 ^ 2 :=
    Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hu)
      fun _ hz ↦ partial2_caseAF_h hz
  rw [partial2_congr_nhds hev, partial2_def]; dsimp only
  have hd := (hasDerivAt_const q.2 (-q.1)).fun_div (hasDerivAt_pow 2 q.2) (pow_ne_zero 2 hu)
  rw [hd.deriv]; field_simp [hu]; ring
private lemma partial1_partial1_caseAF_h (q : ℝ × ℝ) :
    partial1 (partial1 caseAF) q = 0 := by
  have h1 : partial1 caseAF = fun z : ℝ × ℝ ↦ z.2⁻¹ := funext partial1_caseAF_h
  rw [h1, partial1_def]; simp
private lemma partial1_caseAH_h (q : ℝ × ℝ) : partial1 caseAH q = 0 := by
  rw [partial1_def]; simp [caseAH_def]
private lemma partial2_caseAH_h {q : ℝ × ℝ} (hu : q.2 ≠ 0) : partial2 caseAH q = 2 / q.2 ^ 2 := by
  rw [partial2_def]; simp only [caseAH_def]
  have hd := (hasDerivAt_const q.2 (-2 : ℝ)).fun_div (hasDerivAt_id' q.2) hu
  rw [hd.deriv]; ring
private lemma partial1_caseAK_h (a b : ℝ) (q : ℝ × ℝ) : partial1 (caseAK a b) q = 0 := by
  rw [partial1_def]; simp [caseAK_def]
private lemma partial2_caseAK_h (a b : ℝ) (q : ℝ × ℝ) : partial2 (caseAK a b) q = a := by
  rw [partial2_def]; simp only [caseAK_def]
  simp [(((hasDerivAt_id' q.2).const_mul a).add_const b).deriv]

private lemma differentiableAt_div_fst_h {G : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) (hx : q.1 ≠ 0) :
    DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ G r / r.1) q := by
  simpa only [div_eq_mul_inv] using hG.fun_mul (differentiableAt_fst.fun_inv hx)
private lemma partialX_div_fst_h {G : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) (hx : q.1 ≠ 0) :
    partialX (fun r : ℝ × ℝ × ℝ ↦ G r / r.1) q = (partialX G q * q.1 - G q) / q.1 ^ 2 := by
  rw [partialX_def]; simpa using ((hasDerivAt_sliceX hG).fun_div (hasDerivAt_id' q.1) hx).deriv
private lemma partialX_div_fst_sq_h {G : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) (hx : q.1 ≠ 0) :
    partialX (fun r : ℝ × ℝ × ℝ ↦ G r / r.1 ^ 2) q =
      (partialX G q * q.1 ^ 2 - G q * (2 * q.1 ^ 1)) / (q.1 ^ 2) ^ 2 := by
  rw [partialX_def]
  simpa using ((hasDerivAt_sliceX hG).fun_div (hasDerivAt_pow 2 q.1) (pow_ne_zero 2 hx)).deriv

private lemma caseA_cone_constraints {U : Set (ℝ × ℝ × ℝ)} {a b : ℝ} {X : PointVectorField2D}
    (hU : IsOpen U) (hsub : U ⊆ domainA)
    (hseg : ∀ q ∈ U, ∀ τ ∈ Set.uIcc q.2.2 (2 * q.2.2), (q.1, q.2.1, τ) ∈ U)
    (hseg_t : ∀ q ∈ U, ∀ τ : ℝ, (q.1, τ, q.2.2) ∈ U)
    (hseg_x : ∀ q ∈ U, ∀ x : ℝ, 0 < x → (x, q.2.1, q.2.2) ∈ U)
    (hsym : IsSecondOrderPdeSymmetryOn U X (grdcDelta caseAF caseAH (caseAK a b)))
    (hxi : ∀ q ∈ U, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ U, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ U, ContDiffAt ℝ 2 X.phi q) :
    ∀ q ∈ U, partialX X.eta q = 0 ∧ partialU X.eta q = 0 ∧ partialU X.xi q = 0 ∧
      partialT X.xi q = 0 ∧
      X.phi q = (partialT X.eta q + X.xi q / q.1 - 2 * partialX X.xi q) * q.2.2 ∧
      partialT (partialT X.eta) q - a * partialT X.eta q = 0 ∧
      (b = 0 → q.1 * partialX X.xi q - X.xi q = 0) ∧
      (b ≠ 0 → X.xi q = 0) := by
  have hsub' : ∀ {q}, q ∈ U → 0 < q.1 ∧ q.2.2 ≠ 0 := fun hq ↦ (mem_domainA_iff _).mp (hsub hq)
  have hdet0 := (isSecondOrderPdeSymmetryOn_grdcDelta_iff hU
    (fun _ hq ↦ caseAF_ne_zero_h (hsub' hq).1.ne' (hsub' hq).2)
    (fun _ hq ↦ contDiffAt_caseAF_h (hsub' hq).2)
    (fun _ hq ↦ differentiableAt_caseAH_h (hsub' hq).2)
    (fun _ _ ↦ differentiableAt_caseAK_h a b _)
    hxi heta hphi).mp hsym
  have hdet : ∀ q ∈ U, _ := fun q hq ↦
    (isGrdcDeterminingAt_iff caseAF caseAH (caseAK a b) X q).mp (hdet0 q hq)
  have hηx : ∀ q ∈ U, partialX X.eta q = 0 := fun q hq ↦ (hdet q hq).1
  have hηu : ∀ q ∈ U, partialU X.eta q = 0 := fun q hq ↦ (hdet q hq).2.1
  have hξu : ∀ q ∈ U, partialU X.xi q = 0 := fun q hq ↦ (hdet q hq).2.2.1
  have evU : ∀ {q : ℝ × ℝ × ℝ} {f g : ℝ × ℝ × ℝ → ℝ},
      q ∈ U → (∀ r ∈ U, f r = g r) → f =ᶠ[𝓝 q] g := fun hq h ↦
    Filter.eventually_of_mem (hU.mem_nhds hq) h
  have hpx_pt : ∀ {F : ℝ × ℝ × ℝ → ℝ}, (∀ r ∈ U, ContDiffAt ℝ 2 F r) →
      (∀ r ∈ U, partialX F r = 0) → ∀ {q}, q ∈ U → partialX (partialT F) q = 0 :=
    fun hF hFx q hq ↦ by
      rw [partialX_partialT_eq (hF _ hq), partialT_congr_nhds (evU hq hFx)]; simp
  have hpt_px : ∀ {F : ℝ × ℝ × ℝ → ℝ}, (∀ r ∈ U, ContDiffAt ℝ 2 F r) →
      (∀ r ∈ U, partialT F r = 0) → ∀ {q}, q ∈ U → partialT (partialX F) q = 0 :=
    fun hF hFt q hq ↦ by
      rw [← partialX_partialT_eq (hF _ hq), partialX_congr_nhds (evU hq hFt)]; simp
  have u_inv : ∀ {F : ℝ × ℝ × ℝ → ℝ},
      (∀ q ∈ U, ContDiffAt ℝ 2 F q) → (∀ q ∈ U, partialU F q = 0) →
      ∀ {p : ℝ × ℝ × ℝ}, p ∈ U →
      F (p.1, p.2.1, 2 * p.2.2) = F p ∧ partialT F (p.1, p.2.1, 2 * p.2.2) = partialT F p ∧
      partialT (partialT F) (p.1, p.2.1, 2 * p.2.2) = partialT (partialT F) p ∧
      partialX F (p.1, p.2.1, 2 * p.2.2) = partialX F p ∧
      partialX (partialX F) (p.1, p.2.1, 2 * p.2.2) = partialX (partialX F) p := by
    intro F hFd hFu p hp
    have hEq_t : ∀ τ : ℝ, F (p.1, τ, 2 * p.2.2) = F (p.1, τ, p.2.2) := fun τ ↦ by
      refine (eq_of_deriv_eq_zero_uIcc_h (g := fun s ↦ F (p.1, τ, s))
        (a := p.2.2) (b := 2 * p.2.2) (fun s hs ↦ ?_) (fun s hs ↦ ?_)).symm
      · have hm : (p.1, τ, s) ∈ U := hseg_t _ (hseg p hp s hs) τ
        exact ((hFd _ hm).differentiableAt (by norm_num)).comp s
          ((differentiableAt_const _).prodMk
            ((differentiableAt_const _).prodMk differentiableAt_id))
      · have hm : (p.1, τ, s) ∈ U := hseg_t _ (hseg p hp s hs) τ
        simpa [partialU_def] using hFu _ hm
    have hEq_x : ∀ x : ℝ, 0 < x → F (x, p.2.1, 2 * p.2.2) = F (x, p.2.1, p.2.2) := fun x hx ↦ by
      refine (eq_of_deriv_eq_zero_uIcc_h (g := fun s ↦ F (x, p.2.1, s))
        (a := p.2.2) (b := 2 * p.2.2) (fun s hs ↦ ?_) (fun s hs ↦ ?_)).symm
      · have hm : (x, p.2.1, s) ∈ U := hseg_x _ (hseg p hp s hs) x hx
        exact ((hFd _ hm).differentiableAt (by norm_num)).comp s
          ((differentiableAt_const _).prodMk
            ((differentiableAt_const _).prodMk differentiableAt_id))
      · have hm : (x, p.2.1, s) ∈ U := hseg_x _ (hseg p hp s hs) x hx
        simpa [partialU_def] using hFu _ hm
    have hPT_fun : (fun τ ↦ partialT F (p.1, τ, 2 * p.2.2)) =
        fun τ ↦ partialT F (p.1, τ, p.2.2) := by
      ext τ; simp only [partialT_def]; rw [show (fun s ↦ F (p.1, s, 2 * p.2.2)) =
        fun s ↦ F (p.1, s, p.2.2) from funext hEq_t]
    have hPX_ev : (fun x ↦ partialX F (x, p.2.1, 2 * p.2.2)) =ᶠ[𝓝 p.1]
        fun x ↦ partialX F (x, p.2.1, p.2.2) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds (hsub' hp).1) fun x (hx : 0 < x) ↦ ?_
      simp only [partialX_def]
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hx) hEq_x)
    refine ⟨hEq_t p.2.1, congrFun hPT_fun p.2.1, ?_, hPX_ev.self_of_nhds, ?_⟩
    · have h1 := congrArg (fun fn : ℝ → ℝ ↦ deriv fn p.2.1) hPT_fun
      simpa only [partialT_def] using h1
    · have h2 := hPX_ev.deriv_eq
      simpa only [partialX_def] using h2
  have hφ_eq : ∀ q ∈ U,
      X.phi q = (partialT X.eta q + X.xi q / q.1 - 2 * partialX X.xi q) * q.2.2 := fun q hq ↦ by
    have h5 := (hdet q hq).2.2.2.2.1
    rw [partial1_caseAF_h, partial2_caseAF_h (q := (q.1, q.2.2)) (hsub' hq).2, caseAF_def] at h5
    have hx := (hsub' hq).1.ne'; have hu := (hsub' hq).2; field_simp at h5 ⊢; linarith
  have hφu_eq : ∀ q ∈ U,
      partialU X.phi q = partialT X.eta q + X.xi q / q.1 - 2 * partialX X.xi q := fun q hq ↦ by
    have h6 := (hdet q hq).2.2.2.2.2.1
    rw [partial1_partial2_caseAF_h (q := (q.1, q.2.2)) (hsub' hq).2,
      partial2_partial2_caseAF_h (q := (q.1, q.2.2)) (hsub' hq).2,
      partial2_caseAF_h (q := (q.1, q.2.2)) (hsub' hq).2, hφ_eq q hq] at h6
    have hx := (hsub' hq).1.ne'; have hu := (hsub' hq).2; field_simp at h6 ⊢; linarith
  have hφxu_eq : ∀ q ∈ U, partialX (partialU X.phi) q =
      partialX X.xi q / q.1 - X.xi q / q.1 ^ 2 - 2 * partialX (partialX X.xi) q := fun q hq ↦ by
    have hx := (hsub' hq).1.ne'
    have d1 := differentiableAt_partialT (heta q hq)
    have d2 := differentiableAt_div_fst_h ((hxi q hq).differentiableAt (by norm_num)) hx
    have d3 := (differentiableAt_partialX (hxi q hq)).const_mul 2
    rw [partialX_congr_nhds (evU hq hφu_eq), partialX_sub (d1.fun_add d2) d3,
      partialX_add d1 d2, partialX_smul, hpx_pt heta hηx hq,
      partialX_div_fst_h ((hxi q hq).differentiableAt (by norm_num)) hx]
    field_simp; ring
  have hφx_eq : ∀ q ∈ U, partialX X.phi q =
      (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2 - 2 * partialX (partialX X.xi) q) *
        q.2.2 := fun q hq ↦ by
    have hev := evU hq fun r hr ↦ show X.phi r = partialU X.phi r * r.2.2 by
      rw [hφ_eq r hr, hφu_eq r hr]
    rw [partialX_congr_nhds hev,
      partialX_mul (differentiableAt_partialU (hphi q hq)) differentiableAt_snd.snd,
      partialX_snd_snd, hφxu_eq q hq]; ring
  have hEq7 : ∀ q ∈ U, q.1 * q.2.2 * partialT X.xi q =
      q.1 ^ 2 * partialX (partialX X.xi) q + q.1 * partialX X.xi q - X.xi q := fun q hq ↦ by
    have h7 := (hdet q hq).2.2.2.2.2.2.1
    rw [partial1_partial1_caseAF_h, partial1_caseAH_h,
      partial1_partial2_caseAF_h (q := (q.1, q.2.2)) (hsub' hq).2,
      partial2_caseAH_h (q := (q.1, q.2.2)) (hsub' hq).2, partial1_caseAF_h, caseAH_def,
      partial2_caseAF_h (q := (q.1, q.2.2)) (hsub' hq).2, caseAF_def,
      hφ_eq q hq, hφx_eq q hq, hφxu_eq q hq] at h7
    have hx := (hsub' hq).1.ne'; have hu := (hsub' hq).2; field_simp at h7; linarith
  have hξt_all : ∀ q ∈ U, partialT X.xi q = 0 := fun q hq ↦ by
    have hinv := u_inv hxi hξu hq
    have h2mem : (q.1, q.2.1, 2 * q.2.2) ∈ U := hseg q hq (2 * q.2.2) Set.right_mem_uIcc
    have e1 := hEq7 q hq
    have e2 := hEq7 (q.1, q.2.1, 2 * q.2.2) h2mem
    dsimp only at e2; rw [hinv.1, hinv.2.1, hinv.2.2.2.1, hinv.2.2.2.2] at e2
    exact (mul_eq_zero.mp (by linarith : q.1 * q.2.2 * partialT X.xi q = 0)).resolve_left
      (mul_ne_zero (hsub' hq).1.ne' (hsub' hq).2)
  have hEuler_all : ∀ q ∈ U,
      q.1 ^ 2 * partialX (partialX X.xi) q + q.1 * partialX X.xi q - X.xi q = 0 := fun q hq ↦ by
    have e1 := hEq7 q hq; rw [hξt_all q hq, mul_zero] at e1; linarith
  have hφx_simp : ∀ q ∈ U,
      partialX X.phi q = q.2.2 * (3 * partialX X.xi q / q.1 - 3 * X.xi q / q.1 ^ 2) :=
    fun q hq ↦ by
      have hx := (hsub' hq).1.ne'
      have hxx : partialX (partialX X.xi) q = (X.xi q - q.1 * partialX X.xi q) / q.1 ^ 2 := by
        have he := hEuler_all q hq; field_simp; linarith
      rw [hφx_eq q hq, hxx]; field_simp; ring
  have hφxx_simp : ∀ q ∈ U, partialX (partialX X.phi) q =
      q.2.2 * (9 * X.xi q / q.1 ^ 3 - 9 * partialX X.xi q / q.1 ^ 2) := fun q hq ↦ by
    have hx := (hsub' hq).1.ne'
    have d1 := differentiableAt_div_fst_h ((differentiableAt_partialX (hxi q hq)).const_mul 3) hx
    have d2 : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ 3 * X.xi r / r.1 ^ 2) q := by
      simpa only [div_eq_mul_inv] using
        (((hxi q hq).differentiableAt (by norm_num)).const_mul 3).fun_mul
          ((differentiableAt_fst.fun_pow 2).fun_inv (pow_ne_zero 2 hx))
    rw [partialX_congr_nhds (evU hq hφx_simp),
      partialX_mul differentiableAt_snd.snd (d1.fun_sub d2), partialX_snd_snd,
      partialX_sub d1 d2,
      partialX_div_fst_h ((differentiableAt_partialX (hxi q hq)).const_mul 3) hx,
      partialX_div_fst_sq_h (((hxi q hq).differentiableAt (by norm_num)).const_mul 3) hx,
      partialX_smul, partialX_smul]
    have he := hEuler_all q hq
    have hxx : partialX (partialX X.xi) q = (X.xi q - q.1 * partialX X.xi q) / q.1 ^ 2 := by
      field_simp; linarith
    rw [hxx]; field_simp; ring
  have hφt_simp : ∀ q ∈ U, partialT X.phi q = partialT (partialT X.eta) q * q.2.2 :=
    fun q hq ↦ by
      have hx := (hsub' hq).1.ne'; have d1 := differentiableAt_partialT (heta q hq)
      have d2 := differentiableAt_div_fst_h ((hxi q hq).differentiableAt (by norm_num)) hx
      have d3 := (differentiableAt_partialX (hxi q hq)).const_mul 2
      have ht1 : partialT (fun r : ℝ × ℝ × ℝ ↦ X.xi r / r.1) q = 0 := by
        rw [partialT_def,
          ((hasDerivAt_sliceT ((hxi q hq).differentiableAt (by norm_num))).div_const q.1).deriv,
          hξt_all q hq, zero_div]
      rw [partialT_congr_nhds (evU hq hφ_eq),
        partialT_mul ((d1.fun_add d2).fun_sub d3) differentiableAt_snd.snd, partialT_snd_snd,
        partialT_sub (d1.fun_add d2) d3, partialT_add d1 d2, partialT_smul, ht1,
        hpt_px hxi hξt_all hq]; ring
  have hEq8 : ∀ q ∈ U, q.2.2 * (partialT (partialT X.eta) q - a * partialT X.eta q) +
      12 * (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2) +
      b * (X.xi q / q.1 - 2 * partialX X.xi q) = 0 := fun q hq ↦ by
    have h8 := (hdet q hq).2.2.2.2.2.2.2
    rw [partial1_caseAF_h, caseAH_def, caseAF_def, partial1_caseAK_h, partial2_caseAK_h,
      caseAK_def, hφ_eq q hq, hφu_eq q hq, hφx_simp q hq, hφxx_simp q hq, hφt_simp q hq] at h8
    have hx := (hsub' hq).1.ne'; have hu := (hsub' hq).2; field_simp at h8 ⊢; linarith
  have hB_rel : ∀ q ∈ U,
      (12 * q.1 - 2 * b * q.1 ^ 2) * partialX X.xi q + (b * q.1 - 12) * X.xi q = 0 :=
    fun q hq ↦ by
      have invξ := u_inv hxi hξu hq; have invη := u_inv heta hηu hq
      have h2mem : (q.1, q.2.1, 2 * q.2.2) ∈ U := hseg q hq (2 * q.2.2) Set.right_mem_uIcc
      have e1 := hEq8 q hq
      have e2 := hEq8 (q.1, q.2.1, 2 * q.2.2) h2mem
      dsimp only at e2; rw [invξ.1, invξ.2.2.2.1, invη.2.1, invη.2.2.1] at e2
      have hlin : 12 * (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2) +
          b * (X.xi q / q.1 - 2 * partialX X.xi q) = 0 := by linarith
      have hx := (hsub' hq).1.ne'; field_simp at hlin; linarith
  have hηtt : ∀ q ∈ U, partialT (partialT X.eta) q - a * partialT X.eta q = 0 := fun q hq ↦ by
    have e1 := hEq8 q hq
    have hB := hB_rel q hq
    have hx := (hsub' hq).1.ne'
    have hlin : 12 * (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2) +
        b * (X.xi q / q.1 - 2 * partialX X.xi q) = 0 := by
      field_simp; linarith
    have hprod : q.2.2 * (partialT (partialT X.eta) q - a * partialT X.eta q) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (hsub' hq).2
  have hbξx : ∀ q ∈ U, b * partialX X.xi q = 0 := fun q hq ↦ by
    have hd1 := (((hasDerivAt_id' q.1).const_mul 12).fun_sub
      ((hasDerivAt_pow 2 q.1).const_mul (2 * b))).fun_mul
        (hasDerivAt_sliceX (differentiableAt_partialX (hxi q hq)))
    have hd2 := (((hasDerivAt_id' q.1).const_mul b).sub_const 12).fun_mul
      (hasDerivAt_sliceX ((hxi q hq).differentiableAt (by norm_num)))
    have hder : partialX (fun r : ℝ × ℝ × ℝ ↦ (12 * r.1 - 2 * b * r.1 ^ 2) * partialX X.xi r +
        (b * r.1 - 12) * X.xi r) q = 0 :=
      (partialX_congr_nhds (evU (g := 0) hq hB_rel)).trans (by simp)
    rw [partialX_def] at hder; dsimp only at hder; rw [(hd1.fun_add hd2).deriv] at hder
    have hB2 : (-12 * q.1 - b * q.1 ^ 2) * partialX X.xi q + (12 - b * q.1) * X.xi q = 0 := by
      have he := hEuler_all q hq; have hmul := congrArg (fun z ↦ q.1 * z) hder
      linear_combination hmul - (12 - 2 * b * q.1) * he
    have hB1 := hB_rel q hq
    exact (mul_eq_zero.mp (by linarith : (-3 * q.1 ^ 2) * (b * partialX X.xi q) = 0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsub' hq).1.ne'))
  intro q hq
  refine ⟨hηx q hq, hηu q hq, hξu q hq, hξt_all q hq, hφ_eq q hq, hηtt q hq, ?_, ?_⟩
  · intro hb0
    have hB := hB_rel q hq
    rw [hb0] at hB
    linarith
  · intro hb
    have hξx0 : ∀ r ∈ U, partialX X.xi r = 0 := fun r hr ↦
      (mul_eq_zero.mp (hbξx r hr)).resolve_left hb
    have hder : partialX (fun r : ℝ × ℝ × ℝ ↦ (b * r.1 - 12) * X.xi r) q = 0 := by
      refine (partialX_congr_nhds (evU (g := 0) hq fun r hr ↦ ?_)).trans (by simp)
      have h1 := hB_rel r hr; rw [hξx0 r hr, mul_zero, zero_add] at h1; exact h1
    have hd := (((hasDerivAt_id' q.1).const_mul b).sub_const 12).fun_mul
      (hasDerivAt_sliceX ((hxi q hq).differentiableAt (by norm_num)))
    rw [partialX_def] at hder; dsimp only at hder; rw [hd.deriv, hξx0 q hq] at hder
    exact (mul_eq_zero.mp (by linarith)).resolve_left hb

private lemma caseA_solve_on_half {U : Set (ℝ × ℝ × ℝ)} {a b u0 : ℝ} {X : PointVectorField2D}
    (hU : IsOpen U) (hsub : U ⊆ domainA)
    (hseg : ∀ q ∈ U, ∀ τ ∈ Set.uIcc q.2.2 (2 * q.2.2), (q.1, q.2.1, τ) ∈ U)
    (hseg_t : ∀ q ∈ U, ∀ τ : ℝ, (q.1, τ, q.2.2) ∈ U)
    (hseg_x : ∀ q ∈ U, ∀ x : ℝ, 0 < x → (x, q.2.1, q.2.2) ∈ U)
    (hx_in : ∀ x t : ℝ, 0 < x → (x, t, u0) ∈ U)
    (hx_seg : ∀ {F : ℝ × ℝ × ℝ → ℝ}, (∀ q ∈ U, DifferentiableAt ℝ F q) →
      (∀ q ∈ U, partialU F q = 0) → ∀ p ∈ U, F p = F (p.1, p.2.1, u0))
    (hsym : IsSecondOrderPdeSymmetryOn U X (grdcDelta caseAF caseAH (caseAK a b)))
    (hxi : ∀ q ∈ U, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ U, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ U, ContDiffAt ℝ 2 X.phi q) :
    ∃ c₁ c₂ c₃ : ℝ, (b ≠ 0 → c₃ = 0) ∧
      ∀ p ∈ U,
        X.xi p = c₃ * p.1 ∧
        X.eta p = (if a = 0 then c₁ * p.2.1 + c₂ else c₁ * Real.exp (a * p.2.1) + c₂) ∧
        X.phi p = (if a = 0 then (c₁ - c₃) * p.2.2
          else (c₁ * a * Real.exp (a * p.2.1) - c₃) * p.2.2) := by
  have hsub' : ∀ {q}, q ∈ U → 0 < q.1 ∧ q.2.2 ≠ 0 := fun hq ↦ (mem_domainA_iff _).mp (hsub hq)
  have hcon := caseA_cone_constraints hU hsub hseg hseg_t hseg_x hsym hxi heta hphi
  have hηx : ∀ q ∈ U, partialX X.eta q = 0 := fun q hq ↦ (hcon q hq).1
  have hηu : ∀ q ∈ U, partialU X.eta q = 0 := fun q hq ↦ (hcon q hq).2.1
  have hξu : ∀ q ∈ U, partialU X.xi q = 0 := fun q hq ↦ (hcon q hq).2.2.1
  have hξt : ∀ q ∈ U, partialT X.xi q = 0 := fun q hq ↦ (hcon q hq).2.2.2.1
  have hφ : ∀ q ∈ U,
      X.phi q = (partialT X.eta q + X.xi q / q.1 - 2 * partialX X.xi q) * q.2.2 :=
    fun q hq ↦ (hcon q hq).2.2.2.2.1
  have hηtt : ∀ q ∈ U, partialT (partialT X.eta) q - a * partialT X.eta q = 0 :=
    fun q hq ↦ (hcon q hq).2.2.2.2.2.1
  have hEuler : ∀ q ∈ U, b = 0 → q.1 * partialX X.xi q - X.xi q = 0 :=
    fun q hq ↦ (hcon q hq).2.2.2.2.2.2.1
  have hbξ0 : ∀ q ∈ U, b ≠ 0 → X.xi q = 0 := fun q hq ↦ (hcon q hq).2.2.2.2.2.2.2
  have hη_at_1 : ∀ p ∈ U, X.eta p = X.eta (1, p.2.1, u0) := fun p hp ↦ by
    have h1 := hx_seg (fun q hq ↦ (heta q hq).differentiableAt (by norm_num)) hηu p hp
    have h2 : X.eta (p.1, p.2.1, u0) = X.eta (1, p.2.1, u0) :=
      eq_at_one_x_of_partialX_eq_zero_pos
        (fun τ hτ ↦ (heta _ (hx_in τ p.2.1 hτ)).differentiableAt (by norm_num))
        (fun τ hτ ↦ hηx _ (hx_in τ p.2.1 hτ)) (hsub' hp).1
    exact h1.trans h2
  have hη_t_eq : ∀ p ∈ U, partialT X.eta p = deriv (fun τ ↦ X.eta (1, τ, u0)) p.2.1 :=
    fun p hp ↦ by
      have hev : X.eta =ᶠ[𝓝 p] fun q ↦ X.eta (1, q.2.1, u0) :=
        Filter.eventually_of_mem (hU.mem_nhds hp) hη_at_1
      rw [partialT_congr_nhds hev, partialT_def]
  let g : ℝ → ℝ := fun τ ↦ X.eta (1, τ, u0)
  have hg_c2 : ContDiff ℝ 2 g :=
    contDiff_iff_contDiffAt.mpr fun τ ↦ contDiffAt_sliceT (heta _ (hx_in 1 τ one_pos))
  have hg_ode : ∀ τ : ℝ, deriv (deriv g) τ = a * deriv g τ := fun τ ↦ by
    have h := hηtt (1, τ, u0) (hx_in 1 τ one_pos)
    have hpt1 : partialT X.eta (1, τ, u0) = deriv g τ := by rw [partialT_def]
    have hev_t : partialT X.eta =ᶠ[𝓝 (1, τ, u0)] fun q ↦ deriv g q.2.1 :=
      Filter.eventually_of_mem (hU.mem_nhds (hx_in 1 τ one_pos)) fun q hq ↦ hη_t_eq q hq
    have hpt2 : partialT (partialT X.eta) (1, τ, u0) = deriv (deriv g) τ := by
      rw [partialT_congr_nhds hev_t, partialT_def]
    rw [hpt1, hpt2] at h
    linarith
  have hξ_at_u0 : ∀ p ∈ U, X.xi p = X.xi (p.1, 0, u0) := fun p hp ↦ by
    have h1 := hx_seg (fun q hq ↦ (hxi q hq).differentiableAt (by norm_num)) hξu p hp
    have h2 : X.xi (p.1, p.2.1, u0) = X.xi (p.1, 0, u0) :=
      eq_at_zero_t_of_partialT_eq_zero_on
        (fun τ ↦ (hxi _ (hx_in p.1 τ (hsub' hp).1)).differentiableAt (by norm_num))
        (fun τ ↦ hξt _ (hx_in p.1 τ (hsub' hp).1)) p.2.1
    exact h1.trans h2
  let kfun : ℝ → ℝ := fun x ↦ X.xi (x, 0, u0)
  let c₃ : ℝ := if b = 0 then kfun 1 else 0
  have hc₃_b : b ≠ 0 → c₃ = 0 := fun hb ↦ by simp [c₃, hb]
  have hξ_form : ∀ p ∈ U, X.xi p = c₃ * p.1 := fun p hp ↦ by
    rw [hξ_at_u0 p hp]
    by_cases hb : b = 0
    · simp only [c₃, hb, ↓reduceIte, kfun]
      exact ode_x_deriv_eq_self_Ioi
        (fun x hx ↦ ((hxi _ (hx_in x 0 hx)).differentiableAt (by norm_num)).comp x
          (differentiableAt_id.prodMk (differentiableAt_const _)))
        (fun x hx ↦ by
          change x * deriv (fun τ ↦ X.xi (τ, 0, u0)) x - X.xi (x, 0, u0) = 0
          simpa [partialX_def] using hEuler _ (hx_in x 0 hx) hb) (hsub' hp).1
    · simp only [c₃, hb, ↓reduceIte, zero_mul]
      exact hbξ0 _ (hx_in p.1 0 (hsub' hp).1) hb
  have hξ_x_eq : ∀ p ∈ U, partialX X.xi p = c₃ := fun p hp ↦ by
    have hev : X.xi =ᶠ[𝓝 p] fun q ↦ c₃ * q.1 := Filter.eventually_of_mem (hU.mem_nhds hp) hξ_form
    rw [partialX_congr_nhds hev, partialX_def]; simp [((hasDerivAt_id' p.1).const_mul c₃).deriv]
  by_cases ha : a = 0
  · refine ⟨deriv g 0, g 0, c₃, hc₃_b, fun p hp ↦ ?_⟩
    have hg_sol : ∀ τ : ℝ, g τ = g 0 + deriv g 0 * τ :=
      ode_second_deriv_eq_zero_univ hg_c2 fun τ ↦ by simpa [ha] using hg_ode τ
    have hdg_sol : ∀ τ : ℝ, deriv g τ = deriv g 0 := fun τ ↦ by
      have heq : g = fun s ↦ g 0 + deriv g 0 * s := funext hg_sol
      conv_lhs => rw [heq]
      simp [((hasDerivAt_id' τ).const_mul (deriv g 0)).const_add (g 0) |>.deriv]
    refine ⟨hξ_form p hp, ?_, ?_⟩
    · simp only [ha, ↓reduceIte]
      rw [hη_at_1 p hp]; change g p.2.1 = _; rw [hg_sol p.2.1]; ring
    · simp only [ha, ↓reduceIte]
      rw [hφ p hp, hη_t_eq p hp, hdg_sol p.2.1, hξ_form p hp, hξ_x_eq p hp]
      have hx : p.1 ≠ 0 := (hsub' hp).1.ne'
      field_simp [hx]; ring
  · refine ⟨deriv g 0 / a, g 0 - deriv g 0 / a, c₃, hc₃_b, fun p hp ↦ ?_⟩
    have hg_sol : ∀ τ : ℝ, g τ = (deriv g 0 / a) * Real.exp (a * τ) + (g 0 - deriv g 0 / a) :=
      ode_second_deriv_eq_mul_univ ha hg_c2 hg_ode
    have hdg_sol : ∀ τ : ℝ, deriv g τ = (deriv g 0 / a) * a * Real.exp (a * τ) := fun τ ↦ by
      have heq : g = fun s ↦ (deriv g 0 / a) * Real.exp (a * s) + (g 0 - deriv g 0 / a) :=
        funext hg_sol
      conv_lhs => rw [heq]
      have hd := (((hasDerivAt_id' τ).const_mul a).exp.const_mul (deriv g 0 / a)).add_const
        (g 0 - deriv g 0 / a)
      rw [hd.deriv]; ring
    refine ⟨hξ_form p hp, ?_, ?_⟩
    · simp only [ha, ↓reduceIte]
      rw [hη_at_1 p hp]; exact hg_sol p.2.1
    · simp only [ha, ↓reduceIte]
      rw [hφ p hp, hη_t_eq p hp, hdg_sol p.2.1, hξ_form p hp, hξ_x_eq p hp]
      have hx : p.1 ≠ 0 := (hsub' hp).1.ne'
      field_simp [hx]; ring

end CaseAPrivateHelpers

private lemma domainAPos_seg :
    ∀ q ∈ domainAPos, ∀ τ ∈ Set.uIcc q.2.2 (2 * q.2.2), (q.1, q.2.1, τ) ∈ domainAPos := by
  intro q hq τ hτ
  rw [Set.uIcc_of_le (by linarith [hq.2])] at hτ
  exact ⟨hq.1, lt_of_lt_of_le hq.2 hτ.1⟩

private lemma domainANeg_seg :
    ∀ q ∈ domainANeg, ∀ τ ∈ Set.uIcc q.2.2 (2 * q.2.2), (q.1, q.2.1, τ) ∈ domainANeg := by
  intro q hq τ hτ
  rw [Set.uIcc_of_ge (by linarith [hq.2])] at hτ
  exact ⟨hq.1, lt_of_le_of_lt hτ.2 hq.2⟩

private lemma contDiffAt_caseAX1_a0_h (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 caseAX1A0.xi p ∧ ContDiffAt ℝ 2 caseAX1A0.eta p ∧
    ContDiffAt ℝ 2 caseAX1A0.phi p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show caseAX1A0.xi = 0 from funext fun _ ↦ by simp [caseAX1A0_def]]
    exact contDiffAt_const
  · rw [show caseAX1A0.eta = fun q ↦ q.2.1 from funext fun _ ↦ by simp [caseAX1A0_def]]
    exact contDiffAt_snd.fst
  · rw [show caseAX1A0.phi = fun q ↦ q.2.2 from funext fun _ ↦ by simp [caseAX1A0_def]]
    exact contDiffAt_snd.snd

private lemma contDiffAt_caseAX2_h (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 caseAX2.xi p ∧ ContDiffAt ℝ 2 caseAX2.eta p ∧
    ContDiffAt ℝ 2 caseAX2.phi p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show caseAX2.xi = 0 from funext fun _ ↦ by simp [caseAX2_def]]
    exact contDiffAt_const
  · rw [show caseAX2.eta = fun _ ↦ 1 from funext fun _ ↦ by simp [caseAX2_def]]
    exact contDiffAt_const
  · rw [show caseAX2.phi = 0 from funext fun _ ↦ by simp [caseAX2_def]]
    exact contDiffAt_const

private lemma contDiffAt_caseAX3_h (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 caseAX3Repaired.xi p ∧ ContDiffAt ℝ 2 caseAX3Repaired.eta p ∧
    ContDiffAt ℝ 2 caseAX3Repaired.phi p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show caseAX3Repaired.xi = fun q ↦ q.1 from funext fun _ ↦ by simp [caseAX3Repaired_def]]
    exact contDiffAt_fst
  · rw [show caseAX3Repaired.eta = 0 from funext fun _ ↦ by simp [caseAX3Repaired_def]]
    exact contDiffAt_const
  · rw [show caseAX3Repaired.phi = fun q ↦ -q.2.2 from
      funext fun _ ↦ by simp [caseAX3Repaired_def]]
    exact contDiffAt_snd.snd.neg

private lemma isSymmetry_caseA_a0_comb (b c₁ c₂ : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA (c₁ • caseAX1A0 + c₂ • caseAX2)
      (grdcDelta caseAF caseAH (caseAK 0 b)) :=
  isSymmetry_smul_add c₁ c₂ (isSymmetry_caseAX1_a0 b) (isSymmetry_caseAX2 0 b)
    (fun p _ ↦ (contDiffAt_caseAX1_a0_h p).1) (fun p _ ↦ (contDiffAt_caseAX2_h p).1)
    (fun p _ ↦ (contDiffAt_caseAX1_a0_h p).2.1) (fun p _ ↦ (contDiffAt_caseAX2_h p).2.1)
    (fun p _ ↦ (contDiffAt_caseAX1_a0_h p).2.2) (fun p _ ↦ (contDiffAt_caseAX2_h p).2.2)

private lemma isSymmetry_caseA_a0_comb3 (c₁ c₂ c₃ : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired)
      (grdcDelta caseAF caseAH (caseAK 0 0)) := by
  refine IsSecondOrderPdeSymmetryOn.add (isSymmetry_caseA_a0_comb 0 c₁ c₂)
    ((isSymmetry_caseAX3_repaired 0).smul c₃)
    (fun p _ ↦ by
      rw [show (c₁ • caseAX1A0 + c₂ • caseAX2).xi = 0 from funext fun _ ↦ by
        simp [caseAX1A0_def, caseAX2_def]]
      exact contDiffAt_const)
    (fun p _ ↦ (funext (PointVectorField2D.smul_xi c₃ _)).symm ▸
      ((contDiffAt_caseAX3_h p).1.const_smul c₃))
    (fun p _ ↦ by
      rw [show (c₁ • caseAX1A0 + c₂ • caseAX2).eta = fun q ↦ c₁ * q.2.1 + c₂ from
        funext fun _ ↦ by simp [caseAX1A0_def, caseAX2_def]]
      exact (contDiffAt_const.mul contDiffAt_snd.fst).add contDiffAt_const)
    (fun p _ ↦ (funext (PointVectorField2D.smul_eta c₃ _)).symm ▸
      ((contDiffAt_caseAX3_h p).2.1.const_smul c₃))
    (fun p _ ↦ by
      rw [show (c₁ • caseAX1A0 + c₂ • caseAX2).phi = fun q ↦ c₁ * q.2.2 from
        funext fun _ ↦ by simp [caseAX1A0_def, caseAX2_def]]
      exact contDiffAt_const.mul contDiffAt_snd.snd)
    (fun p _ ↦ (funext (PointVectorField2D.smul_phi c₃ _)).symm ▸
      ((contDiffAt_caseAX3_h p).2.2.const_smul c₃))

private lemma caseA_solve_on_pos_h {a b : ℝ} {X : PointVectorField2D}
    (hsym : IsSecondOrderPdeSymmetryOn domainAPos X (grdcDelta caseAF caseAH (caseAK a b)))
    (hxi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.phi q) :
    ∃ c₁ c₂ c₃ : ℝ, (b ≠ 0 → c₃ = 0) ∧
      ∀ p ∈ domainAPos,
        X.xi p = c₃ * p.1 ∧
        X.eta p = (if a = 0 then c₁ * p.2.1 + c₂ else c₁ * Real.exp (a * p.2.1) + c₂) ∧
        X.phi p = (if a = 0 then (c₁ - c₃) * p.2.2
          else (c₁ * a * Real.exp (a * p.2.1) - c₃) * p.2.2) :=
  caseA_solve_on_half isOpen_domainAPos domainAPos_subset_domainA domainAPos_seg
    (fun _ hq _ ↦ hq)
    (fun _ hq _ hx ↦ (mem_domainAPos_iff _).mpr ⟨hx, ((mem_domainAPos_iff _).mp hq).2⟩)
    (fun _ _ hx ↦ (mem_domainAPos_iff _).mpr ⟨hx, one_pos⟩)
    (fun hGd hGu _ hp ↦ eq_at_one_u_of_partialU_eq_zero_pos
      (fun _ hτ ↦ hGd _ ((mem_domainAPos_iff _).mpr ⟨((mem_domainAPos_iff _).mp hp).1, hτ⟩))
      (fun _ hτ ↦ hGu _ ((mem_domainAPos_iff _).mpr ⟨((mem_domainAPos_iff _).mp hp).1, hτ⟩))
      ((mem_domainAPos_iff _).mp hp).2)
    hsym hxi heta hphi

private lemma caseA_solve_on_neg_h {a b : ℝ} {X : PointVectorField2D}
    (hsym : IsSecondOrderPdeSymmetryOn domainANeg X (grdcDelta caseAF caseAH (caseAK a b)))
    (hxi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.phi q) :
    ∃ c₁ c₂ c₃ : ℝ, (b ≠ 0 → c₃ = 0) ∧
      ∀ p ∈ domainANeg,
        X.xi p = c₃ * p.1 ∧
        X.eta p = (if a = 0 then c₁ * p.2.1 + c₂ else c₁ * Real.exp (a * p.2.1) + c₂) ∧
        X.phi p = (if a = 0 then (c₁ - c₃) * p.2.2
          else (c₁ * a * Real.exp (a * p.2.1) - c₃) * p.2.2) :=
  caseA_solve_on_half isOpen_domainANeg domainANeg_subset_domainA domainANeg_seg
    (fun _ hq _ ↦ hq)
    (fun _ hq _ hx ↦ (mem_domainANeg_iff _).mpr ⟨hx, ((mem_domainANeg_iff _).mp hq).2⟩)
    (fun _ _ hx ↦ (mem_domainANeg_iff _).mpr ⟨hx, by norm_num⟩)
    (fun hGd hGu _ hp ↦ eq_at_neg_one_u_of_partialU_eq_zero_neg
      (fun _ hτ ↦ hGd _ ((mem_domainANeg_iff _).mpr ⟨((mem_domainANeg_iff _).mp hp).1, hτ⟩))
      (fun _ hτ ↦ hGu _ ((mem_domainANeg_iff _).mpr ⟨((mem_domainANeg_iff _).mp hp).1, hτ⟩))
      ((mem_domainANeg_iff _).mp hp).2)
    hsym hxi heta hphi

/-- Full classification of `C²` symmetries of Case A on `domainAPos` (`0 < x ∧ 0 < u`) when
`a ≠ 0` and `b ≠ 0`. -/
theorem isSymmetry_caseA_pos_iff_of_ne_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainAPos X (grdcDelta caseAF caseAH (caseAK a b)) ↔
      ∃ c₁ c₂ : ℝ,
        Set.EqOn X.xi (c₁ • caseAX1Repaired a + c₂ • caseAX2).xi domainAPos ∧
        Set.EqOn X.eta (c₁ • caseAX1Repaired a + c₂ • caseAX2).eta domainAPos ∧
        Set.EqOn X.phi (c₁ • caseAX1Repaired a + c₂ • caseAX2).phi domainAPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, hc3, hform⟩ := caseA_solve_on_pos_h hsym hxi heta hphi
    have hc3_eq := hc3 hb
    refine ⟨c₁, c₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1, hc3_eq, zero_mul]
      simp [caseAX1Repaired_def, caseAX2_def]
    · rw [(hform p hp).2.1]; simp [ha, caseAX1Repaired_def, caseAX2_def]
    · rw [(hform p hp).2.2, hc3_eq]; simp [ha, caseAX1Repaired_def, caseAX2_def]; ring
  · rintro ⟨c₁, c₂, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainAPos h1 h2 h3
      (isSymmetry_mono domainAPos_subset_domainA (isSymmetry_caseA_comb a b c₁ c₂))

/-- Full classification of `C²` symmetries of Case A on `domainAPos` (`0 < x ∧ 0 < u`) when
`a ≠ 0` and `b = 0`. -/
theorem isSymmetry_caseA_pos_iff_of_ne_zero {a : ℝ} (ha : a ≠ 0)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainAPos X (grdcDelta caseAF caseAH (caseAK a 0)) ↔
      ∃ c₁ c₂ c₃ : ℝ,
        Set.EqOn X.xi
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi domainAPos ∧
        Set.EqOn X.eta
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta domainAPos ∧
        Set.EqOn X.phi
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).phi domainAPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, _, hform⟩ := caseA_solve_on_pos_h hsym hxi heta hphi
    refine ⟨c₁, c₂, c₃, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1]; simp [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.1]; simp [ha, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.2]
      simp [ha, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def]; ring
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainAPos h1 h2 h3
      (isSymmetry_mono domainAPos_subset_domainA (isSymmetry_caseA_comb_of_b_eq_zero a c₁ c₂ c₃))

/-- Full classification of `C²` symmetries of Case A on `domainAPos` (`0 < x ∧ 0 < u`) when
`a = 0` and `b ≠ 0`. -/
theorem isSymmetry_caseA_pos_iff_of_zero_ne {b : ℝ} (hb : b ≠ 0)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainAPos X (grdcDelta caseAF caseAH (caseAK 0 b)) ↔
      ∃ c₁ c₂ : ℝ,
        Set.EqOn X.xi (c₁ • caseAX1A0 + c₂ • caseAX2).xi domainAPos ∧
        Set.EqOn X.eta (c₁ • caseAX1A0 + c₂ • caseAX2).eta domainAPos ∧
        Set.EqOn X.phi (c₁ • caseAX1A0 + c₂ • caseAX2).phi domainAPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, hc3, hform⟩ := caseA_solve_on_pos_h hsym hxi heta hphi
    have hc3_eq := hc3 hb
    refine ⟨c₁, c₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1, hc3_eq, zero_mul]; simp [caseAX1A0_def, caseAX2_def]
    · rw [(hform p hp).2.1]; simp [caseAX1A0_def, caseAX2_def]
    · rw [(hform p hp).2.2, hc3_eq]; simp [caseAX1A0_def, caseAX2_def]
  · rintro ⟨c₁, c₂, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainAPos h1 h2 h3
      (isSymmetry_mono domainAPos_subset_domainA (isSymmetry_caseA_a0_comb b c₁ c₂))

/-- Full classification of `C²` symmetries of Case A on `domainAPos` (`0 < x ∧ 0 < u`) when
`a = 0` and `b = 0`. -/
theorem isSymmetry_caseA_pos_iff_of_zero_zero {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainAPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainAPos X (grdcDelta caseAF caseAH (caseAK 0 0)) ↔
      ∃ c₁ c₂ c₃ : ℝ,
        Set.EqOn X.xi (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi domainAPos ∧
        Set.EqOn X.eta
          (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta domainAPos ∧
        Set.EqOn X.phi
          (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).phi domainAPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, _, hform⟩ := caseA_solve_on_pos_h hsym hxi heta hphi
    refine ⟨c₁, c₂, c₃, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1]; simp [caseAX1A0_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.1]; simp [caseAX1A0_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.2]; simp [caseAX1A0_def, caseAX2_def, caseAX3Repaired_def]; ring
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainAPos h1 h2 h3
      (isSymmetry_mono domainAPos_subset_domainA (isSymmetry_caseA_a0_comb3 c₁ c₂ c₃))

/-- Full classification of `C²` symmetries of Case A on `domainANeg` (`0 < x ∧ u < 0`) when
`a ≠ 0` and `b ≠ 0`. -/
theorem isSymmetry_caseA_neg_iff_of_ne_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainANeg X (grdcDelta caseAF caseAH (caseAK a b)) ↔
      ∃ c₁ c₂ : ℝ,
        Set.EqOn X.xi (c₁ • caseAX1Repaired a + c₂ • caseAX2).xi domainANeg ∧
        Set.EqOn X.eta (c₁ • caseAX1Repaired a + c₂ • caseAX2).eta domainANeg ∧
        Set.EqOn X.phi (c₁ • caseAX1Repaired a + c₂ • caseAX2).phi domainANeg := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, hc3, hform⟩ := caseA_solve_on_neg_h hsym hxi heta hphi
    have hc3_eq := hc3 hb
    refine ⟨c₁, c₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1, hc3_eq, zero_mul]; simp [caseAX1Repaired_def, caseAX2_def]
    · rw [(hform p hp).2.1]; simp [ha, caseAX1Repaired_def, caseAX2_def]
    · rw [(hform p hp).2.2, hc3_eq]; simp [ha, caseAX1Repaired_def, caseAX2_def]; ring
  · rintro ⟨c₁, c₂, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainANeg h1 h2 h3
      (isSymmetry_mono domainANeg_subset_domainA (isSymmetry_caseA_comb a b c₁ c₂))

/-- Full classification of `C²` symmetries of Case A on `domainANeg` (`0 < x ∧ u < 0`) when
`a ≠ 0` and `b = 0`. -/
theorem isSymmetry_caseA_neg_iff_of_ne_zero {a : ℝ} (ha : a ≠ 0)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainANeg X (grdcDelta caseAF caseAH (caseAK a 0)) ↔
      ∃ c₁ c₂ c₃ : ℝ,
        Set.EqOn X.xi
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi domainANeg ∧
        Set.EqOn X.eta
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta domainANeg ∧
        Set.EqOn X.phi
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).phi domainANeg := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, _, hform⟩ := caseA_solve_on_neg_h hsym hxi heta hphi
    refine ⟨c₁, c₂, c₃, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1]; simp [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.1]; simp [ha, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.2]
      simp [ha, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def]; ring
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainANeg h1 h2 h3
      (isSymmetry_mono domainANeg_subset_domainA (isSymmetry_caseA_comb_of_b_eq_zero a c₁ c₂ c₃))

/-- Full classification of `C²` symmetries of Case A on `domainANeg` (`0 < x ∧ u < 0`) when
`a = 0` and `b ≠ 0`. -/
theorem isSymmetry_caseA_neg_iff_of_zero_ne {b : ℝ} (hb : b ≠ 0)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainANeg X (grdcDelta caseAF caseAH (caseAK 0 b)) ↔
      ∃ c₁ c₂ : ℝ,
        Set.EqOn X.xi (c₁ • caseAX1A0 + c₂ • caseAX2).xi domainANeg ∧
        Set.EqOn X.eta (c₁ • caseAX1A0 + c₂ • caseAX2).eta domainANeg ∧
        Set.EqOn X.phi (c₁ • caseAX1A0 + c₂ • caseAX2).phi domainANeg := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, hc3, hform⟩ := caseA_solve_on_neg_h hsym hxi heta hphi
    have hc3_eq := hc3 hb
    refine ⟨c₁, c₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1, hc3_eq, zero_mul]; simp [caseAX1A0_def, caseAX2_def]
    · rw [(hform p hp).2.1]; simp [caseAX1A0_def, caseAX2_def]
    · rw [(hform p hp).2.2, hc3_eq]; simp [caseAX1A0_def, caseAX2_def]
  · rintro ⟨c₁, c₂, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainANeg h1 h2 h3
      (isSymmetry_mono domainANeg_subset_domainA (isSymmetry_caseA_a0_comb b c₁ c₂))

/-- Full classification of `C²` symmetries of Case A on `domainANeg` (`0 < x ∧ u < 0`) when
`a = 0` and `b = 0`. -/
theorem isSymmetry_caseA_neg_iff_of_zero_zero {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainANeg, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainANeg X (grdcDelta caseAF caseAH (caseAK 0 0)) ↔
      ∃ c₁ c₂ c₃ : ℝ,
        Set.EqOn X.xi (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi domainANeg ∧
        Set.EqOn X.eta
          (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta domainANeg ∧
        Set.EqOn X.phi
          (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).phi domainANeg := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, _, hform⟩ := caseA_solve_on_neg_h hsym hxi heta hphi
    refine ⟨c₁, c₂, c₃, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [(hform p hp).1]; simp [caseAX1A0_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.1]; simp [caseAX1A0_def, caseAX2_def, caseAX3Repaired_def]
    · rw [(hform p hp).2.2]; simp [caseAX1A0_def, caseAX2_def, caseAX3Repaired_def]; ring
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainANeg h1 h2 h3
      (isSymmetry_mono domainANeg_subset_domainA (isSymmetry_caseA_a0_comb3 c₁ c₂ c₃))

/-- Global classification on `{p | 0 < p.1}` for `C²` symmetries of Case A (`a ≠ 0`, `b = 0`):
continuity across `u = 0` locks the `u > 0` and `u < 0` components into a single linear
combination. -/
theorem isSymmetry_caseA_posX_iff_of_ne_zero {a : ℝ} (ha : a ≠ 0) {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainAPosX, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainAPosX, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainAPosX, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainA X (grdcDelta caseAF caseAH (caseAK a 0)) ↔
      ∃ c₁ c₂ c₃ : ℝ,
        Set.EqOn X.xi
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi domainAPosX ∧
        Set.EqOn X.eta
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta domainAPosX ∧
        Set.EqOn X.phi
          (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).phi domainAPosX := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, hp1, hp2, hp3⟩ :=
      (isSymmetry_caseA_pos_iff_of_ne_zero ha
        (fun q hq ↦ hxi q (domainAPos_subset_domainAPosX hq))
        (fun q hq ↦ heta q (domainAPos_subset_domainAPosX hq))
        (fun q hq ↦ hphi q (domainAPos_subset_domainAPosX hq))).mp
        (isSymmetry_mono domainAPos_subset_domainA hsym)
    obtain ⟨d₁, d₂, d₃, hn1, hn2, hn3⟩ :=
      (isSymmetry_caseA_neg_iff_of_ne_zero ha
        (fun q hq ↦ hxi q (domainANeg_subset_domainAPosX hq))
        (fun q hq ↦ heta q (domainANeg_subset_domainAPosX hq))
        (fun q hq ↦ hphi q (domainANeg_subset_domainAPosX hq))).mp
        (isSymmetry_mono domainANeg_subset_domainA hsym)
    have hlim_xi :=
      (hxi (1, 0, 0) ((mem_domainAPosX_iff (1, 0, 0)).mpr one_pos)).continuousAt.tendsto
    have hc3_pos : Tendsto (fun _ : ℕ ↦ c₃) atTop (𝓝 (X.xi (1, 0, 0))) := by
      have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (1, 0, 0)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
      have hc := hlim_xi.comp ht
      have heq : (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) = fun _ ↦ c₃ := by
        ext n
        exact hp1 ((mem_domainAPos_iff ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)).mpr
          ⟨one_pos, by positivity⟩) |>.trans (by simp [caseAX1Repaired_def, caseAX2_def,
            caseAX3Repaired_def])
      change Tendsto (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), ((n : ℝ) + 1)⁻¹)) atTop _ at hc
      rwa [heq] at hc
    have hc3_neg : Tendsto (fun _ : ℕ ↦ d₃) atTop (𝓝 (X.xi (1, 0, 0))) := by
      have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) atTop
          (𝓝 (1, 0, 0)) :=
        tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds tendsto_neg_inv_nat_add_one)
      have hc := hlim_xi.comp ht
      have heq : (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) = fun _ ↦ d₃ := by
        ext n
        have hmem : ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹)) ∈ domainANeg :=
          (mem_domainANeg_iff _).mpr ⟨one_pos, neg_lt_zero.mpr (by positivity)⟩
        simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using hn1 hmem
      change Tendsto (fun n : ℕ ↦ X.xi ((1 : ℝ), (0 : ℝ), -(((n : ℝ) + 1)⁻¹))) atTop _ at hc
      rwa [heq] at hc
    have hc3_eq : c₃ = X.xi (1, 0, 0) := tendsto_nhds_unique tendsto_const_nhds hc3_pos
    have hd3_eq : d₃ = X.xi (1, 0, 0) := tendsto_nhds_unique tendsto_const_nhds hc3_neg
    have hd3 : d₃ = c₃ := hd3_eq.trans hc3_eq.symm
    have hη_match : ∀ t : ℝ, c₁ * Real.exp (a * t) + c₂ = d₁ * Real.exp (a * t) + d₂ := fun t ↦ by
      have hlim :=
        (heta (1, t, 0) ((mem_domainAPosX_iff (1, t, 0)).mpr one_pos)).continuousAt.tendsto
      have hp_lim : Tendsto (fun _ : ℕ ↦ c₁ * Real.exp (a * t) + c₂) atTop
          (𝓝 (X.eta (1, t, 0))) := by
        have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ), t, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (1, t, 0)) :=
          tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta ((1 : ℝ), t, ((n : ℝ) + 1)⁻¹)) =
            fun _ ↦ c₁ * Real.exp (a * t) + c₂ := by
          ext n
          simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using
            hp2 ((mem_domainAPos_iff ((1 : ℝ), t, ((n : ℝ) + 1)⁻¹)).mpr
              ⟨one_pos, by positivity⟩)
        change Tendsto (fun n : ℕ ↦ X.eta ((1 : ℝ), t, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rwa [heq] at hc
      have hn_lim : Tendsto (fun _ : ℕ ↦ d₁ * Real.exp (a * t) + d₂) atTop
          (𝓝 (X.eta (1, t, 0))) := by
        have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ), t, -(((n : ℝ) + 1)⁻¹))) atTop (𝓝 (1, t, 0)) :=
          tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_neg_inv_nat_add_one)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta ((1 : ℝ), t, -(((n : ℝ) + 1)⁻¹))) =
            fun _ ↦ d₁ * Real.exp (a * t) + d₂ := by
          ext n
          have hmem : ((1 : ℝ), t, -(((n : ℝ) + 1)⁻¹)) ∈ domainANeg :=
            (mem_domainANeg_iff _).mpr ⟨one_pos, neg_lt_zero.mpr (by positivity)⟩
          simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using hn2 hmem
        change Tendsto (fun n : ℕ ↦ X.eta ((1 : ℝ), t, -(((n : ℝ) + 1)⁻¹))) atTop _ at hc
        rwa [heq] at hc
      have hp_eq := tendsto_nhds_unique tendsto_const_nhds hp_lim
      have hn_eq := tendsto_nhds_unique tendsto_const_nhds hn_lim
      exact hp_eq.trans hn_eq.symm
    have h0 := hη_match 0
    have h1 := hη_match (1 / a)
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have ha1 : a * (1 / a) = 1 := mul_div_cancel₀ 1 ha
    rw [ha1] at h1
    have hd1 : d₁ = c₁ := by
      have hexp_ne : Real.exp 1 - 1 ≠ 0 := by
        have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
        linarith
      have hmul : (c₁ - d₁) * (Real.exp 1 - 1) = 0 := by linarith
      have heq := (mul_eq_zero.mp hmul).resolve_right hexp_ne
      linarith
    have hd2 : d₂ = c₂ := by linarith
    refine ⟨c₁, c₂, c₃, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hpx : 0 < p.1 := (mem_domainAPosX_iff _).mp hp
      rcases lt_trichotomy p.2.2 0 with hu | hu | hu
      · have h := hn1 ((mem_domainANeg_iff _).mpr ⟨hpx, hu⟩)
        simpa [hd3, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using h
      · have hlim := (hxi p hp).continuousAt.tendsto
        have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
          have : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hu]
          rw [← this]
          exact tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.xi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) = fun _ ↦ c₃ * p.1 := by
          ext n
          simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using
            hp1 ((mem_domainAPos_iff (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)).mpr ⟨hpx, by positivity⟩)
        change Tendsto (fun n : ℕ ↦ X.xi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc
        simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using
          (tendsto_nhds_unique hc tendsto_const_nhds)
      · exact hp1 ((mem_domainAPos_iff _).mpr ⟨hpx, hu⟩)
    · have hpx : 0 < p.1 := (mem_domainAPosX_iff _).mp hp
      rcases lt_trichotomy p.2.2 0 with hu | hu | hu
      · have h := hn2 ((mem_domainANeg_iff _).mpr ⟨hpx, hu⟩)
        simpa [hd1, hd2, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using h
      · have hlim := (heta p hp).continuousAt.tendsto
        have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
          have : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hu]
          rw [← this]
          exact tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) =
            fun _ ↦ c₁ * Real.exp (a * p.2.1) + c₂ := by
          ext n
          simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using
            hp2 ((mem_domainAPos_iff (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)).mpr ⟨hpx, by positivity⟩)
        change Tendsto (fun n : ℕ ↦ X.eta (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc
        simpa [caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using
          (tendsto_nhds_unique hc tendsto_const_nhds)
      · exact hp2 ((mem_domainAPos_iff _).mpr ⟨hpx, hu⟩)
    · have hpx : 0 < p.1 := (mem_domainAPosX_iff _).mp hp
      rcases lt_trichotomy p.2.2 0 with hu | hu | hu
      · have h := hn3 ((mem_domainANeg_iff _).mpr ⟨hpx, hu⟩)
        simpa [hd1, hd3, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def] using h
      · have hlim := (hphi p hp).continuousAt.tendsto
        have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
          have : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hu]
          rw [← this]
          exact tendsto_const_nhds.prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.phi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) =
            fun n : ℕ ↦ (c₁ * (a * Real.exp (a * p.2.1)) - c₃) * ((n : ℝ) + 1)⁻¹ := by
          ext n
          have h :=
            hp3 ((mem_domainAPos_iff (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)).mpr ⟨hpx, by positivity⟩)
          simp only [PointVectorField2D.add_phi, PointVectorField2D.smul_phi,
            caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def, PointVectorField2D.sub_phi,
            PointVectorField2D.scaleX_phi, PointVectorField2D.scaleU_phi,
            PointVectorField2D.transT_phi, mul_zero, add_zero, zero_sub] at h
          rw [h]; ring
        have hrhs : Tendsto
            (fun n : ℕ ↦ (c₁ * (a * Real.exp (a * p.2.1)) - c₃) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_nat_add_one_pos.const_mul
            (c₁ * (a * Real.exp (a * p.2.1)) - c₃)
        change Tendsto (fun n : ℕ ↦ X.phi (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc
        have h0 := tendsto_nhds_unique hc hrhs
        simp [hu, caseAX1Repaired_def, caseAX2_def, caseAX3Repaired_def, h0]
      · exact hp3 ((mem_domainAPos_iff _).mpr ⟨hpx, hu⟩)
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainA (h1.mono domainA_subset_domainAPosX)
      (h2.mono domainA_subset_domainAPosX) (h3.mono domainA_subset_domainAPosX)
      (isSymmetry_caseA_comb_of_b_eq_zero a c₁ c₂ c₃)

/-- Coefficient uniqueness on `domainAPos` (`a ≠ 0`): if
`c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired` vanishes on `domainAPos`, then
`c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0`. -/
theorem caseA_comb_unique_on {a c₁ c₂ c₃ : ℝ} (ha : a ≠ 0)
    (hxi : Set.EqOn (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi 0
      domainAPos)
    (heta : Set.EqOn (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta 0
      domainAPos) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hx := hxi ((mem_domainAPos_iff ((1 : ℝ), (0 : ℝ), (1 : ℝ))).mpr ⟨one_pos, one_pos⟩)
  have ht0 := heta ((mem_domainAPos_iff ((1 : ℝ), (0 : ℝ), (1 : ℝ))).mpr ⟨one_pos, one_pos⟩)
  have ht1 := heta ((mem_domainAPos_iff ((1 : ℝ), (1 / a), (1 : ℝ))).mpr ⟨one_pos, one_pos⟩)
  simp only [Pi.zero_apply, PointVectorField2D.add_xi, PointVectorField2D.smul_xi,
    PointVectorField2D.add_eta, PointVectorField2D.smul_eta, caseAX1Repaired_def, caseAX2_def,
    caseAX3Repaired_def, PointVectorField2D.transT_xi, PointVectorField2D.transT_eta,
    PointVectorField2D.scaleX_xi, PointVectorField2D.scaleX_eta,
    PointVectorField2D.scaleU_xi, PointVectorField2D.scaleU_eta,
    PointVectorField2D.sub_xi, PointVectorField2D.sub_eta, mul_zero, zero_add, sub_zero,
    mul_one, Real.exp_zero] at hx ht0 ht1
  have ha1 : a * (1 / a) = 1 := mul_div_cancel₀ 1 ha
  rw [ha1] at ht1
  have hexp_ne : Real.exp 1 - 1 ≠ 0 := by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  have hc1_mul : c₁ * (Real.exp 1 - 1) = 0 := by linarith
  have hc1 : c₁ = 0 := (mul_eq_zero.mp hc1_mul).resolve_right hexp_ne
  exact ⟨hc1, by linarith, hx⟩

/-- Coefficient uniqueness on `domainAPos` (`a = 0`): if
`c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired` vanishes on `domainAPos`, then
`c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0`. -/
theorem caseA_comb_a0_unique_on {c₁ c₂ c₃ : ℝ}
    (hxi : Set.EqOn (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).xi 0 domainAPos)
    (heta : Set.EqOn (c₁ • caseAX1A0 + c₂ • caseAX2 + c₃ • caseAX3Repaired).eta 0 domainAPos) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hx := hxi ((mem_domainAPos_iff ((1 : ℝ), (0 : ℝ), (1 : ℝ))).mpr ⟨one_pos, one_pos⟩)
  have ht0 := heta ((mem_domainAPos_iff ((1 : ℝ), (0 : ℝ), (1 : ℝ))).mpr ⟨one_pos, one_pos⟩)
  have ht1 := heta ((mem_domainAPos_iff ((1 : ℝ), (1 : ℝ), (1 : ℝ))).mpr ⟨one_pos, one_pos⟩)
  simp only [Pi.zero_apply, PointVectorField2D.add_xi, PointVectorField2D.smul_xi,
    PointVectorField2D.add_eta, PointVectorField2D.smul_eta, caseAX1A0_def, caseAX2_def,
    caseAX3Repaired_def, PointVectorField2D.transT_xi, PointVectorField2D.transT_eta,
    PointVectorField2D.scaleT_xi, PointVectorField2D.scaleT_eta,
    PointVectorField2D.scaleX_xi, PointVectorField2D.scaleX_eta,
    PointVectorField2D.scaleU_xi, PointVectorField2D.scaleU_eta,
    PointVectorField2D.sub_xi, PointVectorField2D.sub_eta, mul_zero, zero_add, sub_zero,
    mul_one, add_zero] at hx ht0 ht1
  exact ⟨by linarith, by linarith, hx⟩

end Papers.arxiv_1007_1113
