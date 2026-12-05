module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aaron Bailey, "Sampling and
   Recovery of Multidimensional Bandlimited Functions via Frames", arXiv:1009.2043,
   https://arxiv.org/abs/1009.2043. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2043.Section3a
public import Papers.arxiv_1009_2043.Section5a

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Basic.Denumerable

/-!
# Section 5 (Part 2): Truncated Oversampling and Non-Oversampling Theorems

Formalizes Theorems 5.1 and 5.2 (`\label{main2}`, `\label{truncatedequation}`, `\label{main3}`,
lines 524–550 and 669–697) of Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional
Bandlimited Functions via Frames*, `arXiv:1009.2043`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1009.2043».schwartzTranslatePW`,
* `Papers.«arxiv-1009.2043».rieszBasis_truncated_oversampling`,
* `Papers.«arxiv-1009.2043».rieszBasis_truncated_oversampling_normalized`,
* `Papers.«arxiv-1009.2043».not_tendsto_rieszBasis_truncated_oversampling_literal_prefactor`,
* `Papers.«arxiv-1009.2043».rieszBasis_truncated_nonoversampling`.

## Formalization Notes

* Section 5, Theorem 5.1 (`\label{main2}`, equation `(16)` `\label{truncatedequation}`, lines
  525–528 of `arXiv:1009.2043v1`) rescales `f_k(ξ) = (2π)^{-d/2} e^{i ⟪ξ, t_k⟫}`, which multiplies
  the dual-frame Gram entries by `(2π)^d` relative to Theorem 3.1; thus either the prefactor is
  `(2πλ)^{-d}` (`rieszBasis_truncated_oversampling`) or `g` satisfies `(2π)^d F⁻¹(g) = 1` on
  `[-π, π]^d` (`rieszBasis_truncated_oversampling_normalized`), with the literal `λ^{-d}` +
  `F⁻¹(g) = 1` combination refuted at `d = 1` in
  `not_tendsto_rieszBasis_truncated_oversampling_literal_prefactor`.
* Section 5, Theorem 5.2 (`\label{main3}`, equation `(17)`, line 547 of `arXiv:1009.2043v1`) omits
  the `π` factor inside `SINC(π(t - t_k))`; formalized with `sincShiftPW (t_k k)`
  (`baileySINC (π • (t - t_k))`) in `rieszBasis_truncated_nonoversampling`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal FourierTransform
  InnerProductSpace Matrix Pointwise RealInnerProductSpace SchwartzMap lp

namespace Papers.arxiv_1009_2043

/-! ### 3. Truncated Oversampling & Non-Oversampling Theorems (Theorems 5.1–5.2) -/

section TruncatedSampling

variable {d : ℕ}

private lemma integrable_baileyFourierInv_schwartz
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    Integrable (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)) volume := by
  let fg : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := SchwartzMap.fourierTransformCLM ℂ g
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 2) *
    (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)
  have heq : baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦
      c • fg (-(((2 * Real.pi)⁻¹ : ℝ) • x)) := by
    ext x
    have heq_f : baileyFourierInv (g : _) x =
        ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) • baileyFourier (g : _) (-x) := by
      rw [baileyFourierInv_apply, baileyFourier_apply]
      congr 1
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [inner_neg_left]
    rw [heq_f, baileyFourier_eq_smul_bochnerFourier, bochnerFourier_eq_smul_fourier,
      smul_smul, smul_smul, smul_neg]
    rfl
  rw [heq]
  have hpi_inv : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (by positivity)
  exact Integrable.smul c ((fg.integrable.comp_neg).comp_smul hpi_inv)

private lemma baileyFourier_baileyFourierInv_schwartz
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    baileyFourier (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)) x = g x := by
  have hinv_int := integrable_baileyFourierInv_schwartz g
  have hinv_mem : MemLp (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)) 2 volume :=
    (Lp.memLp ((baileyFourierEquiv d).symm (g.memLp 2 |>.toLp (g : _)))).ae_eq
      (coeFn_baileyFourierEquiv_symm_toLp g.integrable (g.memLp 2))
  have hae1 := coeFn_baileyFourierEquiv_toLp hinv_int hinv_mem
  have hlp_eq : hinv_mem.toLp (baileyFourierInv (g : _)) =
      (baileyFourierEquiv d).symm (g.memLp 2 |>.toLp (g : _)) :=
    Lp.ext ((hinv_mem.coeFn_toLp).trans
      (coeFn_baileyFourierEquiv_symm_toLp g.integrable (g.memLp 2)).symm)
  rw [hlp_eq, (baileyFourierEquiv d).apply_symm_apply] at hae1
  have hae2 : baileyFourier (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)) =ᵐ[volume]
      ⇑g :=
    hae1.symm.trans ((g.memLp 2).coeFn_toLp)
  exact congrFun ((continuous_baileyFourier hinv_int).ae_eq_iff_eq volume g.continuous |>.mp hae2) x

/-- Bandlimited translate `t ↦ g (t - a)` of a Schwartz function `g` with `baileyFourierInv g = 0`
off `E`, packaged as an element of `PaleyWienerSpace E`. -/
def schwartzTranslatePW {E : Set (EuclideanSpace ℝ (Fin d))}
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_supp : ∀ ξ ∉ E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0)
    (a : EuclideanSpace ℝ (Fin d)) : PaleyWienerSpace E where
  toLp := ((g.memLp 2).comp_measurePreserving (measurePreserving_sub_right volume a)).toLp
    fun t ↦ g (t - a)
  isPaleyWiener := by
    rw [isPaleyWienerOnLp_iff]
    let ga : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ g (t - a)
    have hga_int : Integrable ga volume := g.integrable.comp_sub_right a
    have hga_mem : MemLp ga 2 volume :=
      (g.memLp 2).comp_measurePreserving (measurePreserving_sub_right volume a)
    have hcoe := coeFn_baileyFourierEquiv_symm_toLp hga_int hga_mem
    filter_upwards [hcoe] with ξ hξ hnot
    rw [hξ, baileyFourierInv_apply,
      ← (measurePreserving_add_right volume a).integral_comp
        (Homeomorph.addRight a).measurableEmbedding]
    have hint0 : ∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪ξ, t + a⟫_ℝ : ℂ) * Complex.I) * ga (t + a) = 0 := by
      have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp ((⟪ξ, t + a⟫_ℝ : ℂ) * Complex.I) * ga (t + a)) =
          fun t ↦ Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) *
            (Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * g t) := by
        ext t
        dsimp only [ga]
        rw [add_sub_cancel_right, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add,
          real_inner_comm ξ a]
        ring
      rw [heq, integral_const_mul]
      have hinv := hg_supp ξ hnot
      rw [baileyFourierInv_apply, Complex.real_smul] at hinv
      have hne : (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [mul_eq_zero.mp hinv |>.resolve_left hne, mul_zero]
    rw [hint0, smul_zero]

@[simp, grind =]
theorem schwartzTranslatePW_eval {E : Set (EuclideanSpace ℝ (Fin d))}
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_supp : ∀ ξ ∉ E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0)
    (a t : EuclideanSpace ℝ (Fin d)) :
    (schwartzTranslatePW g hg_supp a).eval t = g (t - a) := by
  let ga : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ g (x - a)
  have hga_int : Integrable ga volume := g.integrable.comp_sub_right a
  have hga_mem : MemLp ga 2 volume :=
    (g.memLp 2).comp_measurePreserving (measurePreserving_sub_right volume a)
  have hinv_ga : ∀ ξ : EuclideanSpace ℝ (Fin d),
      baileyFourierInv ga ξ =
        Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) * baileyFourierInv (g : _) ξ := by
    intro ξ
    rw [baileyFourierInv_apply, baileyFourierInv_apply,
      ← (measurePreserving_add_right volume a).integral_comp
        (Homeomorph.addRight a).measurableEmbedding,
      Complex.real_smul, Complex.real_smul]
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪ξ, x + a⟫_ℝ : ℂ) * Complex.I) * ga (x + a)) =
        fun x ↦ Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) *
          (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * g x) := by
      ext x
      dsimp only [ga]
      rw [add_sub_cancel_right, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add,
        real_inner_comm ξ a]
      ring
    rw [heq, integral_const_mul]
    ring
  rw [PaleyWienerSpace.eval_def, baileyFourier_apply,
    ← baileyFourier_baileyFourierInv_schwartz g (t - a), baileyFourier_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_baileyFourierEquiv_symm_toLp hga_int hga_mem] with ξ hξ
  dsimp only [schwartzTranslatePW]
  rw [hξ, hinv_ga ξ, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_sub_left, Complex.ofReal_sub]
  ring

private lemma truncRieszFrameInvOp_apply_coord (t_k : ℕ → EuclideanSpace ℝ (Fin d))
    (y : lp (fun _ : ℕ ↦ ℂ) 2) (l m : ℕ) :
    (truncRieszFrameInvOp t_k l y) m =
      if hm : m < l then
        ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) ⟨m, hm⟩
      else y m :=
  truncRieszFrameInvOp_apply t_k y l m

private def tailEll2 : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => 1
  | n + 1 => 1 - stdEll2Basis.finiteProjection n

private lemma tendsto_tailEll2_apply (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun l : ℕ ↦ tailEll2 l y) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim := (tendsto_const_nhds (x := y)).sub (stdEll2Basis.tendsto_finiteProjection y)
  rw [sub_self] at hlim
  exact hlim

private lemma tendsto_truncRieszFrameInvOp_clm_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (Φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] X) (v : ℕ → X)
    (hΦ_single : ∀ k : ℕ, Φ (lp.single 2 k (1 : ℂ)) = v k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    {B_op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (ht_B : Tendsto (fun l : ℕ ↦ truncRieszFrameInvOp t_k l) atTop (𝓝 B_op))
    (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun l : ℕ ↦
        ∑ k : Fin l, ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1) k) • v k.1)
      atTop (𝓝 (Φ (B_op y))) := by
  have hvec_eq : ∀ l : ℕ,
      truncRieszFrameInvOp t_k l y - tailEll2 l y =
        ∑ k : Fin l, lp.single 2 k.1
          (((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k) := by
    intro l
    ext m
    rw [lp.coeFn_sub, Pi.sub_apply, truncRieszFrameInvOp_apply_coord]
    have htail_m : (tailEll2 l y) m = if m < l then 0 else y m := by
      cases l with
      | zero => simp [tailEll2]
      | succ n =>
          simp only [tailEll2, sub_apply, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply]
          have hr : (stdEll2Basis.finiteProjection n y) m = if m < n + 1 then y m else 0 :=
            stdEll2Basis.repr_finiteProjection n y m
          rw [hr]
          split_ifs <;> ring
    have hsum_m : ∀ s : Finset (Fin l),
        ((∑ k ∈ s, lp.single 2 k.1
          (((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k) :
            lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) m =
          ∑ k ∈ s, if k.1 = m then
            ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s' hk ih =>
          rw [Finset.sum_insert hk, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
            Finset.sum_insert hk, ih]
          simp only [eq_comm]
    rw [htail_m, hsum_m Finset.univ]
    by_cases hm : m < l
    · simp only [hm, ↓reduceDIte, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hkm
        have hne : k.1 ≠ m := fun h ↦ hkm (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp only [hm, ↓reduceDIte, ↓reduceIte, sub_self]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hne : k.1 ≠ m := fun h ↦ hm (h ▸ k.2)
      simp [hne]
  have hΦ_eq : ∀ l : ℕ,
      Φ (truncRieszFrameInvOp t_k l y - tailEll2 l y) =
        ∑ k : Fin l, ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1) k) • v k.1 := by
    intro l
    rw [hvec_eq l, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs : lp.single (E := fun _ : ℕ ↦ ℂ) 2 k.1
        (((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k) =
        (((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k) •
          lp.single 2 k.1 (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, hΦ_single k.1]
  have hlim_arg : Tendsto (fun l : ℕ ↦ truncRieszFrameInvOp t_k l y - tailEll2 l y) atTop
      (𝓝 (B_op y)) := by
    have hBy : Tendsto (fun l : ℕ ↦ truncRieszFrameInvOp t_k l y) atTop (𝓝 (B_op y)) :=
      ((ContinuousLinearMap.apply ℂ _ y).continuous.tendsto B_op).comp ht_B
    have h1 := hBy.sub (tendsto_tailEll2_apply y)
    rwa [sub_zero] at h1
  exact ((Φ.continuous.tendsto (B_op y)).comp hlim_arg).congr hΦ_eq

private lemma adjoint_comp_synthesis_eq_inv_rieszFrameInvOp {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B) :
    let L_op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)) :=
      (1 - perturbationDiffOp hn t_k) ∘L
        (baileyLatticeHilbertBasis hn).repr.symm.toLinearIsometry.toContinuousLinearMap
    L_op.adjoint ∘L L_op = Ring.inverse (rieszFrameInvOp hn t_k) := by
  intro L_op
  obtain ⟨_, hB_unit, _, _, _, _, _⟩ := rieszBasis_frameInvOp_properties hn hlim hrb
  let φ := (baileyLatticeHilbertBasis hn).repr
  have hB_inv : Ring.inverse (rieszFrameInvOp hn t_k) =
      (1 - lieConjCLM φ (perturbationDiffOp hn t_k)).adjoint *
        (1 - lieConjCLM φ (perturbationDiffOp hn t_k)) := by
    rw [rieszFrameInvOp_def]
    exact Ring.inverse_inverse (isUnit_ringInverse.mp hB_unit)
  rw [hB_inv]
  ext1 y
  refine ext_inner_left ℂ fun x ↦ ?_
  conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  conv_rhs =>
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hLx : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2,
      L_op z = φ.symm ((1 - lieConjCLM φ (perturbationDiffOp hn t_k)) z) := by
    intro z
    dsimp only [L_op]
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, sub_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sub_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      lieConjCLM_apply, map_sub, φ.symm_apply_apply]
  rw [hLx x, hLx y, φ.symm.inner_map_map]

private lemma rieszFrameInvOp_left_inverse_synthesis {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B)
    (u : Lp ℂ 2 (volume.restrict (piCube d))) :
    let L_op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)) :=
      (1 - perturbationDiffOp hn t_k) ∘L
        (baileyLatticeHilbertBasis hn).repr.symm.toLinearIsometry.toContinuousLinearMap
    L_op (rieszFrameInvOp hn t_k (L_op.adjoint u)) = u := by
  intro L_op
  obtain ⟨h1T_unit, hB_unit, _, _, _, _, _⟩ := rieszBasis_frameInvOp_properties hn hlim hrb
  have hL_adj_L : L_op.adjoint ∘L L_op = Ring.inverse (rieszFrameInvOp hn t_k) :=
    adjoint_comp_synthesis_eq_inv_rieszFrameInvOp hn hlim hrb
  obtain ⟨w1T, hw1T⟩ := h1T_unit
  have hsurj : Function.Surjective L_op := by
    intro v
    refine ⟨(baileyLatticeHilbertBasis hn).repr (w1T.inv v), ?_⟩
    dsimp only [L_op]
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      (baileyLatticeHilbertBasis hn).repr.symm_apply_apply, ← hw1T]
    exact DFunLike.congr_fun w1T.val_inv v
  obtain ⟨c, rfl⟩ := hsurj u
  have hstep : rieszFrameInvOp hn t_k (L_op.adjoint (L_op c)) = c := by
    have h1 : L_op.adjoint (L_op c) = (L_op.adjoint ∘L L_op) c := rfl
    rw [h1, hL_adj_L, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Ring.mul_inverse_cancel _ hB_unit, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  exact congrArg L_op hstep

/-- **Theorem 5.2** (`\label{main3}`, with `π` factor corrected): under `Bijective n_k`,
`‖t_k k - n_k k‖_∞ → 0`, and `(f_k)` being a Riesz basis of `L²([-π, π]^d)`, for every
`f : PaleyWienerSpace (piCube d)`, the finite-section sums
`∑ k : Fin l, ((G_l⁻¹).mulVec (fun j : Fin l ↦ f (t_k j.1)) k) • sincShiftPW (t_k k.1)`
converge to `f` in `PaleyWienerSpace (piCube d)`, in `L²(ℝ^d)`, and uniformly on `ℝ^d`. -/
theorem rieszBasis_truncated_nonoversampling {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B)
    (f : PaleyWienerSpace (piCube d)) :
    let s_l : ℕ → PaleyWienerSpace (piCube d) := fun l ↦
      ∑ k : Fin l,
        ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (t_k j.1)) k) •
          sincShiftPW (t_k k.1)
    Tendsto s_l atTop (𝓝 f) ∧
      Tendsto (fun l : ℕ ↦ (s_l l).toLp) atTop (𝓝 f.toLp) ∧
      TendstoUniformly (fun l : ℕ ↦ (s_l l).eval) f.eval atTop := by
  intro s_l
  let E := piCube d
  let hE : MeasurableSet E := measurableSet_piCube d
  let L_op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict E) :=
    (1 - perturbationDiffOp hn t_k) ∘L
      (baileyLatticeHilbertBasis hn).repr.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨L, hL₀, hL⟩ := exists_bound_of_tendsto_zero (fun _ ↦ norm_nonneg _) hlim
  have hL_single : ∀ k : ℕ, L_op (lp.single 2 k (1 : ℂ)) = baileyPerturbedExp t_k k := by
    intro k
    dsimp only [L_op]
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      (baileyLatticeHilbertBasis hn).repr_symm_single k, baileyLatticeHilbertBasis_apply hn k,
      sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      perturbationDiffOp_apply_basis hn hL₀ hL k, sub_sub_cancel]
  let Φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] PaleyWienerSpace E :=
    (baileyFourierRestrictEquiv E hE).toContinuousLinearMap ∘L L_op
  let c_pos : ℂ := (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  let c_neg : ℂ := (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  have hΦ_single : ∀ k : ℕ, Φ (lp.single 2 k (1 : ℂ)) = c_pos • sincShiftPW (t_k k) := by
    intro k
    dsimp only [Φ]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL_single k,
      baileyPerturbedExp_apply, map_smul, sincShiftPW_def,
      scalarKer_eq_baileyFourierRestrictEquiv hE (t_k k), smul_smul]
    dsimp only [c_pos]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (d : ℝ) / 2 + -(d : ℝ) = -(d : ℝ) / 2 by ring]
  let u_f : Lp ℂ 2 (volume.restrict E) := (baileyFourierRestrictEquiv E hE).symm f
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := L_op.adjoint u_f
  have hy_coord : ∀ k : ℕ, y k = c_neg * f (t_k k) := by
    intro k
    have hyk : y k = ⟪lp.single 2 k (1 : ℂ), L_op.adjoint u_f⟫_ℂ := by
      dsimp only [y]
      rw [lp.inner_single_left]
      simp
    rw [hyk, ContinuousLinearMap.adjoint_inner_right, hL_single k, baileyPerturbedExp_apply,
      inner_smul_left, Complex.conj_ofReal]
    congr 1
    have hf_eq : f = baileyFourierRestrictEquiv E hE u_f :=
      ((baileyFourierRestrictEquiv E hE).apply_symm_apply f).symm
    rw [← RKHS.inner_scalarKer_left (t_k k) f, scalarKer_eq_baileyFourierRestrictEquiv hE (t_k k)]
    conv_rhs => rw [hf_eq, inner_smul_left, inner_baileyFourierRestrictEquiv hE]
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
  have hΦ_By : Φ (rieszFrameInvOp hn t_k y) = f := by
    dsimp only [Φ, y]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      rieszFrameInvOp_left_inverse_synthesis hn hlim hrb u_f]
    exact (baileyFourierRestrictEquiv E hE).apply_symm_apply f
  have hprops := rieszBasis_frameInvOp_properties hn hlim hrb
  have hmaster := tendsto_truncRieszFrameInvOp_clm_apply Φ
    (fun k ↦ c_pos • sincShiftPW (t_k k)) hΦ_single hprops.2.2.2.2.2.2 y
  rw [hΦ_By] at hmaster
  have hsl_eq : ∀ l : ℕ,
      (∑ k : Fin l, ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1) k) •
        (c_pos • sincShiftPW (t_k k.1))) = s_l l := by
    intro l
    dsimp only [s_l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmulVec : ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k =
        c_neg * ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (t_k j.1))) k := by
      simp only [Matrix.mulVec, dotProduct, hy_coord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hc_prod : c_neg * c_pos = 1 := by
      dsimp only [c_neg, c_pos]
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    rw [hmulVec, smul_smul]
    congr 1
    calc c_neg * ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (t_k j.1))) k * c_pos
        = (c_neg * c_pos) * ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (t_k j.1))) k := by
            ring
      _ = ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (t_k j.1))) k := by
            rw [hc_prod, one_mul]
  have hconv_pw : Tendsto s_l atTop (𝓝 f) := hmaster.congr hsl_eq
  have hconv_lp : Tendsto (fun l : ℕ ↦ (s_l l).toLp) atTop (𝓝 f.toLp) :=
    ((PaleyWienerSpace.toLpLI E).continuous.tendsto f).comp hconv_pw
  have hE_ne : volume E ≠ ⊤ := PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  have hconv_unif : TendstoUniformly (fun l : ℕ ↦ (s_l l).eval) f.eval atTop :=
    PaleyWienerSpace.tendstoUniformly_of_tendsto hE_ne hconv_pw
  exact ⟨hconv_pw, hconv_lp, hconv_unif⟩

private lemma isCompact_smul_piCube (d : ℕ) (r : ℝ) : IsCompact (r • piCube d) :=
  (isCompact_piCube d).image (continuous_const_smul r)

private lemma measurableSet_smul_piCube (d : ℕ) (r : ℝ) : MeasurableSet (r • piCube d) :=
  (isCompact_smul_piCube d r).isClosed.measurableSet

private instance instIsFiniteMeasure_smul_piCube (d : ℕ) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (r • piCube d)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_smul_piCube d r).measure_lt_top⟩

private lemma piCube_subset_smul_piCube {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    piCube d ⊆ r • piCube d := by
  intro x hx
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne']
  intro j
  rw [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  obtain ⟨hlo, hhi⟩ := hx j
  have hinv_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  constructor
  · calc -Real.pi = 1 * (-Real.pi) := (one_mul _).symm
      _ ≤ r⁻¹ * (-Real.pi) := mul_le_mul_of_nonpos_right hinv_le (by linarith [Real.pi_pos])
      _ ≤ r⁻¹ * x j := mul_le_mul_of_nonneg_left hlo hinv_nonneg
  · calc r⁻¹ * x j ≤ r⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hhi hinv_nonneg
      _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right hinv_le Real.pi_pos.le
      _ = Real.pi := one_mul _

lemma smul_piCube_subset_smul_piCube {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) :
    r₁ • piCube d ⊆ r₂ • piCube d := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hr₂ : 0 < r₂ := hr₁.trans_le h
  have hratio : r₁ / r₂ ≤ 1 := (div_le_one hr₂).mpr h
  have hy' : (r₁ / r₂) • y ∈ piCube d := by
    intro j
    rw [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    obtain ⟨hlo, hhi⟩ := hy j
    have hr_nn : 0 ≤ r₁ / r₂ := div_nonneg hr₁.le hr₂.le
    constructor
    · calc -Real.pi = 1 * (-Real.pi) := (one_mul _).symm
        _ ≤ (r₁ / r₂) * (-Real.pi) := mul_le_mul_of_nonpos_right hratio (by linarith [Real.pi_pos])
        _ ≤ (r₁ / r₂) * y j := mul_le_mul_of_nonneg_left hlo hr_nn
    · calc (r₁ / r₂) * y j ≤ (r₁ / r₂) * Real.pi := mul_le_mul_of_nonneg_left hhi hr_nn
        _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right hratio Real.pi_pos.le
        _ = Real.pi := one_mul _
  refine ⟨(r₁ / r₂) • y, hy', ?_⟩
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ hr₂.ne']

private lemma eLpNorm_dilate_restrict_eq {r : ℝ} (hr : 0 < r)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hmem_iff : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ∈ E₂ ↔ r⁻¹ • ξ ∈ E₁)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : AEStronglyMeasurable f (volume.restrict E₁)) :
    eLpNorm (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((r ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) * f (r⁻¹ • ξ)) 2 (volume.restrict E₂) =
      eLpNorm f 2 (volume.restrict E₁) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hind_aesm : AEStronglyMeasurable (E₁.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hE₁).mpr hf
  have hind_eq : E₂.indicator (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((r ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) * f (r⁻¹ • ξ)) =
      fun ξ ↦ (|r⁻¹| ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) : ℝ) •
        (E₁.indicator f) (r⁻¹ • ξ) := by
    ext ξ
    rw [hfin, abs_inv, abs_of_pos hr, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_div,
      Complex.real_smul]
    by_cases hξ : ξ ∈ E₂
    · have hξ₁ : r⁻¹ • ξ ∈ E₁ := (hmem_iff ξ).mp hξ
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ₁]
    · have hξ₁ : r⁻¹ • ξ ∉ E₁ := fun hm ↦ hξ ((hmem_iff ξ).mpr hm)
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ₁, mul_zero]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hE₂.nullMeasurableSet, hind_eq,
    eLpNorm_unitaryDilate_two hind_aesm (inv_ne_zero hr.ne'),
    eLpNorm_indicator_eq_eLpNorm_restrict hE₁.nullMeasurableSet]

private lemma memLp_dilate_piCube {r : ℝ} (hr : 0 < r)
    (u : Lp ℂ 2 (volume.restrict (piCube d))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((r ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) * (u : _) (r⁻¹ • ξ)) 2
      (volume.restrict (r • piCube d)) := by
  have hmem_iff : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ∈ r • piCube d ↔ r⁻¹ • ξ ∈ piCube d :=
    fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ
  rw [memLp_iff, eLpNorm_dilate_restrict_eq hr (measurableSet_piCube d)
    (measurableSet_smul_piCube d r) hmem_iff (u : _) (Lp.aestronglyMeasurable u)]
  exact Lp.eLpNorm_lt_top u

private lemma norm_dilate_piCube {r : ℝ} (hr : 0 < r)
    (u : Lp ℂ 2 (volume.restrict (piCube d))) :
    ‖(memLp_dilate_piCube hr u).toLp _‖ = ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_dilate_restrict_eq hr (measurableSet_piCube d) (measurableSet_smul_piCube d r)
      (fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ)
      (u : _) (Lp.aestronglyMeasurable u)]

private lemma ae_restrict_comp_inv_smul {r : ℝ} (hr : 0 < r)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hmem_iff : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ∈ E₂ ↔ r⁻¹ • ξ ∈ E₁)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℂ} (h : f₁ =ᵐ[volume.restrict E₁] f₂) :
    (fun ξ ↦ f₁ (r⁻¹ • ξ)) =ᵐ[volume.restrict E₂] fun ξ ↦ f₂ (r⁻¹ • ξ) := by
  have hind : E₁.indicator f₁ =ᵐ[volume] E₁.indicator f₂ := by
    filter_upwards [(ae_restrict_iff' hE₁).mp h] with x hx
    by_cases hx₁ : x ∈ E₁
    · rw [Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₁, hx hx₁]
    · rw [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₁]
  have hcomp := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne')).ae_eq_comp hind
  filter_upwards [ae_restrict_of_ae hcomp, ae_restrict_mem hE₂] with ξ hξ hmem
  have hξ₁ : r⁻¹ • ξ ∈ E₁ := (hmem_iff ξ).mp hmem
  dsimp only [Function.comp_apply] at hξ
  rwa [Set.indicator_of_mem hξ₁, Set.indicator_of_mem hξ₁] at hξ

private def dilatePiCubeLI {r : ℝ} (hr : 0 < r) :
    Lp ℂ 2 (volume.restrict (piCube d)) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (r • piCube d)) where
  toFun u := (memLp_dilate_piCube hr u).toLp _
  map_add' u v := Lp.ext <| by
    have hae := ae_restrict_comp_inv_smul hr (measurableSet_piCube d)
      (measurableSet_smul_piCube d r)
      (fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ)
      (Lp.coeFn_add u v)
    filter_upwards [(memLp_dilate_piCube hr (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_dilate_piCube hr u).toLp _) ((memLp_dilate_piCube hr v).toLp _),
      (memLp_dilate_piCube hr u).coeFn_toLp, (memLp_dilate_piCube hr v).coeFn_toLp, hae]
      with ξ h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c u := Lp.ext <| by
    have hae := ae_restrict_comp_inv_smul hr (measurableSet_piCube d)
      (measurableSet_smul_piCube d r)
      (fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ)
      (Lp.coeFn_smul c u)
    filter_upwards [(memLp_dilate_piCube hr (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_dilate_piCube hr u).toLp _),
      (memLp_dilate_piCube hr u).coeFn_toLp, hae] with ξ h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
    rw [h1, h2, h3, h4]
    ring
  norm_map' u := norm_dilate_piCube hr u

private lemma dilatePiCubeLI_surjective {r : ℝ} (hr : 0 < r) :
    Function.Surjective (dilatePiCubeLI (d := d) hr) := by
  intro v
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr
  have hmem_fwd : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ piCube d ↔ (r⁻¹)⁻¹ • x ∈ r • piCube d := by
    intro x
    rw [inv_inv, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', inv_smul_smul₀ hr.ne']
  have hu_mem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      (((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * (v : _) (r • x)) 2
      (volume.restrict (piCube d)) := by
    rw [memLp_iff]
    have he := eLpNorm_dilate_restrict_eq hinv_pos (measurableSet_smul_piCube d r)
      (measurableSet_piCube d) hmem_fwd (v : _) (Lp.aestronglyMeasurable v)
    have hfun_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * (v : _) (r • x)) =
        fun x ↦ ((((r⁻¹) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) * (v : _) ((r⁻¹)⁻¹ • x) := by
      ext x
      rw [inv_inv, Real.inv_rpow hr.le, neg_div, Real.rpow_neg hr.le, inv_inv]
    rw [hfun_eq, he]
    exact Lp.eLpNorm_lt_top v
  refine ⟨hu_mem.toLp _, Lp.ext ?_⟩
  have hae1 := ae_restrict_comp_inv_smul hr (measurableSet_piCube d)
    (measurableSet_smul_piCube d r)
    (fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ)
    hu_mem.coeFn_toLp
  filter_upwards [(memLp_dilate_piCube hr (hu_mem.toLp _)).coeFn_toLp, hae1] with ξ h1 h2
  dsimp only [dilatePiCubeLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1]
  have h2' : (hu_mem.toLp _ : EuclideanSpace ℝ (Fin d) → ℂ) (r⁻¹ • ξ) =
      (((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * (v : _) (r • (r⁻¹ • ξ)) := h2
  rw [h2', smul_inv_smul₀ hr.ne', ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hr,
    show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]

private def dilatePiCubeLIE {r : ℝ} (hr : 0 < r) :
    Lp ℂ 2 (volume.restrict (piCube d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (r • piCube d)) :=
  LinearIsometryEquiv.ofSurjective (dilatePiCubeLI hr) (dilatePiCubeLI_surjective hr)

private lemma dilatePiCubeLIE_baileyPerturbedExp {r : ℝ} (hr : 0 < r)
    (t : EuclideanSpace ℝ (Fin d)) :
    dilatePiCubeLIE hr ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        expRestrictLp (piCube d) t) =
      (((2 * Real.pi * r) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        expRestrictLp (r • piCube d) (r⁻¹ • t) := by
  refine Lp.ext ?_
  have h1 := (memLp_dilate_piCube hr ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
    expRestrictLp (piCube d) t)).coeFn_toLp
  have h2 := ae_restrict_comp_inv_smul hr (measurableSet_piCube d)
    (measurableSet_smul_piCube d r)
    (fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ)
    (Lp.coeFn_smul (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) (expRestrictLp (piCube d) t))
  have h3 := ae_restrict_comp_inv_smul hr (measurableSet_piCube d)
    (measurableSet_smul_piCube d r)
    (fun ξ ↦ Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (piCube d) ξ)
    (coeFn_expRestrictLp (piCube d) t)
  have h4 := Lp.coeFn_smul (((2 * Real.pi * r) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
    (expRestrictLp (r • piCube d) (r⁻¹ • t))
  have h5 := coeFn_expRestrictLp (r • piCube d) (r⁻¹ • t)
  change (dilatePiCubeLI hr
    ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) t) :
    EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (r • piCube d)] _
  filter_upwards [h1, h2, h3, h4, h5] with ξ hx1 hx2 hx3 hx4 hx5
  dsimp only [dilatePiCubeLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4, Pi.smul_apply, smul_eq_mul, hx5,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.mul_rpow hr.le (by positivity),
    mul_comm r (2 * Real.pi)]
  congr 2
  rw [real_inner_smul_right, real_inner_smul_left]

private lemma memLp_mulBumpCLM (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (u : Lp ℂ 2 (volume.restrict E)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ * (u : _) ξ) 2
      (volume.restrict E) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)
  have hψ_cont : Continuous ψ := continuous_baileyFourierInv g.integrable
  let C : ℝ := (1 + (2 * Real.pi) ^ (-(d : ℝ))) * ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖
  have hψ_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ψ ξ‖ ≤ C := fun ξ ↦ by
    dsimp only [ψ, C]
    rw [baileyFourierInv_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle : ‖∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * g t‖ ≤
        ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc (2 * Real.pi) ^ (-(d : ℝ)) *
            ‖∫ t : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * g t‖
        ≤ (2 * Real.pi) ^ (-(d : ℝ)) * ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (1 + (2 * Real.pi) ^ (-(d : ℝ))) * ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine (Lp.memLp u).norm.const_mul C |>.mono'
    ((hψ_cont.aestronglyMeasurable).mul (Lp.aestronglyMeasurable u)) (.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hψ_bound ξ) (norm_nonneg _)

private def mulBumpCLM (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    Lp ℂ 2 (volume.restrict E) →L[ℂ] Lp ℂ 2 (volume.restrict E) :=
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)
  let C : ℝ := (1 + (2 * Real.pi) ^ (-(d : ℝ))) * ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hψ_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ψ ξ‖ ≤ C := fun ξ ↦ by
    dsimp only [ψ, C]
    rw [baileyFourierInv_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle : ‖∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * g t‖ ≤
        ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc (2 * Real.pi) ^ (-(d : ℝ)) *
            ‖∫ t : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * g t‖
        ≤ (2 * Real.pi) ^ (-(d : ℝ)) * ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (1 + (2 * Real.pi) ^ (-(d : ℝ))) * ∫ t : EuclideanSpace ℝ (Fin d), ‖(g : _) t‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_mulBumpCLM g E u).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_mulBumpCLM g E (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulBumpCLM g E u).toLp _) ((memLp_mulBumpCLM g E v).toLp _),
          (memLp_mulBumpCLM g E u).coeFn_toLp, (memLp_mulBumpCLM g E v).coeFn_toLp,
          Lp.coeFn_add u v] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun r u ↦ Lp.ext <| by
        filter_upwards [(memLp_mulBumpCLM g E (r • u)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_mulBumpCLM g E u).toLp _),
          (memLp_mulBumpCLM g E u).coeFn_toLp, Lp.coeFn_smul r u] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]
        ring }
    C
    fun u ↦ by
      change ‖(memLp_mulBumpCLM g E u).toLp _‖ ≤ C * ‖u‖
      have hae : ∀ᵐ ξ ∂volume.restrict E,
          ‖(⇑((memLp_mulBumpCLM g E u).toLp _) : _) ξ‖ ≤ ‖(⇑((C : ℂ) • u) : _) ξ‖ := by
        filter_upwards [(memLp_mulBumpCLM g E u).coeFn_toLp, Lp.coeFn_smul (C : ℂ) u]
          with ξ h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hψ_bound ξ) (norm_nonneg _)
      have he := eLpNorm_mono_ae (p := 2)
        (Lp.aestronglyMeasurable ((memLp_mulBumpCLM g E u).toLp _)) hae
      have hle : ‖(memLp_mulBumpCLM g E u).toLp _‖ ≤ ‖(C : ℂ) • u‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at hle
      exact hle

private lemma coeFn_mulBumpCLM (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (u : Lp ℂ 2 (volume.restrict E)) :
    (⇑(mulBumpCLM g E u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict E]
      fun ξ ↦ baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ * (u : _) ξ :=
  (memLp_mulBumpCLM g E u).coeFn_toLp

private lemma mulBump_expRestrictLp_eq_schwartzTranslatePW
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [IsFiniteMeasure (volume.restrict E)]
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_supp : ∀ ξ ∉ E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0)
    (a : EuclideanSpace ℝ (Fin d)) :
    baileyFourierRestrictEquiv E hE (mulBumpCLM g E (expRestrictLp E a)) =
      schwartzTranslatePW g hg_supp a := by
  ext1
  change baileyFourierEquiv d (pwExtendByZeroLI E hE (mulBumpCLM g E (expRestrictLp E a))) =
    (schwartzTranslatePW g hg_supp a).toLp
  apply (baileyFourierEquiv d).symm.injective
  rw [(baileyFourierEquiv d).symm_apply_apply]
  refine Lp.ext ?_
  let ga : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ g (t - a)
  have hga_int : Integrable ga volume := g.integrable.comp_sub_right a
  have hga_mem : MemLp ga 2 volume :=
    (g.memLp 2).comp_measurePreserving (measurePreserving_sub_right volume a)
  have hinv_ga : ∀ ξ : EuclideanSpace ℝ (Fin d),
      baileyFourierInv ga ξ =
        Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) * baileyFourierInv (g : _) ξ := by
    intro ξ
    rw [baileyFourierInv_apply, baileyFourierInv_apply,
      ← (measurePreserving_add_right volume a).integral_comp
        (Homeomorph.addRight a).measurableEmbedding,
      Complex.real_smul, Complex.real_smul]
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪ξ, x + a⟫_ℝ : ℂ) * Complex.I) * ga (x + a)) =
        fun x ↦ Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) *
          (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * g x) := by
      ext x
      dsimp only [ga]
      rw [add_sub_cancel_right, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add,
        real_inner_comm ξ a]
      ring
    rw [heq, integral_const_mul]
    ring
  have hae1 := coeFn_pwExtendByZeroLI hE (mulBumpCLM g E (expRestrictLp E a))
  have hae2 := (ae_restrict_iff' hE).mp (coeFn_mulBumpCLM g E (expRestrictLp E a))
  have hae3 := (ae_restrict_iff' hE).mp (coeFn_expRestrictLp E a)
  have hae4 := coeFn_baileyFourierEquiv_symm_toLp hga_int hga_mem
  filter_upwards [hae1, hae2, hae3, hae4] with ξ hx1 hx2 hx3 hx4
  rw [hx1]
  dsimp only [schwartzTranslatePW]
  rw [hx4, hinv_ga ξ]
  by_cases hmem : ξ ∈ E
  · rw [Set.indicator_of_mem hmem, hx2 hmem, hx3 hmem, mul_comm]
  · rw [Set.indicator_of_notMem hmem, hg_supp ξ hmem, mul_zero]

private lemma inner_expRestrictLp_smul_piCube_eq_eval {lam : ℝ} (hlam_gt1 : 1 < lam)
    (f : PaleyWienerSpace (piCube d)) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪expRestrictLp (lam • piCube d) z,
      pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp)⟫_ℂ = f z := by
  have hE_lam : MeasurableSet (lam • piCube d) := measurableSet_smul_piCube d lam
  have hf_eval : f z = ∫ ξ in lam • piCube d, Complex.exp (-((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) *
      (pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    rw [PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.eval_def, baileyFourier_apply,
      ← integral_indicator hE_lam]
    refine integral_congr_ae ?_
    have hres := (ae_restrict_iff' hE_lam).mp
      (coeFn_pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp))
    filter_upwards [hres, f.isPaleyWiener] with ξ hx1 hx2
    by_cases hmem : ξ ∈ lam • piCube d
    · rw [Set.indicator_of_mem hmem, hx1 hmem]
    · rw [Set.indicator_of_notMem hmem,
        hx2 fun hE_mem ↦ hmem (piCube_subset_smul_piCube hlam_gt1.le hE_mem), mul_zero]
  rw [hf_eval, L2.inner_def]
  refine setIntegral_congr_ae hE_lam ?_
  filter_upwards [(ae_restrict_iff' hE_lam).mp (coeFn_expRestrictLp (lam • piCube d) z)]
    with ξ hξ hmem
  rw [hξ hmem, RCLike.inner_apply, mul_comm, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma extend_restrict_smul_piCube {lam : ℝ} (hlam_gt1 : 1 < lam)
    (f : PaleyWienerSpace (piCube d)) :
    pwExtendByZeroLI (lam • piCube d) (measurableSet_smul_piCube d lam)
      (pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp)) =
      (baileyFourierEquiv d).symm f.toLp := by
  have hE_lam : MeasurableSet (lam • piCube d) := measurableSet_smul_piCube d lam
  let u_f := pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp)
  refine Lp.ext ?_
  have hres := (ae_restrict_iff' hE_lam).mp (coeFn_pwRestrictCLM (lam • piCube d)
    ((baileyFourierEquiv d).symm f.toLp))
  filter_upwards [coeFn_pwExtendByZeroLI hE_lam u_f, hres, f.isPaleyWiener]
    with ξ hx1 hx2 hx3
  rw [hx1]
  by_cases hmem : ξ ∈ lam • piCube d
  · rw [Set.indicator_of_mem hmem, hx2 hmem]
  · rw [Set.indicator_of_notMem hmem]
    exact (hx3 fun hE_mem ↦ hmem (piCube_subset_smul_piCube hlam_gt1.le hE_mem)).symm

private lemma mulBumpCLM_restrict_smul_piCube {lam : ℝ}
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_one : ∀ ξ ∈ piCube d, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1)
    (f : PaleyWienerSpace (piCube d)) :
    mulBumpCLM g (lam • piCube d)
      (pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp)) =
      pwRestrictCLM (lam • piCube d) ((baileyFourierEquiv d).symm f.toLp) := by
  let E_lam := lam • piCube d
  let u_f := pwRestrictCLM E_lam ((baileyFourierEquiv d).symm f.toLp)
  refine Lp.ext ?_
  have hae_m := coeFn_mulBumpCLM g E_lam u_f
  have hae_res := coeFn_pwRestrictCLM E_lam ((baileyFourierEquiv d).symm f.toLp)
  have hae_pw := ae_restrict_of_ae (s := E_lam) f.isPaleyWiener
  filter_upwards [hae_m, hae_res, hae_pw] with ξ hx1 hx2 hx3
  change (⇑(mulBumpCLM g E_lam u_f) : _) ξ = (⇑u_f : _) ξ
  rw [hx1]
  by_cases hE_mem : ξ ∈ piCube d
  · rw [hg_one ξ hE_mem, one_mul]
  · have h0 : (⇑u_f : _) ξ = 0 := by rw [hx2, hx3 hE_mem]
    rw [h0, mul_zero]

private lemma oversampling_phi_eval_and_coord {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B)
    (f : PaleyWienerSpace (piCube d)) {lam : ℝ} (hlam_gt1 : 1 < lam)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_one : ∀ ξ ∈ piCube d, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1)
    (hg_supp_lam : ∀ ξ ∉ lam • piCube d,
      baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
    let E_lam := lam • piCube d
    let hE_lam : MeasurableSet E_lam := measurableSet_smul_piCube d lam
    let D_lam := dilatePiCubeLIE (d := d) hlam_pos
    let L_op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)) :=
      (1 - perturbationDiffOp hn t_k) ∘L
        (baileyLatticeHilbertBasis hn).repr.symm.toLinearIsometry.toContinuousLinearMap
    let L_lam : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict E_lam) :=
      D_lam.toLinearIsometry.toContinuousLinearMap ∘L L_op
    let Φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] PaleyWienerSpace E_lam :=
      (baileyFourierRestrictEquiv E_lam hE_lam).toContinuousLinearMap ∘L
        mulBumpCLM g E_lam ∘L L_lam
    let u_f : Lp ℂ 2 (volume.restrict E_lam) :=
      pwRestrictCLM E_lam ((baileyFourierEquiv d).symm f.toLp)
    let y : lp (fun _ : ℕ ↦ ℂ) 2 := L_lam.adjoint u_f
    let c_neg : ℂ := (((2 * Real.pi * lam) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
    (∀ k : ℕ, Φ (lp.single 2 k (1 : ℂ)) =
      c_neg • schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k)) ∧
    (∀ k : ℕ, y k = c_neg * f (lam⁻¹ • t_k k)) ∧
    Φ (rieszFrameInvOp hn t_k y) =
      ⟨f.toLp, f.isPaleyWiener.mono (piCube_subset_smul_piCube hlam_gt1.le)⟩ := by
  intro hlam_pos E_lam hE_lam D_lam L_op L_lam Φ u_f y c_neg
  obtain ⟨L, hL₀, hL⟩ := exists_bound_of_tendsto_zero (fun _ ↦ norm_nonneg _) hlim
  have hL_lam_single : ∀ k : ℕ,
      L_lam (lp.single 2 k (1 : ℂ)) =
        c_neg • expRestrictLp E_lam (lam⁻¹ • t_k k) := by
    intro k
    change D_lam (L_op (lp.single 2 k (1 : ℂ))) = _
    dsimp only [L_op]
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (baileyLatticeHilbertBasis hn).repr_symm_single k,
      baileyLatticeHilbertBasis_apply hn k, sub_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, perturbationDiffOp_apply_basis hn hL₀ hL k, sub_sub_cancel,
      baileyPerturbedExp_apply]
    exact dilatePiCubeLIE_baileyPerturbedExp hlam_pos (t_k k)
  have hΦ_single : ∀ k : ℕ,
      Φ (lp.single 2 k (1 : ℂ)) =
        c_neg • schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k) := by
    intro k
    change baileyFourierRestrictEquiv E_lam hE_lam
      (mulBumpCLM g E_lam (L_lam (lp.single 2 k (1 : ℂ)))) = _
    rw [hL_lam_single k, map_smul, map_smul,
      mulBump_expRestrictLp_eq_schwartzTranslatePW hE_lam g hg_supp_lam (lam⁻¹ • t_k k)]
  have hy_coord : ∀ k : ℕ, y k = c_neg * f (lam⁻¹ • t_k k) := by
    intro k
    have hyk : y k = ⟪lp.single 2 k (1 : ℂ), L_lam.adjoint u_f⟫_ℂ := by
      dsimp only [y]; rw [lp.inner_single_left]; simp
    rw [hyk, ContinuousLinearMap.adjoint_inner_right, hL_lam_single k, inner_smul_left,
      Complex.conj_ofReal, inner_expRestrictLp_smul_piCube_eq_eval hlam_gt1 f (lam⁻¹ • t_k k)]
  have hy_eq : y = L_op.adjoint (D_lam.symm u_f) := by
    refine ext_inner_left ℂ fun w ↦ ?_
    dsimp only [y, L_lam]
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← D_lam.inner_map_map (L_op w) (D_lam.symm u_f),
      D_lam.apply_symm_apply]
  have hL_lam_By : L_lam (rieszFrameInvOp hn t_k y) = u_f := by
    change D_lam (L_op (rieszFrameInvOp hn t_k y)) = u_f
    rw [hy_eq, rieszFrameInvOp_left_inverse_synthesis hn hlim hrb (D_lam.symm u_f),
      D_lam.apply_symm_apply]
  refine ⟨hΦ_single, hy_coord, ?_⟩
  change baileyFourierRestrictEquiv E_lam hE_lam
    (mulBumpCLM g E_lam (L_lam (rieszFrameInvOp hn t_k y))) = _
  rw [hL_lam_By, mulBumpCLM_restrict_smul_piCube g hg_one f]
  ext1
  change baileyFourierEquiv d (pwExtendByZeroLI E_lam hE_lam u_f) = f.toLp
  rw [extend_restrict_smul_piCube hlam_gt1 f, (baileyFourierEquiv d).apply_symm_apply]

/-- **Theorem 5.1** (`\label{main2}`, `\label{truncatedequation}`): under `Bijective n_k`,
`‖t_k k - n_k k‖_∞ → 0`, and `(f_k)` being a Riesz basis of `L²([-π, π]^d)`, for every
`f : PaleyWienerSpace (piCube d)`, `1 < λ₀ ≤ λ`, and Schwartz bump function `g` with
`baileyFourierInv g = 1` on `[-π, π]^d` and `baileyFourierInv g = 0` off `λ₀ • [-π, π]^d`, the
finite-section oversampling sums with prefactor `(2πλ)^{-d}` converge to `f` in
`PaleyWienerSpace (λ • piCube d)`, in `L²(ℝ^d)`, and uniformly on `ℝ^d`. -/
theorem rieszBasis_truncated_oversampling {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B)
    (f : PaleyWienerSpace (piCube d)) {lam₀ lam : ℝ} (hlam₀ : 1 < lam₀) (hlam : lam₀ ≤ lam)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_one : ∀ ξ ∈ piCube d, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1)
    (hg_zero : ∀ ξ ∉ lam₀ • piCube d,
      baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :
    have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans hlam₀
    have hg_supp_lam : ∀ ξ ∉ lam • piCube d,
        baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 :=
      fun ξ hnot ↦ hg_zero ξ fun hmem ↦ hnot (smul_piCube_subset_smul_piCube hlam₀_pos hlam hmem)
    let s_l : ℕ → PaleyWienerSpace (lam • piCube d) := fun l ↦
      (((2 * Real.pi * lam) ^ (-(d : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin l,
          ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (lam⁻¹ • t_k j.1)) k) •
            schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k.1)
    Tendsto (fun l : ℕ ↦ (s_l l).toLp) atTop (𝓝 f.toLp) ∧
      TendstoUniformly (fun l : ℕ ↦ (s_l l).eval) f.eval atTop := by
  intro hlam₀_pos hg_supp_lam s_l
  have hlam_gt1 : 1 < lam := hlam₀.trans_le hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  let E_lam := lam • piCube d
  have hE_lam : MeasurableSet E_lam := measurableSet_smul_piCube d lam
  let D_lam := dilatePiCubeLIE (d := d) hlam_pos
  let L_op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)) :=
    (1 - perturbationDiffOp hn t_k) ∘L
      (baileyLatticeHilbertBasis hn).repr.symm.toLinearIsometry.toContinuousLinearMap
  let L_lam : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume.restrict E_lam) :=
    D_lam.toLinearIsometry.toContinuousLinearMap ∘L L_op
  let Φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] PaleyWienerSpace E_lam :=
    (baileyFourierRestrictEquiv E_lam hE_lam).toContinuousLinearMap ∘L
      mulBumpCLM g E_lam ∘L L_lam
  let u_f : Lp ℂ 2 (volume.restrict E_lam) :=
    pwRestrictCLM E_lam ((baileyFourierEquiv d).symm f.toLp)
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := L_lam.adjoint u_f
  let c_neg : ℂ := (((2 * Real.pi * lam) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  obtain ⟨hΦ_single, hy_coord, hΦ_By⟩ :=
    oversampling_phi_eval_and_coord hn hlim hrb f hlam_gt1 g hg_one hg_supp_lam
  let f_lam : PaleyWienerSpace E_lam := ⟨f.toLp, f.isPaleyWiener.mono
    (piCube_subset_smul_piCube hlam_gt1.le)⟩
  have hprops := rieszBasis_frameInvOp_properties hn hlim hrb
  have hmaster := tendsto_truncRieszFrameInvOp_clm_apply Φ
    (fun k ↦ c_neg • schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k)) hΦ_single
    hprops.2.2.2.2.2.2 y
  rw [hΦ_By] at hmaster
  have hsl_eq : ∀ l : ℕ,
      (∑ k : Fin l, ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1) k) •
        (c_neg • schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k.1))) = s_l l := by
    intro l
    dsimp only [s_l]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmulVec : ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) k =
        c_neg * ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (lam⁻¹ • t_k j.1))) k := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : y j.1 = c_neg * f (lam⁻¹ • t_k j.1) := hy_coord j.1
      rw [hj]; ring
    rw [hmulVec, smul_smul, smul_smul]
    congr 1
    have hc_sq : c_neg * c_neg = (((2 * Real.pi * lam) ^ (-(d : ℝ)) : ℝ) : ℂ) := by
      dsimp only [c_neg]
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
    linear_combination
      ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (lam⁻¹ • t_k j.1)) k) * hc_sq
  have hconv_pw : Tendsto s_l atTop (𝓝 f_lam) := hmaster.congr hsl_eq
  have hconv_lp : Tendsto (fun l : ℕ ↦ (s_l l).toLp) atTop (𝓝 f.toLp) :=
    ((PaleyWienerSpace.toLpLI E_lam).continuous.tendsto f_lam).comp hconv_pw
  have hElam_ne : volume E_lam ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  have hconv_unif : TendstoUniformly (fun l : ℕ ↦ (s_l l).eval) f.eval atTop := by
    have htu := PaleyWienerSpace.tendstoUniformly_of_tendsto hElam_ne hconv_pw
    refine (tendstoUniformly_congr (Eventually.of_forall fun l ↦ funext fun t ↦ ?_)).mp htu
    rfl
  exact ⟨hconv_lp, hconv_unif⟩

/-- **Theorem 5.1 (Normalized-bump form)**: when `(2π)^d • baileyFourierInv g = 1` on
`[-π, π]^d` and `0` off `λ₀ • [-π, π]^d`, the finite-section sums carry the exact `λ^{-d}`
prefactor. -/
theorem rieszBasis_truncated_oversampling_normalized {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B)
    (f : PaleyWienerSpace (piCube d)) {lam₀ lam : ℝ} (hlam₀ : 1 < lam₀) (hlam : lam₀ ≤ lam)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hg_one : ∀ ξ ∈ piCube d,
      ((2 * Real.pi) ^ d : ℝ) • baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1)
    (hg_zero : ∀ ξ ∉ lam₀ • piCube d,
      baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :
    have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans hlam₀
    have hg_supp_lam : ∀ ξ ∉ lam • piCube d,
        baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 :=
      fun ξ hnot ↦ hg_zero ξ fun hmem ↦ hnot (smul_piCube_subset_smul_piCube hlam₀_pos hlam hmem)
    let s_l : ℕ → PaleyWienerSpace (lam • piCube d) := fun l ↦
      ((lam ^ (-(d : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin l,
          ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (lam⁻¹ • t_k j.1)) k) •
            schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k.1)
    Tendsto (fun l : ℕ ↦ (s_l l).toLp) atTop (𝓝 f.toLp) ∧
      TendstoUniformly (fun l : ℕ ↦ (s_l l).eval) f.eval atTop := by
  intro hlam₀_pos hg_supp_lam s_l
  let c2pi : ℂ := (((2 * Real.pi) ^ d : ℝ) : ℂ)
  let g' : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := c2pi • g
  have hg'_inv : ∀ ξ : EuclideanSpace ℝ (Fin d),
      baileyFourierInv (g' : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        c2pi * baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    intro ξ
    rw [baileyFourierInv_apply, baileyFourierInv_apply, Complex.real_smul, Complex.real_smul]
    have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * (g' : _) t) =
        fun t ↦ c2pi * (Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * (g : _) t) := by
      ext t
      simp only [g', smul_apply, smul_eq_mul]
      ring
    rw [heq, integral_const_mul]
    ring
  have hg'_one : ∀ ξ ∈ piCube d, baileyFourierInv (g' : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1 := by
    intro ξ hξ
    rw [hg'_inv ξ]
    simpa [c2pi, Complex.real_smul] using hg_one ξ hξ
  have hg'_zero : ∀ ξ ∉ lam₀ • piCube d,
      baileyFourierInv (g' : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 := by
    intro ξ hξ
    rw [hg'_inv ξ, hg_zero ξ hξ, mul_zero]
  have hmain := rieszBasis_truncated_oversampling hn hlim hrb f hlam₀ hlam g' hg'_one hg'_zero
  have hsl_eq : ∀ l : ℕ,
      (((2 * Real.pi * lam) ^ (-(d : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin l,
          ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (lam⁻¹ • t_k j.1)) k) •
            schwartzTranslatePW g'
              (fun ξ hnot ↦ hg'_zero ξ fun hmem ↦
                hnot (smul_piCube_subset_smul_piCube hlam₀_pos hlam hmem))
              (lam⁻¹ • t_k k.1) =
        s_l l := by
    intro l
    apply (PaleyWienerSpace.toLpLI (lam • piCube d)).injective
    dsimp only [s_l]
    rw [map_smul, map_smul, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, PaleyWienerSpace.toLpLI_apply, PaleyWienerSpace.toLpLI_apply]
    have htr : (schwartzTranslatePW g'
        (fun ξ hnot ↦ hg'_zero ξ fun hmem ↦
          hnot (smul_piCube_subset_smul_piCube hlam₀_pos hlam hmem))
        (lam⁻¹ • t_k k.1)).toLp =
        c2pi • (schwartzTranslatePW g hg_supp_lam (lam⁻¹ • t_k k.1)).toLp := by
      refine Lp.ext ?_
      have hmp := measurePreserving_sub_right volume (lam⁻¹ • t_k k.1)
      filter_upwards [((g'.memLp 2).comp_measurePreserving hmp).coeFn_toLp,
        Lp.coeFn_smul c2pi (((g.memLp 2).comp_measurePreserving hmp).toLp _),
        ((g.memLp 2).comp_measurePreserving hmp).coeFn_toLp] with t ht1 ht2 ht3
      exact ht1.trans ((by simp [Function.comp_apply, g'] :
        (⇑g' ∘ fun x ↦ x - lam⁻¹ • t_k k.1) t =
          c2pi * (⇑g ∘ fun x ↦ x - lam⁻¹ • t_k k.1) t).trans
        (by rw [← ht3, ← smul_eq_mul, ← Pi.smul_apply, ← ht2]; rfl))
    rw [htr, smul_smul, smul_smul, smul_smul]
    congr 1
    have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam
    dsimp only [c2pi]
    rw [Real.mul_rpow (by positivity) hlam_pos.le, Complex.ofReal_mul]
    have hpow_one : (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
        neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    linear_combination
      (((lam ^ (-(d : ℝ)) : ℝ) : ℂ) *
        ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f (lam⁻¹ • t_k j.1))) k) * hpow_one
  refine ⟨hmain.1.congr fun l ↦ congrArg PaleyWienerSpace.toLp (hsl_eq l), ?_⟩
  refine (tendstoUniformly_congr (Eventually.of_forall fun l ↦ funext fun t ↦ ?_)).mp hmain.2
  exact congrArg (fun p : PaleyWienerSpace (lam • piCube d) ↦ p.eval t) (hsl_eq l)

/-- **Counterexample to the literal `(2π)^d` prefactor omission in Theorem 5.1 (`main.tex:527`)**:
at `d = 1` with integer lattice nodes `t_k = n_k`, `f = sincShiftPW 0`, `λ₀ = 3/2`, `λ = 2`, and a
smooth Schwartz bump `g` satisfying `baileyFourierInv g = 1` on `[-π, π]` and `0` off
`(3/2) • [-π, π]`, the literal `λ^{-1}`-prefactored finite-section sums converge at `0` to `2π ≠ 1`
and hence neither converge uniformly nor in `L²(ℝ)` to `f`. -/
theorem not_tendsto_rieszBasis_truncated_oversampling_literal_prefactor :
    ∃ (n_k : ℕ → (Fin 1 → ℤ)) (_ : Function.Bijective n_k)
      (t_k : ℕ → EuclideanSpace ℝ (Fin 1))
      (f : PaleyWienerSpace (piCube 1))
      (g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ)
      (hg_supp : ∀ ξ ∉ (2 : ℝ) • piCube 1,
        baileyFourierInv (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ = 0),
      Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0) ∧
      InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) 1 1 ∧
      (∀ ξ ∈ piCube 1, baileyFourierInv (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ = 1) ∧
      (∀ ξ ∉ ((3 / 2 : ℝ) • piCube 1),
        baileyFourierInv (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ = 0) ∧
      (let s_lit : ℕ → PaleyWienerSpace ((2 : ℝ) • piCube 1) := fun l ↦
        (((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) •
          ∑ k : Fin l,
            ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f ((2 : ℝ)⁻¹ • t_k j.1)) k) •
              schwartzTranslatePW g hg_supp ((2 : ℝ)⁻¹ • t_k k.1)
      Tendsto (fun l : ℕ ↦ (s_lit l).eval 0) atTop (𝓝 ((2 * Real.pi : ℝ) : ℂ)) ∧
        ¬ TendstoUniformly (fun l : ℕ ↦ (s_lit l).eval) f.eval atTop ∧
        ¬ Tendsto (fun l : ℕ ↦ (s_lit l).toLp) atTop (𝓝 f.toLp)) := by
  let e : ℕ ≃ (Fin 1 → ℤ) := (Classical.choice (nonempty_denumerable (Fin 1 → ℤ))).eqv.symm
  let n_k : ℕ → (Fin 1 → ℤ) := e
  have hn : Function.Bijective n_k := e.bijective
  let t_k : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ zLatticeVec (n_k k)
  have hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0) := by
    simp [t_k]
  have hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) 1 1 := by
    have heq : baileyPerturbedExp t_k = ⇑(baileyLatticeHilbertBasis hn) := by
      ext1 k
      rw [baileyLatticeHilbertBasis_apply, baileyLatticeExp_apply, baileyPerturbedExp_apply]
    rw [heq]
    exact (baileyLatticeHilbertBasis hn).isRieszBasis
  have hsub_int : piCube 1 ⊆ interior ((3 / 2 : ℝ) • piCube 1) := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | x 0 ∈ Set.Ioo (-(3 / 2 : ℝ) * Real.pi) ((3 / 2 : ℝ) * Real.pi)}
    have hU_open : IsOpen U := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
    have h1 : piCube 1 ⊆ U := fun x hx ↦ by
      obtain ⟨hlo, hhi⟩ := hx 0
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : U ⊆ (3 / 2 : ℝ) • piCube 1 := fun x hx ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
      intro j
      fin_cases j
      change -(3 / 2 : ℝ) * Real.pi < x 0 ∧ x 0 < (3 / 2 : ℝ) * Real.pi at hx
      change ((3 / 2 : ℝ)⁻¹ • x) 0 ∈ Set.Icc (-Real.pi) Real.pi
      rw [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact h1.trans (interior_maximal h2 hU_open)
  obtain ⟨g, _, _, hg_one, hg_tsupp⟩ :=
    exists_schwartz_baileyFourierInv_bump (isCompact_piCube 1) (by norm_num : (1 : ℝ) < 3 / 2)
      hsub_int
  have hg_zero : ∀ ξ ∉ ((3 / 2 : ℝ) • piCube 1),
      baileyFourierInv (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ = 0 :=
    fun ξ hnot ↦ image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hnot (interior_subset (hg_tsupp hm)))
  have hg_supp : ∀ ξ ∉ (2 : ℝ) • piCube 1,
      baileyFourierInv (g : EuclideanSpace ℝ (Fin 1) → ℂ) ξ = 0 :=
    fun ξ hnot ↦ hg_zero ξ fun hm ↦
      hnot (smul_piCube_subset_smul_piCube (by norm_num) (by norm_num) hm)
  let f : PaleyWienerSpace (piCube 1) := sincShiftPW 0
  have hf0 : f.eval 0 = 1 := by
    simp [f, sincShiftPW_eval]
  have hmain := rieszBasis_truncated_oversampling hn hlim hrb f
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2) g hg_one hg_zero
  let s_true : ℕ → PaleyWienerSpace ((2 : ℝ) • piCube 1) := fun l ↦
    (((2 * Real.pi * 2) ^ (-((1 : ℕ) : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin l,
        ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f ((2 : ℝ)⁻¹ • t_k j.1)) k) •
          schwartzTranslatePW g hg_supp ((2 : ℝ)⁻¹ • t_k k.1)
  let s_lit : ℕ → PaleyWienerSpace ((2 : ℝ) • piCube 1) := fun l ↦
    (((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin l,
        ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ f ((2 : ℝ)⁻¹ • t_k j.1)) k) •
          schwartzTranslatePW g hg_supp ((2 : ℝ)⁻¹ • t_k k.1)
  have hElam_ne : volume ((2 : ℝ) • piCube 1) ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  have hscale : ∀ l : ℕ, s_lit l = ((2 * Real.pi : ℝ) : ℂ) • s_true l := fun l ↦ by
    dsimp only [s_lit, s_true]
    rw [Nat.cast_one, smul_smul, ← Complex.ofReal_mul, Real.rpow_neg_one, Real.rpow_neg_one]
    congr 2
    field_simp [Real.pi_ne_zero]
  have hpt_true : Tendsto (fun l : ℕ ↦ (s_true l).eval 0) atTop (𝓝 1) := by
    have h1 := hmain.2.tendsto_at 0
    rwa [hf0] at h1
  have hpt_lit : Tendsto (fun l : ℕ ↦ (s_lit l).eval 0) atTop (𝓝 ((2 * Real.pi : ℝ) : ℂ)) := by
    have hmul := hpt_true.const_mul ((2 * Real.pi : ℝ) : ℂ)
    rw [mul_one] at hmul
    refine hmul.congr fun l ↦ ?_
    exact (PaleyWienerSpace.eval_smul hElam_ne ((2 * Real.pi : ℝ) : ℂ) (s_true l) 0).symm.trans
      (congrArg (fun p : PaleyWienerSpace ((2 : ℝ) • piCube 1) ↦ p.eval 0) (hscale l).symm)
  have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 1 := by
    intro heq
    have hr : 2 * Real.pi = 1 := Complex.ofReal_injective heq
    linarith [Real.two_le_pi]
  refine ⟨n_k, hn, t_k, f, g, hg_supp, hlim, hrb, hg_one, hg_zero, hpt_lit, ?_, ?_⟩
  · intro hunif
    have h1 := hunif.tendsto_at 0
    rw [hf0] at h1
    exact hne (tendsto_nhds_unique hpt_lit h1)
  · intro hlp
    let f_lam : PaleyWienerSpace ((2 : ℝ) • piCube 1) :=
      ⟨f.toLp, f.isPaleyWiener.mono (piCube_subset_smul_piCube (by norm_num))⟩
    have hlp' : Tendsto (⇑(PaleyWienerSpace.toLpLI ((2 : ℝ) • piCube 1)) ∘ s_lit) atTop
        (𝓝 (PaleyWienerSpace.toLpLI ((2 : ℝ) • piCube 1) f_lam)) := hlp
    have hpw : Tendsto s_lit atTop (𝓝 f_lam) :=
      (PaleyWienerSpace.toLpLI ((2 : ℝ) • piCube 1)).isometry.tendsto_nhds_iff.mpr hlp'
    have hunif := PaleyWienerSpace.tendstoUniformly_of_tendsto hElam_ne hpw
    have h1 := hunif.tendsto_at 0
    have hf_lam0 : f_lam.eval 0 = 1 := hf0
    rw [hf_lam0] at h1
    exact hne (tendsto_nhds_unique hpt_lit h1)

end TruncatedSampling

end Papers.arxiv_1009_2043
