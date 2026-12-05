module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
W. Ross Morrow and Steven J. Skerlos, "Fixed-Point Approaches to Computing Bertrand-Nash
Equilibrium Prices Under Mixed-Logit Demand: A Technical Framework for Analysis and Efficient
Computational Methods", arXiv:1012.5836 (v1), https://arxiv.org/abs/1012.5836. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.NormalMap
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_1012_5836.Model

import Papers.arxiv_1012_5836.MarkupEquations

/-!
# Residual Relations, Coercivity, and Fixed-Point Iterations

Formalization of Section 3.3 and Section 3.4.1 of Morrow and Skerlos (`arXiv:1012.5836v1`,
`extendednummethods.tex`, lines 128–420): residual identities relating `residualPi` to
`residualEta` and `residualZeta` (`Eta-CGRelation`, `Zeta-CGRelation`), norm-coercivity transfers
on canonical `GameTheory.IsVecNormCoerciveOn` (`EtaCoercivityImpliesZetaCoercivity` and
`Coercivity`), sequence characterizations of the weak `Λ⁻¹ P` bound (`BoundedAssumption2`) and
repaired alternative coercivity, and myopic gradient ascent, positive domain invariance, and
iterate boundedness of `ζ`-FPI (`SUBSEC:FPIs`).

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.residualPi_eq_lambdaMat_mulVec_residualZeta`,
  `MixedLogitModel.residualPi_eq_intraFirmJac_transpose_mulVec_residualEta`,
  `MixedLogitModel.residualPi_eq_zero_iff_residualEta_eq_zero`,
  `MixedLogitModel.residualPi_eq_zero_iff_residualZeta_eq_zero`,
  `MixedLogitModel.isBounded_of_norm_decreasing_of_isVecNormCoerciveOn`:
  residual relations and boundedness of `L²`-decreasing sequences (`Eta-CGRelation`,
  `Zeta-CGRelation`).
- `Papers.arxiv_1012_5836.MixedLogitModel.residualEta_isVecNormCoerciveOn_iff`,
  `MixedLogitModel.residualZeta_and_residualEta_isVecNormCoerciveOn_of_hasBoundedEtaAssump`,
  `MixedLogitModel.hasWeakLPBound_iff_seq_limsup_le`,
  `MixedLogitModel.hasWeakLPBound_of_lpBound_of_le`,
  `MixedLogitModel.hasWeakLPBound_of_hasLPBound_of_le`,
  `MixedLogitModel.hasWeakLPBound_of_hasBoundedEtaAssump_of_le`,
  `MixedLogitModel.residualZeta_and_residualEta_isVecNormCoerciveOn_of_weakLPBound`:
  norm-coercivity transfers on `GameTheory.IsVecNormCoerciveOn`, weak `Λ⁻¹ P` bound, and repaired
  alternative coercivity.
- `Papers.arxiv_1012_5836.MixedLogitModel.zetaFPIMap`, `zetaFPIStep`,
  `combinedGrad_eq_abs_lambdaDiag_mul_zetaFPIStep`,
  `dotProduct_combinedGrad_zetaFPIStep_bounds`,
  `rayleigh_and_cos_angle_zetaFPIStep_bounds`,
  `zetaFPIMap_mem_priceDomain_and_cost_le`, `zetaFPIMap_iterate_bounded`:
  myopic gradient ascent, domain invariance, and boundedness of `ζ`-FPI.

## Source correspondence
- `extendednummethods.tex`, Section 3.3 (lines 128–316):
  `Eta-CGRelation`, `Zeta-CGRelation`, `EtaCoercivityImpliesZetaCoercivity`, `Coercivity`,
  `BoundedAssumption2` (`LPBound2`), and alternative coercivity.
- `extendednummethods.tex`, Section 3.4.1 (lines 321–420):
  `SUBSEC:FPIs`.

## Formalization Notes
- `extendednummethods.tex` (lines 282–313, Alternative Coercivity):
  the proof deduces coercivity of `F_η` from that of `F_ζ` by invoking `LGBound2ImpliesLGBound`,
  which does not hold in general; coercivity of `F_η` follows directly from coercivity of `F_ζ`
  via part (i) of `EtaCoercivityImpliesZetaCoercivity` using only `‖\tilde{Ω}(p)‖_∞ < 1`.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter GameTheory MeasureTheory Set
open scoped ENNReal Topology Matrix RealInnerProductSpace

/-! ### Section 3.3: Residual Relations, Coercivity, and Weak `Λ⁻¹ P` Bound -/

section ResidualRelationsAndCoercivity

namespace MixedLogitModel

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Profit-gradient residual relation with BLP markup (`Eta-CGRelation`):
`residualPi p = (intraFirmJac p)ᵀ *ᵥ residualEta p` on `priceDomain`. -/
theorem residualPi_eq_intraFirmJac_transpose_mulVec_residualEta
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.residualPi p = (m.intraFirmJac p)ᵀ *ᵥ m.residualEta p := by
  have hunit : IsUnit (m.intraFirmJac p)ᵀ.det :=
    isUnit_iff_ne_zero.mpr (m.det_intraFirmJac_transpose_ne_zero hm hl hsneg hp)
  have hmul : (m.intraFirmJac p)ᵀ *ᵥ m.etaMap p = -m.choiceProbVec p := by
    rw [etaMap_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hcg := m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
    (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp
  rw [residualPi_def, residualEta_def, hcg, Matrix.mulVec_sub _ (p - m.cost) (m.etaMap p), hmul]
  ext j; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; ring

/-- Profit-gradient residual relation with `ζ`-markup (`Zeta-CGRelation`):
`residualPi p = lambdaMat p *ᵥ residualZeta p` on `priceDomain`. -/
theorem residualPi_eq_lambdaMat_mulVec_residualZeta
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.residualPi p = m.lambdaMat p *ᵥ m.residualZeta p := by
  have hunit : IsUnit (m.lambdaMat p).det :=
    isUnit_iff_ne_zero.mpr (m.det_lambdaMat_ne_zero_of_mem_priceDomain hm hl hsneg hp)
  have hcg := m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
    (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp
  rw [m.intraFirmJac_transpose_eq hm hl hsneg hp, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hcg
  have hL : m.lambdaMat p *ᵥ m.zetaMap p =
      m.lambdaMat p *ᵥ (m.omegaMat p *ᵥ (p - m.cost)) - m.choiceProbVec p := by
    rw [zetaMap_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [residualPi_def, residualZeta_def, hcg, Matrix.mulVec_sub _ (p - m.cost) (m.zetaMap p), hL]
  ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Stationary characterization via `residualPi` and `residualEta`. -/
theorem residualPi_eq_zero_iff_residualEta_eq_zero
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.residualPi p = 0 ↔ m.residualEta p = 0 := by
  rw [m.residualPi_eq_intraFirmJac_transpose_mulVec_residualEta hm hl hsneg hp]
  have hdet := m.det_intraFirmJac_transpose_ne_zero hm hl hsneg hp
  exact ⟨fun h ↦ Matrix.eq_zero_of_mulVec_eq_zero hdet h, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

/-- Stationary characterization via `residualPi` and `residualZeta`. -/
theorem residualPi_eq_zero_iff_residualZeta_eq_zero
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.residualPi p = 0 ↔ m.residualZeta p = 0 := by
  rw [m.residualPi_eq_lambdaMat_mulVec_residualZeta hm hl hsneg hp]
  have hdet := m.det_lambdaMat_ne_zero_of_mem_priceDomain hm hl hsneg hp
  exact ⟨fun h ↦ Matrix.eq_zero_of_mulVec_eq_zero hdet h, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

/-- Boundedness of any Euclidean-norm-decreasing sequence under `IsVecNormCoerciveOn` on `S`. -/
theorem isBounded_of_norm_decreasing_of_isVecNormCoerciveOn {S : Set (Fin J → ℝ)}
    {F : (Fin J → ℝ) → Fin J → ℝ} (hcoerc : IsVecNormCoerciveOn S F)
    {p : ℕ → Fin J → ℝ} (hpS : ∀ n, p n ∈ S)
    (hdec : ∀ n, ‖WithLp.toLp 2 (F (p (n + 1)))‖ ≤ ‖WithLp.toLp 2 (F (p n))‖) :
    Bornology.IsBounded (Set.range p) := by
  have hle : ∀ n, ‖WithLp.toLp 2 (F (p n))‖ ≤ ‖WithLp.toLp 2 (F (p 0))‖ := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hdec n).trans ih
  obtain ⟨R, hR⟩ := isVecNormCoerciveOn_iff.mp hcoerc (‖WithLp.toLp 2 (F (p 0))‖ + 1)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_contra hgt
  have hR_le : R ≤ ‖p n‖ := (le_max_left R 0).trans (not_le.mp hgt).le
  have hge := hR (p n) (hpS n) hR_le
  have hle_pi : ‖F (p n)‖ ≤ ‖WithLp.toLp 2 (F (p 0))‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    calc ‖F (p n) i‖ ≤ ‖WithLp.toLp 2 (F (p n))‖ := PiLp.norm_apply_le (WithLp.toLp 2 (F (p n))) i
      _ ≤ ‖WithLp.toLp 2 (F (p 0))‖ := hle n
  linarith

section LinftyOperatorCoercivity

open scoped Matrix.Norms.Operator

private lemma pi_norm_sub_cost_atTop_iff {p : ℕ → Fin J → ℝ} :
    Tendsto (fun n ↦ ‖p n - m.cost‖) atTop atTop ↔
      Tendsto (fun n ↦ ‖p n‖) atTop atTop := by
  constructor <;> intro h <;> rw [Filter.tendsto_atTop] at h ⊢ <;> intro b
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h (b + ‖m.cost‖))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have htri := norm_sub_le (p n) m.cost
    linarith [hN n hn]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h (b + ‖m.cost‖))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have htri : ‖p n‖ ≤ ‖p n - m.cost‖ + ‖m.cost‖ := by
      simpa [sub_add_cancel] using norm_add_le (p n - m.cost) m.cost
    linarith [hN n hn]

private lemma isVecNormCoerciveOn_iff_seq_tendsto {S : Set (Fin J → ℝ)}
    {G : (Fin J → ℝ) → Fin J → ℝ} :
    IsVecNormCoerciveOn S G ↔
      ∀ p : ℕ → Fin J → ℝ, (∀ n, p n ∈ S) →
        Tendsto (fun n ↦ ‖p n‖) atTop atTop →
        Tendsto (fun n ↦ ‖G (p n)‖) atTop atTop := by
  rw [isVecNormCoerciveOn_iff]
  constructor
  · intro h p hpS hptop
    rw [Filter.tendsto_atTop]
    intro C
    obtain ⟨R, hR⟩ := h C
    filter_upwards [hptop.eventually (eventually_ge_atTop R)] with n hn
    exact hR (p n) (hpS n) hn
  · intro h C
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ p ∈ S, (n : ℝ) ≤ ‖p‖ ∧ ‖G p‖ < C := fun n ↦ hno (n : ℝ)
    choose p hpS hpnorm hpG using hex
    have hptop : Tendsto (fun n ↦ ‖p n‖) atTop atTop :=
      tendsto_atTop_mono hpnorm tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp (h p hpS hptop) C)
    linarith [hN N le_rfl, hpG N]

/-- Relation between norm-coercivity of `residualEta` and `residualZeta` on `priceDomain`
(`EtaCoercivityImpliesZetaCoercivity`):
(i) if `residualZeta` satisfies `IsVecNormCoerciveOn` on `priceDomain`, then `residualEta`
satisfies `IsVecNormCoerciveOn` on `priceDomain` (requiring only `‖Ω~(p)‖_∞ < 1`);
(ii) conversely, if `residualEta` satisfies `IsVecNormCoerciveOn` on `priceDomain` and
`HasUniformOmegaBound ε` (`LGBound`) holds, then `residualZeta` satisfies `IsVecNormCoerciveOn`
on `priceDomain`. -/
theorem residualEta_isVecNormCoerciveOn_iff (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) :
    (IsVecNormCoerciveOn m.priceDomain m.residualZeta →
      IsVecNormCoerciveOn m.priceDomain m.residualEta) ∧
    (∀ {ε : ℝ}, m.HasUniformOmegaBound ε →
      IsVecNormCoerciveOn m.priceDomain m.residualEta →
      IsVecNormCoerciveOn m.priceDomain m.residualZeta) := by
  refine ⟨fun hz ↦ ?_, fun {ε} hω heta ↦ ?_⟩
  · rw [isVecNormCoerciveOn_iff_seq_tendsto] at hz ⊢
    intro p hpS hptop
    have hbd : ∀ n, (1 / 2 : ℝ) * ‖m.residualZeta (p n)‖ ≤ ‖m.residualEta (p n)‖ := fun n ↦ by
      have hnorm_le : ‖m.residualZeta (p n)‖ ≤
          ‖1 - m.omegaMat (p n)‖ * ‖m.residualEta (p n)‖ := by
        rw [m.residualZeta_eq_one_sub_omegaMat_mulVec_residualEta hm hl hsneg (hpS n)]
        exact Matrix.linfty_opNorm_mulVec _ _
      have hmat_le : ‖1 - m.omegaMat (p n)‖ ≤ 2 := by
        have htri : ‖(1 : Matrix (Fin J) (Fin J) ℝ) - m.omegaMat (p n)‖ ≤
            ‖(1 : Matrix (Fin J) (Fin J) ℝ)‖ + ‖m.omegaMat (p n)‖ := norm_sub_le _ _
        have h1 : ‖(1 : Matrix (Fin J) (Fin J) ℝ)‖ ≤ 1 := by
          rcases isEmpty_or_nonempty (Fin J) with _ | _
          · rw [Subsingleton.elim (1 : Matrix (Fin J) (Fin J) ℝ) 0, norm_zero]; exact zero_le_one
          · exact norm_one.le
        have h2 : ‖m.omegaMat (p n)‖ < 1 := m.norm_omegaMat_lt_one hm hl hsneg (hpS n)
        linarith
      linarith [hnorm_le.trans (mul_le_mul_of_nonneg_right hmat_le (norm_nonneg _))]
    exact tendsto_atTop_mono hbd ((hz p hpS hptop).const_mul_atTop (by norm_num))
  · rw [isVecNormCoerciveOn_iff_seq_tendsto] at heta ⊢
    intro p hpS hptop
    have hε_pos : 0 < ε := hω.1
    have hbd : ∀ n, ε * ‖m.residualEta (p n)‖ ≤ ‖m.residualZeta (p n)‖ := fun n ↦ by
      rw [m.residualZeta_eq_one_sub_omegaMat_mulVec_residualEta hm hl hsneg (hpS n),
        Matrix.sub_mulVec, Matrix.one_mulVec]
      have htri : ‖m.residualEta (p n)‖ ≤
          ‖m.residualEta (p n) - m.omegaMat (p n) *ᵥ m.residualEta (p n)‖ +
            ‖m.omegaMat (p n) *ᵥ m.residualEta (p n)‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (m.residualEta (p n) - m.omegaMat (p n) *ᵥ m.residualEta (p n))
          (m.omegaMat (p n) *ᵥ m.residualEta (p n))
      have hom : ‖m.omegaMat (p n) *ᵥ m.residualEta (p n)‖ ≤
          (1 - ε) * ‖m.residualEta (p n)‖ :=
        (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
          (m.norm_omegaMat_le_of_hasUniformOmegaBound hω (hpS n)) (norm_nonneg _))
      linarith
    exact tendsto_atTop_mono hbd ((heta p hpS hptop).const_mul_atTop hε_pos)

/-- Coercivity of `residualZeta` and `residualEta` on `(0, ∞)^J` when `ς_* = ∞` and
`HasBoundedEtaAssump M ε` holds (`Coercivity`). -/
theorem residualZeta_and_residualEta_isVecNormCoerciveOn_of_hasBoundedEtaAssump
    (hς : m.ςStar = ⊤) (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε) :
    IsVecNormCoerciveOn {p : Fin J → ℝ | ∀ j, 0 < p j} m.residualZeta ∧
    IsVecNormCoerciveOn {p : Fin J → ℝ | ∀ j, 0 < p j} m.residualEta := by
  have hmem : ∀ p : Fin J → ℝ, p ∈ m.priceDomain ↔ ∀ j, 0 < p j := fun p ↦ by
    simp [m.mem_priceDomain_iff, hς, ENNReal.ofReal_lt_top]
  have hpos_eq : {p : Fin J → ℝ | ∀ j, 0 < p j} = m.priceDomain := Set.ext fun p ↦ (hmem p).symm
  rw [hpos_eq]
  have ⟨_, hε_pos, _, _, _⟩ := hη
  have hzeta : IsVecNormCoerciveOn m.priceDomain m.residualZeta := by
    rw [isVecNormCoerciveOn_iff_seq_tendsto]
    intro p hpS hptop
    have hpc : Tendsto (fun n ↦ ‖p n - m.cost‖) atTop atTop :=
      (m.pi_norm_sub_cost_atTop_iff).mpr hptop
    have hle : ∀ n, ε * ‖p n - m.cost‖ - M ≤ ‖m.residualZeta (p n)‖ := fun n ↦ by
      have htri : ‖p n - m.cost‖ ≤ ‖(p n - m.cost) - m.zetaMap (p n)‖ + ‖m.zetaMap (p n)‖ := by
        simpa [sub_add_cancel] using norm_add_le ((p n - m.cost) - m.zetaMap (p n))
          (m.zetaMap (p n))
      have hzeta_le := m.norm_zetaMap_le_of_hasBoundedEtaAssump hη (hpS n)
      rw [residualZeta_def]; linarith
    exact tendsto_atTop_mono hle ((hpc.const_mul_atTop hε_pos).atTop_add tendsto_const_nhds)
  exact ⟨hzeta, (m.residualEta_isVecNormCoerciveOn_iff hm hl hsneg).1 hzeta⟩

end LinftyOperatorCoercivity

/-- Sequence characterization of `HasWeakLPBound δ` (`BoundedAssumption2`):
`HasWeakLPBound δ` holds if and only if `ς_* = ∞`, `δ ∈ [0, 1)`, and for every sequence
`p n ∈ priceDomain` with `‖p n‖ → ∞`, `IsBoundedUnder (· ≤ ·) atTop u` and
`limsup u atTop ≤ δ` where `u n = ‖Λ(p n)⁻¹ P(p n)‖ / ‖p n‖`. -/
theorem hasWeakLPBound_iff_seq_limsup_le (δ : ℝ) :
    m.HasWeakLPBound δ ↔ m.ςStar = ⊤ ∧ 0 ≤ δ ∧ δ < 1 ∧
      ∀ p : ℕ → Fin J → ℝ, (∀ n, p n ∈ m.priceDomain) →
        Tendsto (fun n ↦ ‖p n‖) atTop atTop →
        IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ ‖(m.lambdaMat (p n))⁻¹ *ᵥ m.choiceProbVec (p n)‖ / ‖p n‖) ∧
        limsup (fun n ↦ ‖(m.lambdaMat (p n))⁻¹ *ᵥ m.choiceProbVec (p n)‖ / ‖p n‖) atTop ≤ δ := by
  constructor
  · rintro ⟨hς, hδ0, hδ1, hbound⟩
    refine ⟨hς, hδ0, hδ1, fun p hp_dom hptop ↦ ?_⟩
    have h1 : ∃ R : ℝ, 0 < R ∧
        ∀ q ∈ m.priceDomain, R ≤ ‖q‖ →
          ‖(m.lambdaMat q)⁻¹ *ᵥ m.choiceProbVec q‖ ≤ (δ + 1) * ‖q‖ := hbound 1 zero_lt_one
    obtain ⟨R₁, _, hR₁⟩ := h1
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ ‖(m.lambdaMat (p n))⁻¹ *ᵥ m.choiceProbVec (p n)‖ / ‖p n‖) := by
      refine ⟨δ + 1, ?_⟩
      rw [eventually_map]
      filter_upwards [hptop.eventually (eventually_ge_atTop (max R₁ 1))] with n hn
      have hpos : 0 < ‖p n‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R₁ 1).trans hn)
      rw [div_le_iff₀ hpos]
      exact hR₁ (p n) (hp_dom n) ((le_max_left R₁ 1).trans hn)
    refine ⟨hbdd, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨R, _, hR⟩ := hbound ε hε
    have hev : ∀ᶠ n in atTop,
        ‖(m.lambdaMat (p n))⁻¹ *ᵥ m.choiceProbVec (p n)‖ / ‖p n‖ ≤ δ + ε := by
      filter_upwards [hptop.eventually (eventually_ge_atTop (max R 1))] with n hn
      have hpos : 0 < ‖p n‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hn)
      rw [div_le_iff₀ hpos]
      exact hR (p n) (hp_dom n) ((le_max_left R 1).trans hn)
    exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) hev
  · rintro ⟨hς, hδ0, hδ1, hlim⟩
    refine ⟨hς, hδ0, hδ1, fun ε hε ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ p ∈ m.priceDomain, (n + 1 : ℝ) ≤ ‖p‖ ∧
        (δ + ε) * ‖p‖ < ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ := fun n ↦
      hno (n + 1 : ℝ) (by positivity)
    choose p hp_dom hp_norm hp_gt using hex
    have hptop : Tendsto (fun n ↦ ‖p n‖) atTop atTop :=
      tendsto_atTop_mono hp_norm
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hge : ∀ n, δ + ε ≤ ‖(m.lambdaMat (p n))⁻¹ *ᵥ m.choiceProbVec (p n)‖ / ‖p n‖ := fun n ↦ by
      have hpos : 0 < ‖p n‖ := lt_of_lt_of_le (by positivity) (hp_norm n)
      exact (lt_div_iff₀ hpos).mpr (hp_gt n) |>.le
    obtain ⟨hbdd, hle⟩ := hlim p hp_dom hptop
    have hls : δ + ε ≤
        limsup (fun n ↦ ‖(m.lambdaMat (p n))⁻¹ *ᵥ m.choiceProbVec (p n)‖ / ‖p n‖) atTop :=
      le_limsup_of_frequently_le (Eventually.of_forall hge).frequently hbdd
    linarith

/-- Uniform boundedness `‖Λ(p)⁻¹ P(p)‖ ≤ M` on `priceDomain` with `ς_* = ∞` (`LPBound`) implies
`HasWeakLPBound δ` (`LPBound2`) for every `δ ∈ [0, 1)`. -/
theorem hasWeakLPBound_of_lpBound_of_le {M δ : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M)
    (hς : m.ςStar = ⊤) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    m.HasWeakLPBound δ := by
  obtain ⟨h0ς, _, _, h0⟩ := m.hasWeakLPBound_of_lpBound hM hbound hς
  refine ⟨h0ς, hδ0, hδ1, fun ε hε ↦ ?_⟩
  obtain ⟨R, hR, hRbound⟩ := h0 ε hε
  exact ⟨R, hR, fun p hp hRp ↦ (hRbound p hp hRp).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p))⟩

/-- `HasLPBound M` (`LPBound`) together with `ς_* = ∞` implies `HasWeakLPBound δ` (`LPBound2`)
for every `δ ∈ [0, 1)`. -/
theorem hasWeakLPBound_of_hasLPBound_of_le {M δ : ℝ} (hlp : m.HasLPBound M)
    (hς : m.ςStar = ⊤) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    m.HasWeakLPBound δ :=
  m.hasWeakLPBound_of_lpBound_of_le hlp.1.le hlp.2 hς hδ0 hδ1

/-- Any `HasBoundedEtaAssump M ε₀` together with `ς_* = ∞` implies `HasWeakLPBound 0`, hence
also `HasWeakLPBound δ` for every `δ ∈ [0, 1)`. -/
theorem hasWeakLPBound_of_hasBoundedEtaAssump_of_le {M ε₀ δ : ℝ}
    (hη : m.HasBoundedEtaAssump M ε₀) (hς : m.ςStar = ⊤) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    m.HasWeakLPBound δ :=
  m.hasWeakLPBound_of_hasLPBound_of_le hη.hasLPBound hς hδ0 hδ1

/-- Repaired alternative coercivity theorem (`Alternative Coercivity` without invoking
`LGBound2ImpliesLGBound`): under `IsMixedLogitUtility`, `HasLeibnizRuleCondition`,
`HasStrictlyNegUtilityDeriv`, `HasBoundedOmegaProducts L`, and `HasWeakLPBound δ`, both
`residualZeta` and `residualEta` satisfy `IsVecNormCoerciveOn` on `priceDomain`. -/
theorem residualZeta_and_residualEta_isVecNormCoerciveOn_of_weakLPBound
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {L δ : ℝ} (hω : m.HasBoundedOmegaProducts L)
    (hlp : m.HasWeakLPBound δ) :
    IsVecNormCoerciveOn m.priceDomain m.residualZeta ∧
    IsVecNormCoerciveOn m.priceDomain m.residualEta := by
  obtain ⟨_, hδ0, hδ1, hbound⟩ := hlp
  have hzeta : IsVecNormCoerciveOn m.priceDomain m.residualZeta := by
    rw [isVecNormCoerciveOn_iff_seq_tendsto]
    intro p hpS hptop
    let ε : ℝ := (1 - δ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨R, _, hR⟩ := hbound ε hε
    have hev : ∀ᶠ n in atTop,
        ((1 - δ) / 2) * ‖p n‖ - (‖m.cost‖ + L) ≤ ‖m.residualZeta (p n)‖ := by
      filter_upwards [hptop.eventually (eventually_ge_atTop R)] with n hn
      have hlp_n := hR (p n) (hpS n) hn
      have hom_n := hω.2 (p n) (hpS n)
      have hzeta_le : ‖m.zetaMap (p n)‖ ≤ (δ + ε) * ‖p n‖ + L := by
        rw [zetaMap_def]
        exact (norm_sub_le _ _).trans (by linarith [hom_n, hlp_n])
      have htri1 : ‖p n‖ ≤ ‖p n - m.cost‖ + ‖m.cost‖ := by
        simpa [sub_add_cancel] using norm_add_le (p n - m.cost) m.cost
      have htri2 : ‖p n - m.cost‖ ≤ ‖m.residualZeta (p n)‖ + ‖m.zetaMap (p n)‖ := by
        rw [residualZeta_def]; simpa [sub_add_cancel] using norm_add_le
          ((p n - m.cost) - m.zetaMap (p n)) (m.zetaMap (p n))
      have hdiff : ((1 - δ) / 2) * ‖p n‖ = (1 - (δ + ε)) * ‖p n‖ := by dsimp [ε]; ring
      linarith
    exact tendsto_atTop_mono' atTop hev
      ((hptop.const_mul_atTop hε).atTop_add tendsto_const_nhds)
  exact ⟨hzeta, (m.residualEta_isVecNormCoerciveOn_iff hm hl hsneg).1 hzeta⟩

end MixedLogitModel

end ResidualRelationsAndCoercivity

/-! ### Section 3.4.1: `ζ` Fixed-Point Iteration (`SUBSEC:FPIs`) -/

section FixedPointIterations

namespace MixedLogitModel

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- The `ζ` fixed-point iteration map `p ↦ m.cost + m.zetaMap p`. -/
noncomputable def zetaFPIMap (p : Fin J → ℝ) : Fin J → ℝ := m.cost + m.zetaMap p

lemma zetaFPIMap_def (p : Fin J → ℝ) : m.zetaFPIMap p = m.cost + m.zetaMap p := rfl

@[simp] lemma zetaFPIMap_apply (p : Fin J → ℝ) (k : Fin J) :
    m.zetaFPIMap p k = m.cost k + m.zetaMap p k := rfl

/-- The `ζ`-FPI step vector `δp = m.cost + m.zetaMap p - p = -m.residualZeta p`. -/
noncomputable def zetaFPIStep (p : Fin J → ℝ) : Fin J → ℝ := m.zetaFPIMap p - p

lemma zetaFPIStep_def (p : Fin J → ℝ) : m.zetaFPIStep p = m.zetaFPIMap p - p := rfl

@[simp] lemma zetaFPIStep_apply (p : Fin J → ℝ) (k : Fin J) :
    m.zetaFPIStep p k = m.zetaFPIMap p k - p k := rfl

lemma zetaFPIStep_eq_neg_residualZeta (p : Fin J → ℝ) :
    m.zetaFPIStep p = -m.residualZeta p := by
  ext j; simp; ring

/-- Fundamental ascent identity: `(combinedGrad p) k = |m.lambdaDiag p k| * (zetaFPIStep p) k`
for all `p ∈ priceDomain`. -/
theorem combinedGrad_eq_abs_lambdaDiag_mul_zetaFPIStep
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    m.combinedGrad p k = |m.lambdaDiag p k| * m.zetaFPIStep p k := by
  have hneg : m.lambdaDiag p k < 0 := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp k
  have hrel := congr_fun (m.residualPi_eq_lambdaMat_mulVec_residualZeta hm hl hsneg hp) k
  rw [residualPi_def, lambdaMat_def, Matrix.mulVec_diagonal] at hrel
  rw [hrel, abs_of_neg hneg, zetaFPIStep_eq_neg_residualZeta]
  simp only [Pi.neg_apply]
  ring

/-- Cleared-denominator myopic gradient ascent inequality (`SUBSEC:FPIs`): on `priceDomain` with
`0 < min |λ_j|` and `max |λ_j|`, the inner product `(combinedGrad p) ⬝ᵥ (zetaFPIStep p)` satisfies
`(max |λ_j|)⁻¹ * ‖g‖₂² ≤ g ⬝ᵥ δp ≤ (min |λ_j|)⁻¹ * ‖g‖₂²`. -/
theorem dotProduct_combinedGrad_zetaFPIStep_bounds [NeZero J]
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    let g := m.combinedGrad p
    let lamMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)
    let lamMin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)
    lamMax⁻¹ * (g ⬝ᵥ g) ≤ g ⬝ᵥ m.zetaFPIStep p ∧
      g ⬝ᵥ m.zetaFPIStep p ≤ lamMin⁻¹ * (g ⬝ᵥ g) := by
  intro g lamMax lamMin
  have hlam_pos : ∀ j : Fin J, 0 < |m.lambdaDiag p j| := fun j ↦
    abs_pos.mpr (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp j)
  have hmin_pos : 0 < lamMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hlam_pos j
  have hmax_pos : 0 < lamMax :=
    lt_of_lt_of_le (hlam_pos ⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩)
      (Finset.le_sup' (fun j ↦ |m.lambdaDiag p j|) (Finset.mem_univ _))
  have hterm : ∀ j : Fin J,
      lamMax⁻¹ * (g j * g j) ≤ g j * m.zetaFPIStep p j ∧
      g j * m.zetaFPIStep p j ≤ lamMin⁻¹ * (g j * g j) := fun j ↦ by
    have hgj : g j = |m.lambdaDiag p j| * m.zetaFPIStep p j :=
      m.combinedGrad_eq_abs_lambdaDiag_mul_zetaFPIStep hm hl hsneg hp j
    have hstep : m.zetaFPIStep p j = |m.lambdaDiag p j|⁻¹ * g j := by
      rw [hgj, ← mul_assoc, inv_mul_cancel₀ (hlam_pos j).ne', one_mul]
    rw [hstep, show g j * (|m.lambdaDiag p j|⁻¹ * g j) = |m.lambdaDiag p j|⁻¹ * (g j * g j) by
      ring]
    have hle_max : |m.lambdaDiag p j| ≤ lamMax :=
      Finset.le_sup' (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ j)
    have hmin_le : lamMin ≤ |m.lambdaDiag p j| :=
      Finset.inf'_le (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ j)
    have hsq : 0 ≤ g j * g j := mul_self_nonneg (g j)
    refine ⟨mul_le_mul_of_nonneg_right ((inv_le_inv₀ hmax_pos (hlam_pos j)).mpr hle_max) hsq,
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hlam_pos j) hmin_pos).mpr hmin_le) hsq⟩
  simp only [dotProduct, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (hterm j).1, Finset.sum_le_sum fun j _ ↦ (hterm j).2⟩

/-- Rayleigh quotient and Euclidean cosine angle bounds for `ζ`-FPI (`SUBSEC:FPIs`) when `p` is
not simultaneously stationary. -/
theorem rayleigh_and_cos_angle_zetaFPIStep_bounds [NeZero J]
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (hstat : ¬ m.IsSimultaneouslyStationary p) :
    let g := WithLp.toLp 2 (m.combinedGrad p)
    let dp := WithLp.toLp 2 (m.zetaFPIStep p)
    let lamMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)
    let lamMin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)
    (lamMax⁻¹ ≤ ⟪g, dp⟫ / ⟪g, g⟫ ∧ ⟪g, dp⟫ / ⟪g, g⟫ ≤ lamMin⁻¹) ∧
      lamMin / lamMax ≤ ⟪g, dp⟫ / (‖g‖ * ‖dp‖) := by
  intro g dp lamMax lamMin
  have hg_ne : m.combinedGrad p ≠ 0 := hstat
  have hg_lp_ne : g ≠ 0 := fun h0 ↦ hg_ne (congrArg WithLp.ofLp h0)
  have hgg_pos : 0 < ⟪g, g⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hg_lp_ne)
  have hlam_pos : ∀ j : Fin J, 0 < |m.lambdaDiag p j| := fun j ↦
    abs_pos.mpr (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp j)
  have hmin_pos : 0 < lamMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hlam_pos j
  have hmax_pos : 0 < lamMax :=
    lt_of_lt_of_le (hlam_pos ⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩)
      (Finset.le_sup' (fun j ↦ |m.lambdaDiag p j|) (Finset.mem_univ _))
  have hinn_eq : ∀ u v : Fin J → ℝ, ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := fun u v ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨hlo, hhi⟩ := m.dotProduct_combinedGrad_zetaFPIStep_bounds hm hl hsneg hp
  have hray : lamMax⁻¹ ≤ ⟪g, dp⟫ / ⟪g, g⟫ ∧ ⟪g, dp⟫ / ⟪g, g⟫ ≤ lamMin⁻¹ := by
    rw [hinn_eq, hinn_eq]
    exact ⟨(le_div_iff₀ hgg_pos).mpr hlo, (div_le_iff₀ hgg_pos).mpr hhi⟩
  have hnorm_dp_le : ‖dp‖ ≤ lamMin⁻¹ * ‖g‖ := by
    have hsq_le : ‖dp‖ ^ 2 ≤ (lamMin⁻¹ * ‖g‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hgj : m.combinedGrad p j = |m.lambdaDiag p j| * m.zetaFPIStep p j :=
        m.combinedGrad_eq_abs_lambdaDiag_mul_zetaFPIStep hm hl hsneg hp j
      have hstep : m.zetaFPIStep p j = |m.lambdaDiag p j|⁻¹ * m.combinedGrad p j := by
        rw [hgj, ← mul_assoc, inv_mul_cancel₀ (hlam_pos j).ne', one_mul]
      have hinv : |m.lambdaDiag p j|⁻¹ ≤ lamMin⁻¹ :=
        (inv_le_inv₀ (hlam_pos j) hmin_pos).mpr
          (Finset.inf'_le (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ j))
      change ‖m.zetaFPIStep p j‖ ^ 2 ≤ (lamMin⁻¹) ^ 2 * ‖m.combinedGrad p j‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hstep, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg _)
    have hprod_nn : 0 ≤ lamMin⁻¹ * ‖g‖ := mul_nonneg (inv_nonneg.mpr hmin_pos.le) (norm_nonneg _)
    nlinarith [norm_nonneg dp]
  have hdp_pos : 0 < ‖dp‖ := by
    by_contra h0
    have hdp0 : dp = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg dp))
    have hinn0 : ⟪g, dp⟫ = 0 := by rw [hdp0, inner_zero_right]
    have h1 : lamMax⁻¹ ≤ 0 := by
      have := hray.1; rw [hinn0, zero_div] at this; exact this
    linarith [inv_pos.mpr hmax_pos]
  have hnum_ge : lamMax⁻¹ * ‖g‖ ^ 2 ≤ ⟪g, dp⟫ := by
    have := hlo; rwa [← hinn_eq, ← hinn_eq, real_inner_self_eq_norm_sq] at this
  have hcos : lamMin / lamMax ≤ ⟪g, dp⟫ / (‖g‖ * ‖dp‖) := by
    rw [le_div_iff₀ (mul_pos (norm_pos_iff.mpr hg_lp_ne) hdp_pos)]
    calc (lamMin / lamMax) * (‖g‖ * ‖dp‖)
        ≤ (lamMin / lamMax) * (‖g‖ * (lamMin⁻¹ * ‖g‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_dp_le (norm_nonneg _))
            (by positivity)
      _ = lamMax⁻¹ * ‖g‖ ^ 2 := by field_simp [hmin_pos.ne', hmax_pos.ne']
      _ ≤ ⟪g, dp⟫ := hnum_ge
  exact ⟨hray, hcos⟩

/-- Positive invariance of `{p ∈ priceDomain | m.cost ≤ p}` under `zetaFPIMap` when `ς_* = ∞`. -/
theorem zetaFPIMap_mem_priceDomain_and_cost_le (hς : m.ςStar = ⊤)
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (hcost_le : m.cost ≤ p) :
    m.zetaFPIMap p ∈ m.priceDomain ∧ m.cost ≤ m.zetaFPIMap p := by
  have hpos : ∀ j, 0 < m.zetaMap p j := fun j ↦ by
    have hlam : m.lambdaDiag p j < 0 := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp j
    have hP : 0 < m.choiceProb j p := m.choiceProb_pos_of_mem_priceDomain hm hp j
    have hom : 0 ≤ (m.omegaMat p *ᵥ (p - m.cost)) j := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (m.omegaMat_nonneg hm hl hsneg hp j k) (sub_nonneg.mpr (hcost_le k))
    have hzeta_eq : m.zetaMap p j = (m.omegaMat p *ᵥ (p - m.cost)) j +
        m.choiceProb j p / |m.lambdaDiag p j| := by
      rw [m.zetaMap_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) j,
        abs_of_neg hlam]
      change (∑ x, m.omegaMat p j x * (p x - m.cost x)) - (m.lambdaDiag p j)⁻¹ * m.choiceProb j p =
        (∑ x, m.omegaMat p j x * (p x - m.cost x)) + m.choiceProb j p / (-m.lambdaDiag p j)
      ring
    rw [hzeta_eq]
    exact add_pos_of_nonneg_of_pos hom (div_pos hP (abs_pos.mpr hlam.ne))
  refine ⟨(m.mem_priceDomain_iff).mpr fun j ↦ ⟨?_, by rw [hς]; exact ENNReal.ofReal_lt_top⟩,
    fun j ↦ ?_⟩
  · rw [zetaFPIMap_apply]; linarith [m.cost_nonneg j, hpos j]
  · rw [zetaFPIMap_apply]; linarith [hpos j]

/-- Boundedness of any `ζ`-FPI sequence under `HasBoundedEtaAssump M ε` (`SUBSEC:FPIs`). -/
theorem zetaFPIMap_iterate_bounded {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε)
    {p : ℕ → Fin J → ℝ} (hp : ∀ n, p n ∈ m.priceDomain)
    (hstep : ∀ n, p (n + 1) = m.zetaFPIMap (p n)) :
    Bornology.IsBounded (Set.range p) := by
  obtain ⟨_, hε_pos, _, hLP, hω⟩ := hη
  let B : ℝ := max ‖p 0 - m.cost‖ (M / ε)
  have hB : ∀ n, ‖p n - m.cost‖ ≤ B := fun n ↦ by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [hstep n, zetaFPIMap_def, add_sub_cancel_left]
      have hzeta_le : ‖m.zetaMap (p n)‖ ≤ (1 - ε) * ‖p n - m.cost‖ + M := by
        rw [zetaMap_def]
        have hom : ‖m.omegaMat (p n) *ᵥ (p n - m.cost)‖ ≤ (1 - ε) * ‖p n - m.cost‖ := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
          intro k
          rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
          calc |∑ j : Fin J, m.omegaMat (p n) k j * (p n j - m.cost j)|
              ≤ ∑ j : Fin J, |m.omegaMat (p n) k j| * |p n j - m.cost j| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul]
            _ ≤ ∑ j : Fin J, |m.omegaMat (p n) k j| * ‖p n - m.cost‖ :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (norm_le_pi_norm (p n - m.cost) j) (abs_nonneg _)
            _ = (∑ j : Fin J, |m.omegaMat (p n) k j|) * ‖p n - m.cost‖ :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (1 - ε) * ‖p n - m.cost‖ :=
                mul_le_mul_of_nonneg_right (hω (p n) (hp n) k) (norm_nonneg _)
        exact (norm_sub_le _ _).trans (add_le_add hom (hLP (p n) (hp n)))
      calc ‖m.zetaMap (p n)‖ ≤ (1 - ε) * ‖p n - m.cost‖ + M := hzeta_le
        _ ≤ (1 - ε) * B + M := add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl
        _ = B - (ε * B - M) := by ring
        _ ≤ B := by
          have hMB : M / ε ≤ B := le_max_right _ _
          have hmul : M ≤ ε * B := (div_le_iff₀' hε_pos).mp hMB
          linarith
  rw [isBounded_iff_forall_norm_le]
  refine ⟨B + ‖m.cost‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have htri : ‖p n‖ ≤ ‖p n - m.cost‖ + ‖m.cost‖ := by
    simpa [sub_add_cancel] using norm_add_le (p n - m.cost) m.cost
  linarith [hB n]

end MixedLogitModel

end FixedPointIterations

end Papers.arxiv_1012_5836
end
