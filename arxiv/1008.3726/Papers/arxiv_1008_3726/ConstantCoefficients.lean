module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Hyers–Ulam stability of
second-order linear dynamic equations on time scales", arXiv:1008.3726 (v1),
https://arxiv.org/abs/1008.3726 (Communications in Applied Analysis, Vol. 16, 2012, pp. 281–292).
Original paper copyright (c) 2010 Douglas R. Anderson, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5–6, see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import PaperLib.Analysis.DifferenceEquation.TimeScale.Exponential
public import Papers.arxiv_1008_3726.Defs

/-!
# Hyers–Ulam Stability of Constant-Coefficient Linear Dynamic Equations

This module formalizes Theorems 1.2 and 1.3 of Douglas R. Anderson (`arXiv:1008.3726v1`) on the
Hyers–Ulam stability of homogeneous and inhomogeneous second-order constant-coefficient linear
dynamic equations
`x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)`
on compact time-scale subintervals `[a, b]_𝕋 = T.subinterval a b ha hb hab`, under standard Lean
axioms.

When the characteristic quadratic `λ ^ 2 + α * λ + β = 0` has two distinct strictly positive
real roots `0 < r₁ < r₂` (equivalently `α < 0`, `0 < β`, and `0 < α ^ 2 - 4 * β`), the second-order
operator factors as `(Δ - r₂)(Δ - r₁)`. Applying backward variation of parameters twice along the
derived subinterval `[a, b]_𝕋^κ` yields uniform Hyers–Ulam stability with explicit stability
constant `K = 1 / β = 1 / (r₁ * r₂)` whenever `[a, b]_𝕋^{κ²}` is nonempty and `[a, b]_𝕋^κ`
contains `b` (and with an explicit boundary correction when `b ∉ [a, b]_𝕋^κ`, or `K = 1` when
`[a, b]_𝕋^{κ²} = ∅`).

## Main declarations

* `Papers.arxiv_1008_3726.hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots`: Theorem 1.3 of
  `arXiv:1008.3726v1` (`main.tex:136-142`), establishing Hyers–Ulam stability of the inhomogeneous
  constant-coefficient equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)` on `[a, b]_𝕋`.
* `Papers.arxiv_1008_3726.hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots`: Theorem 1.2 of
  `arXiv:1008.3726v1` (`main.tex:90-92`), establishing Hyers–Ulam stability of the homogeneous
  constant-coefficient equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = 0` on `[a, b]_𝕋`.
* `Papers.arxiv_1008_3726.hyersUlamStabilityConstInhom2_of_discriminant` and
  `Papers.arxiv_1008_3726.hyersUlamStabilityConst2_of_discriminant`: discriminant-criterion
  corollaries under `α < 0`, `0 < β`, and `0 < α ^ 2 - 4 * β`.
* `Papers.arxiv_1008_3726.hyersUlamStabilityConstInhom2_real`,
  `Papers.arxiv_1008_3726.hyersUlamStabilityConst2_real`,
  `Papers.arxiv_1008_3726.hyersUlamStabilityConstInhom2_step`,
  `Papers.arxiv_1008_3726.hyersUlamStabilityConst2_step`,
  `Papers.arxiv_1008_3726.hyersUlamStabilityConstInhom2_int`, and
  `Papers.arxiv_1008_3726.hyersUlamStabilityConst2_int`: canonical specializations to continuous
  ODEs on `ℝ` and uniform forward-difference equations on `hℤ` and `ℤ`.

## Source correspondence

* `arXiv:1008.3726v1`, Section 1:
  - Theorem 1.2 (Constant Coefficients, `main.tex:90-92`, Eq. (1.1) at `main.tex:80-82`):
    `hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots`.
  - Theorem 1.3 (Inhomogeneous with Constant Coefficients, `main.tex:136-142`, Eq. (1.2) at
    `main.tex:130-132`): `hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots`.

## Formalization notes

* `arXiv:1008.3726v1`, Theorem 1.3 (`main.tex:136-142`, Eq. (1.2) at `main.tex:130-132`): when
  `[a, b]_𝕋` has a left-dense point `t ∈ [a, b]_𝕋^{κ²}` whose forward jump `σ_{[a, b]_𝕋}(t)` is
  a left-scattered maximum of `[a, b]_𝕋` (`σ_{[a, b]_𝕋}(t) ∉ [a, b]_𝕋^κ`), a forcing term
  `f ∈ C_rd[a, b]_𝕋` need not remain right-dense continuous on `[a, b]_𝕋^κ` (and no solution
  `u ∈ C_rd^{Δ²}[a, b]_𝕋` need exist; see `Papers.arxiv_1008_3726.Errata`). The theorem holds
  whenever `∀ t ∈ [a, b]_𝕋^{κ²}, σ_{[a, b]_𝕋}(t) ∈ [a, b]_𝕋^κ`, which is automatic on `ℝ`,
  `[a, b]`, `hℤ`, and `ℤ`.
-/

public section

namespace Papers.arxiv_1008_3726

open PaperLib.Analysis
open PaperLib.Analysis.TimeScale

/-! ### 1. Private first-order positive-constant backward stability helpers -/

private lemma continuousWithinAt_of_notMem_kappa {S : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ S) (htκ : t ∉ S.kappa) : ContinuousWithinAt f (S : Set ℝ) t := by
  have hno_hi : ¬ ((S : Set ℝ) ∩ Set.Ioi t).Nonempty := fun hne ↦
    htκ (mem_kappa_iff.mpr ⟨ht, Or.inl hne⟩)
  have hmax : ∀ s ∈ S, s ≤ t := fun s hs ↦ not_lt.mp fun hts ↦ hno_hi ⟨s, hs, hts⟩
  by_cases hlow : ((S : Set ℝ) ∩ Set.Iio t).Nonempty
  · have hrho : S.rho t < t := lt_of_le_of_ne (S.rho_le t) fun heq ↦
      htκ (mem_kappa_iff.mpr ⟨ht, Or.inr (isLeftDense_iff.mpr ⟨ht, hlow, heq⟩)⟩)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦
      ⟨t - S.rho t, sub_pos.mpr hrho, fun s hs hd ↦ ?_⟩
    obtain rfl : s = t := le_antisymm (hmax s hs) (not_lt.mp fun hst ↦ by
      linarith [le_rho_of_lt hs hst, (abs_lt.mp (Real.dist_eq s t ▸ hd)).1])
    simpa using hε
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    obtain rfl : s = t := le_antisymm (hmax s hs) (not_lt.mp fun hst ↦ hlow ⟨s, hs, hst⟩)
    simpa using hε

private lemma kappa_inter_Iio_eq {S : TimeScale} {t : ℝ} (ht : t ∈ S) :
    S.kappa ∩ Set.Iio t = (S : Set ℝ) ∩ Set.Iio t :=
  Set.Subset.antisymm (Set.inter_subset_inter_left _ S.kappa_subset)
    fun _ ⟨hsS, hst⟩ ↦ ⟨mem_kappa_of_lt hsS ht hst, hst⟩

private lemma isRdContinuous_deltaDeriv {S : TimeScale} {g : ℝ → ℝ} (hg : S.IsCrdDelta g) :
    S.IsRdContinuous (S.deltaDeriv g) := by
  refine ⟨fun t ht hσ ↦ ?_, fun t ht hld ↦ ?_⟩
  · by_cases htκ : t ∈ S.kappa
    · have hc := hg.2.1 t htκ hσ
      rwa [ContinuousWithinAt, nhdsWithin_kappa_eq htκ] at hc
    · exact continuousWithinAt_of_notMem_kappa ht htκ
  · by_cases htκ : t ∈ S.kappa
    · rcases hg.2.2 t htκ hld with ⟨L, hL⟩
      rw [kappa_inter_Iio_eq ht] at hL
      exact ⟨L, hL⟩
    · exact ⟨S.deltaDeriv g t,
        (continuousWithinAt_of_notMem_kappa ht htκ).mono Set.inter_subset_left⟩

private lemma vopBackward_const_pos_stab {K : TimeScale} {b₁ c ε : ℝ} (hb₁ : b₁ ∈ K)
    (hc : 0 < c) (hε : 0 ≤ ε) {f g : ℝ → ℝ} (hf : K.IsRdContinuous f) (hg : K.IsCrdDelta g)
    (happrox : ∀ t ∈ K.kappa, |K.deltaDeriv g t - c * g t - f t| ≤ ε) :
    let z := K.vopBackward (fun _ ↦ c) f b₁ (g b₁)
    K.IsCrdDelta z ∧
      (∀ t ∈ K.kappa, K.deltaDeriv z t - c * z t = f t) ∧
      (∀ t ∈ K, t ≤ b₁ → |g t - z t| ≤ (1 / c) * ε) := by
  intro z
  have hc_pos : K.IsPosRegressive (fun _ ↦ c) := isPosRegressive_const_of_nonneg hc.le
  have hc_reg : K.IsRegressive (fun _ ↦ c) := hc_pos.isRegressive
  refine ⟨hc_reg.isCrdDelta_vopBackward hf hb₁ (g b₁), fun t ht ↦ ?_, fun t htK htb ↦ ?_⟩
  · rw [hc_reg.deltaDeriv_vopBackward hf hb₁ ht]
    ring
  · let h : ℝ → ℝ := fun τ ↦ K.deltaDeriv g τ - c * g τ - f τ
    have hh_rd : K.IsRdContinuous h :=
      ((isRdContinuous_deltaDeriv hg).sub (hg.isRdContinuous.const_mul c)).sub hf
    have hg_vop : g t = K.vopBackward (fun _ ↦ c) (fun τ ↦ f τ + h τ) b₁ (g b₁) t :=
      hc_reg.eq_vopBackward_of_deltaDeriv_sub_eq hb₁ hg
        (fun τ _ ↦ by dsimp [h]; ring) htK
    have hker_rd : K.IsRdContinuous (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s)) :=
      isRdContinuous_comp_sigma_of_continuousOn (hc_reg.continuousOn_exp_right htK)
    have hdiff : g t - z t =
        -K.deltaIntegral (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s) * h s) t b₁ := by
      dsimp only [z]
      have hsub_eq :
          (K.exp (fun _ ↦ c) t b₁ * g b₁ -
              K.deltaIntegral (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s) * (f s + h s)) t b₁) -
            (K.exp (fun _ ↦ c) t b₁ * g b₁ -
              K.deltaIntegral (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s) * f s) t b₁) =
          -(K.deltaIntegral (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s) * (f s + h s)) t b₁ -
              K.deltaIntegral (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s) * f s) t b₁) := by ring
      rw [hg_vop, vopBackward_def, vopBackward_def, hsub_eq,
        ← deltaIntegral_sub htK hb₁ (hker_rd.mul (hf.add hh_rd)) (hker_rd.mul hf),
        deltaIntegral_congr_icc htK hb₁ fun s _ ↦ show
          K.exp (fun _ ↦ c) t (K.sigma s) * (f s + h s) -
            K.exp (fun _ ↦ c) t (K.sigma s) * f s =
          K.exp (fun _ ↦ c) t (K.sigma s) * h s by ring]
    have hint_abs : |g t - z t| ≤
        K.deltaIntegral (fun s ↦ |K.exp (fun _ ↦ c) t (K.sigma s) * h s|) t b₁ := by
      rw [hdiff, abs_neg]
      exact abs_deltaIntegral_le htK hb₁ htb (hker_rd.mul hh_rd)
    have hint_mono : K.deltaIntegral (fun s ↦ |K.exp (fun _ ↦ c) t (K.sigma s) * h s|) t b₁ ≤
        K.deltaIntegral (fun s ↦ K.exp (fun _ ↦ c) t (K.sigma s) * ε) t b₁ := by
      refine deltaIntegral_mono_on htK hb₁ htb (hker_rd.mul hh_rd).abs (hker_rd.mul_const ε)
        fun s hs ↦ ?_
      obtain ⟨hsK, _, hsb⟩ := mem_ico_iff.mp hs
      have hsκ : s ∈ K.kappa := mem_kappa_of_lt hsK hb₁ hsb
      rw [abs_mul, abs_of_pos (hc_pos.exp_pos t (K.sigma s))]
      exact mul_le_mul_of_nonneg_left (happrox s hsκ) (hc_pos.exp_pos t (K.sigma s)).le
    rw [deltaIntegral_mul_const] at hint_mono
    exact hint_abs.trans (hint_mono.trans
      (mul_le_mul_of_nonneg_right (deltaIntegral_exp_const_sigma_le_one_div hc htK hb₁) hε))

/-! ### 2. Private derived-domain reduction and subinterval extension helpers -/

private lemma isCrdDelta_kappaTimeScale_of_isCrdDelta2 {S : TimeScale} (hne1 : S.kappa.Nonempty)
    {y : ℝ → ℝ} (hy : S.IsCrdDelta2 y) :
    (S.kappaTimeScale hne1).IsCrdDelta y ∧
      ∀ t ∈ (S.kappaTimeScale hne1).kappa,
        (S.kappaTimeScale hne1).deltaDeriv y t = S.deltaDeriv y t := by
  let K := S.kappaTimeScale hne1
  have hpoint : ∀ t ∈ K.kappa, K.HasDeltaDerivAt y (S.deltaDeriv y t) t := by
    intro t ht
    have ht2 : t ∈ S.kappa2 := by rwa [kappa_kappaTimeScale] at ht
    have htS : t ∈ S := S.kappa2_subset ht2
    by_cases hσ : S.sigma t ∈ S.kappa
    · exact (hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa hne1 htS hσ).mpr
        ((hy.1.deltaDifferentiableAt (S.kappa2_subset_kappa ht2)).hasDeltaDerivAt
          (S.kappa2_subset_kappa ht2))
    · have hnot := sigma_mem_kappa_of_mem_kappa2 ht2
      have hno_hi : ¬ ((K : Set ℝ) ∩ Set.Ioi t).Nonempty := fun hne ↦
        hσ (hnot (Or.inl hne))
      have hsigK : K.sigma t = t := K.sigma_eq_self hno_hi
      have hmax : ∀ s ∈ K, s ≤ t := fun s hs ↦ not_lt.mp fun hts ↦ hno_hi ⟨s, hs, hts⟩
      rw [hasDeltaDerivAt_def]
      intro η hη
      rcases Metric.continuousWithinAt_iff.mp ((hy.2 hne1).continuousOn t ht.1) η hη with
        ⟨δ, hδ, hcont⟩
      refine ⟨δ, hδ, fun s hsK hsd ↦ ?_⟩
      have hst : s ≤ t := hmax s hsK
      let H : ℝ → ℝ := fun τ ↦ y τ - S.deltaDeriv y t * τ
      have hH_cont : ContinuousOn H (K.icc s t) :=
        ((hy.1.continuousOn.mono S.kappa_subset).sub
          (continuousOn_const.mul continuousOn_id)).mono (K.icc_subset s t)
      have hH_diff_y : ∀ τ ∈ K.ico s t,
          K.DeltaDifferentiableAt y τ ∧ K.deltaDeriv y τ = S.deltaDeriv y τ := by
        intro τ hτ
        obtain ⟨hτK, _, hτt⟩ := mem_ico_iff.mp hτ
        have hστ : S.sigma τ ∈ S.kappa :=
          sigma_mem_kappa_of_lt (S.kappa_subset hτK) ht.1 hτt
        have hd := (hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa hne1
          (S.kappa_subset hτK) hστ).mpr
          ((hy.1.deltaDifferentiableAt hτK).hasDeltaDerivAt hτK)
        exact ⟨hd.deltaDifferentiableAt, hd.deltaDeriv_eq (mem_kappa_of_lt hτK ht.1 hτt)⟩
      have hH_diff : ∀ τ ∈ K.ico s t, K.DeltaDifferentiableAt H τ := fun τ hτ ↦
        (hH_diff_y τ hτ).1.sub ((deltaDifferentiableAt_id K τ).const_mul _)
      have hH_le : ∀ τ ∈ K.ico s t, |K.deltaDeriv H τ| ≤ η := by
        intro τ hτ
        obtain ⟨hτK, hsτ, hτt⟩ := mem_ico_iff.mp hτ
        have hτκ : τ ∈ K.kappa := mem_kappa_of_lt hτK ht.1 hτt
        rw [deltaDeriv_sub hτκ (hH_diff_y τ hτ).1 ((deltaDifferentiableAt_id K τ).const_mul _),
          deltaDeriv_const_mul, deltaDeriv_id hτκ, mul_one, (hH_diff_y τ hτ).2]
        have hτd : dist τ t < δ := by
          rw [Real.dist_eq]
          rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hsd
          rw [abs_of_nonpos (sub_nonpos.mpr hτt.le)]
          linarith
        have hc := hcont hτK hτd
        rw [Real.dist_eq] at hc
        exact hc.le
      have hmvt := abs_sub_le_mul_sub_of_abs_deltaDeriv_le hsK ht.1 hst hH_cont hH_diff hH_le
      have hH_eq : H t - H s = (y (K.sigma t) - y s) - S.deltaDeriv y t * (K.sigma t - s) := by
        dsimp [H]; rw [hsigK]; ring
      have hdist_eq : |K.sigma t - s| = t - s := by
        rw [hsigK, abs_of_nonneg (sub_nonneg.mpr hst)]
      rw [hH_eq] at hmvt
      rw [hdist_eq]
      exact hmvt
  have hdd_eq : ∀ t ∈ K.kappa, K.deltaDeriv y t = S.deltaDeriv y t := fun t ht ↦
    (hpoint t ht).deltaDeriv_eq ht
  have hrd : K.IsRdContinuous (S.deltaDeriv y) := (hy.2 hne1).isRdContinuous
  refine ⟨isCrdDelta_iff.mpr ⟨fun t ht ↦ (hpoint t ht).deltaDifferentiableAt,
    fun t ht hσ ↦ ((hrd.1 t ht.1 hσ).mono K.kappa_subset).congr hdd_eq (hdd_eq t ht),
    fun t ht hld ↦ ?_⟩, hdd_eq⟩
  rcases hrd.2 t ht.1 hld with ⟨L, hL⟩
  rw [← kappa_inter_Iio_eq ht.1] at hL
  exact ⟨L, hL.congr' (eventually_nhdsWithin_of_forall fun _ hs ↦ (hdd_eq _ hs.1).symm)⟩

private lemma kappaTimeScale_sup_props {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hne1 : (T.subinterval a b ha hb hab).kappa.Nonempty) :
    let S := T.subinterval a b ha hb hab
    let K := S.kappaTimeScale hne1
    let b₁ := sSup (K : Set ℝ)
    b₁ ∈ K ∧ (∀ t ∈ K, t ≤ b₁) ∧ b₁ ≤ b := by
  intro S K b₁
  have hbdd : BddAbove (K : Set ℝ) :=
    ⟨b, fun _ ht ↦ (mem_icc_iff.mp (S.kappa_subset ht)).2.2⟩
  have hb₁ : b₁ ∈ K := K.isClosed.csSup_mem hne1 hbdd
  exact ⟨hb₁, fun _ ht ↦ le_csSup hbdd ht, (mem_icc_iff.mp (S.kappa_subset hb₁)).2.2⟩

private lemma sigma_sSup_kappa_eq {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hne1 : (T.subinterval a b ha hb hab).kappa.Nonempty)
    (hbκ : b ∉ (T.subinterval a b ha hb hab).kappa) :
    let S := T.subinterval a b ha hb hab
    let K := S.kappaTimeScale hne1
    S.sigma (sSup (K : Set ℝ)) = b := by
  intro S K
  let b₁ := sSup (K : Set ℝ)
  have hbS : b ∈ S := mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩
  obtain ⟨hb₁, hb₁_max, hb₁_le⟩ := kappaTimeScale_sup_props ha hb hab hne1
  have hb₁_lt : b₁ < b := lt_of_le_of_ne hb₁_le fun h ↦ hbκ (by
    dsimp only [b₁] at h; rw [h] at hb₁; exact hb₁)
  refine le_antisymm (S.sigma_le_of_lt hbS hb₁_lt) (not_lt.mp fun hlt ↦ ?_)
  have hle : S.sigma b₁ ≤ b₁ :=
    hb₁_max (S.sigma b₁) (mem_kappa_of_lt (S.sigma_mem (S.kappa_subset hb₁)) hbS hlt)
  have heq : S.sigma b₁ = b₁ := le_antisymm hle (S.le_sigma b₁)
  have hb₁_κ : b₁ ∈ S.kappa := hb₁
  rcases (isRightDense_iff_forall_pos.mp
    (isRightDense_iff.mpr ⟨S.kappa_subset hb₁_κ, ⟨b, hbS, hb₁_lt⟩, heq⟩)).2
    (b - b₁) (sub_pos.mpr hb₁_lt) with ⟨s, hsS, hb₁s, hsb⟩
  have hs_le : s ≤ b₁ := hb₁_max s (mem_kappa_of_lt hsS hbS (by linarith))
  linarith

private lemma extend_from_kappaTimeScale {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hne1 : (T.subinterval a b ha hb hab).kappa.Nonempty)
    {u₀ w : ℝ → ℝ}
    (hu₀ : ((T.subinterval a b ha hb hab).kappaTimeScale hne1).IsCrdDelta u₀)
    (hw : ((T.subinterval a b ha hb hab).kappaTimeScale hne1).IsCrdDelta w)
    (hu₀_eq : ∀ t ∈ ((T.subinterval a b ha hb hab).kappaTimeScale hne1).kappa,
      ((T.subinterval a b ha hb hab).kappaTimeScale hne1).deltaDeriv u₀ t = w t) :
    let S := T.subinterval a b ha hb hab
    let K := S.kappaTimeScale hne1
    let b₁ := sSup (K : Set ℝ)
    ∃ u : ℝ → ℝ,
      S.IsCrdDelta2 u ∧
      (∀ t ∈ S.kappa2, S.deltaDeriv u t = w t) ∧
      (∀ t ∈ S.kappa2, S.deltaDeriv2 u t = K.deltaDeriv w t) ∧
      (∀ t ∈ K, u t = u₀ t) ∧
      u b = u₀ b₁ + (b - b₁) * w b₁ := by
  intro S K b₁
  obtain ⟨hb₁, hb₁_max, hb₁_le⟩ := kappaTimeScale_sup_props ha hb hab hne1
  have hbS : b ∈ S := mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩
  let u : ℝ → ℝ := fun t ↦ if t = b then u₀ b₁ + (b - b₁) * w b₁ else u₀ t
  have hub : u b = u₀ b₁ + (b - b₁) * w b₁ := by simp [u]
  refine ⟨u, ?_⟩
  by_cases hbκ : b ∈ S.kappa
  · have hb_eq : b₁ = b := le_antisymm hb₁_le (hb₁_max b hbκ)
    have hK_eq : K = S := kappaTimeScale_eq_self hne1
      (Set.Subset.antisymm S.kappa_subset fun t ht ↦ mem_kappa_of_le ht hbκ
        (mem_icc_iff.mp ht).2.2)
    have hu_eq : u = u₀ := funext fun t ↦ by
      by_cases htb : t = b
      · subst htb; simp [u, hb_eq]
      · simp [u, htb]
    have hu_crd : K.IsCrdDelta u := by rw [hu_eq]; exact hu₀
    have hκ_eq : K.kappa = (K : Set ℝ) := by
      rw [kappa_kappaTimeScale]
      ext t
      refine ⟨fun ht ↦ S.kappa2_subset_kappa ht, fun ht ↦ ?_⟩
      have hb2 : b ∈ S.kappa2 := by
        have hb_ld : S.IsLeftDense b := by
          rcases hbκ.2 with ⟨w', hw'S, hbt⟩ | hld
          · exact absurd (mem_icc_iff.mp hw'S).2.2 (not_le.mpr (Set.mem_Ioi.mp hbt))
          · exact hld
        rcases isLeftDense_iff_forall_pos.mp hb_ld with ⟨_, hp⟩
        refine ⟨hbκ, Or.inr ⟨hbS, fun δ hδ ↦ ?_⟩⟩
        rcases hp δ hδ with ⟨s, hsS, hds, hsb⟩
        exact ⟨s, mem_kappa_of_lt hsS hbS hsb, hds, hsb⟩
      exact mem_kappa2_of_le (S.kappa_subset ht) hb2 (mem_icc_iff.mp (S.kappa_subset ht)).2.2
    have hdd_eq_K : ∀ t ∈ K.kappa, K.deltaDeriv u t = w t := fun t ht ↦ by
      rw [hu_eq]; exact hu₀_eq t ht
    refine ⟨⟨hK_eq ▸ hu_crd, fun h ↦ ?_⟩,
      fun t ht ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ congrFun hu_eq t, hub⟩
    · have hsub : h = hne1 := Subsingleton.elim _ _
      subst hsub
      exact hw.congr fun t ht ↦ by
        have h1 : S.deltaDeriv u t = K.deltaDeriv u t := by rw [← hK_eq]
        exact (h1.trans (hdd_eq_K t (hκ_eq ▸ ht))).symm
    · have htK : t ∈ K.kappa := by rwa [kappa_kappaTimeScale]
      have h1 : S.deltaDeriv u t = K.deltaDeriv u t := by rw [← hK_eq]
      exact h1.trans (hdd_eq_K t htK)
    · rw [deltaDeriv2_eq_of_nonempty hne1]
      exact deltaDeriv_congr_of_eqOn fun τ hτ ↦ by
        have h1 : S.deltaDeriv u τ = K.deltaDeriv u τ := by rw [← hK_eq]
        exact h1.trans (hdd_eq_K τ (hκ_eq ▸ hτ))
  · have hb₁_lt : b₁ < b := lt_of_le_of_ne hb₁_le fun heq ↦ hbκ (heq ▸ hb₁)
    have hu_on_K : ∀ t ∈ K, u t = u₀ t := fun t ht ↦ by
      have htb : t ≠ b := (lt_of_le_of_lt (hb₁_max t ht) hb₁_lt).ne
      simp [u, htb]
    have hσ_b₁ : S.sigma b₁ = b := sigma_sSup_kappa_eq ha hb hab hne1 hbκ
    have hrs_b₁ : S.IsRightScattered b₁ := by
      rw [isRightScattered_iff, hσ_b₁]; exact hb₁_lt
    have hμ_b₁ : S.mu b₁ = b - b₁ := by rw [mu_def, hσ_b₁]
    have hu_cont_b₁ : ContinuousWithinAt u (S : Set ℝ) b₁ := by
      have hnhds : nhdsWithin b₁ (S : Set ℝ) = nhdsWithin b₁ (K : Set ℝ) := by
        refine le_antisymm ?_ (nhdsWithin_mono b₁ S.kappa_subset)
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hb₁_lt))]
        exact nhdsWithin_mono b₁ fun s ⟨hsI, hsS⟩ ↦ mem_kappa_of_lt hsS hbS hsI
      rw [ContinuousWithinAt, hnhds]
      exact (hu₀.continuousOn b₁ hb₁).congr (fun s hs ↦ hu_on_K s hs) (hu_on_K b₁ hb₁)
    have hdd_eq_K : ∀ t ∈ K, t < b₁ → S.deltaDeriv u t = K.deltaDeriv u₀ t := by
      intro t ht htb₁
      have hσt : S.sigma t ∈ S.kappa :=
        sigma_mem_kappa_of_lt (S.kappa_subset ht) hb₁ htb₁
      have htκ : t ∈ K.kappa := mem_kappa_of_lt ht hb₁ htb₁
      have hev : u =ᶠ[nhdsWithin t (S : Set ℝ)] u₀ := by
        rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨b - t, sub_pos.mpr (htb₁.trans hb₁_lt), fun s ⟨hd, hsS⟩ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hd
        have hsb : s < b := by linarith [(abs_lt.mp hd).2]
        exact hu_on_K s (mem_kappa_of_lt hsS hbS hsb)
      have h1 : S.HasDeltaDerivAt u (K.deltaDeriv u₀ t) t := by
        have hd := (hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa hne1
          (S.kappa_subset ht) hσt).mp ((hu₀.deltaDifferentiableAt htκ).hasDeltaDerivAt htκ)
        exact hd.congr_of_eventuallyEq hev.symm (hu_on_K (S.sigma t) hσt).symm
      exact h1.deltaDeriv_eq ht
    have hdd_eq_w : Set.EqOn (S.deltaDeriv u) w (K : Set ℝ) := by
      intro t ht
      rcases lt_or_eq_of_le (hb₁_max t ht) with htb₁ | rfl
      · exact (hdd_eq_K t ht htb₁).trans (hu₀_eq t (mem_kappa_of_lt ht hb₁ htb₁))
      · rw [deltaDeriv_of_isRightScattered (S.kappa_subset hb₁) hrs_b₁ hu_cont_b₁,
          hσ_b₁, hμ_b₁, hub, hu_on_K b₁ hb₁]
        have hne : b - b₁ ≠ 0 := (sub_pos.mpr hb₁_lt).ne'
        change (u₀ b₁ + (b - b₁) * w b₁ - u₀ b₁) / (b - b₁) = w b₁
        field_simp
        ring
    have hu_diff : ∀ t ∈ S.kappa, S.DeltaDifferentiableAt u t := by
      intro t ht
      rcases lt_or_eq_of_le (hb₁_max t ht) with htb₁ | rfl
      · have hσt : S.sigma t ∈ S.kappa :=
          sigma_mem_kappa_of_lt (S.kappa_subset ht) hb₁ htb₁
        have htκ : t ∈ K.kappa := mem_kappa_of_lt ht hb₁ htb₁
        have hev : u =ᶠ[nhdsWithin t (S : Set ℝ)] u₀ := by
          rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
          refine ⟨b - t, sub_pos.mpr (htb₁.trans hb₁_lt), fun s ⟨hd, hsS⟩ ↦ ?_⟩
          rw [Metric.mem_ball, Real.dist_eq] at hd
          have hsb : s < b := by linarith [(abs_lt.mp hd).2]
          exact hu_on_K s (mem_kappa_of_lt hsS hbS hsb)
        have hd := (hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa hne1
          (S.kappa_subset ht) hσt).mp ((hu₀.deltaDifferentiableAt htκ).hasDeltaDerivAt htκ)
        exact ⟨K.deltaDeriv u₀ t, hd.congr_of_eventuallyEq hev.symm
          (hu_on_K (S.sigma t) hσt).symm⟩
      · exact (hasDeltaDerivAt_of_isRightScattered hrs_b₁ hu_cont_b₁).deltaDifferentiableAt
    have hrd_w : K.IsRdContinuous w := hw.isRdContinuous
    have hu_crd : S.IsCrdDelta u := by
      refine isCrdDelta_iff.mpr ⟨hu_diff, fun t ht hσ ↦ ?_, fun t ht hld ↦ ?_⟩
      · have htb₁ : t < b₁ := lt_of_le_of_ne (hb₁_max t ht) fun heq ↦
          hb₁_lt.ne (by rw [heq, hσ_b₁] at hσ; exact hσ.symm)
        have hσK : K.sigma t = t := by
          rw [sigma_kappaTimeScale_of_mem_kappa hne1 (S.kappa_subset ht) (hσ.symm ▸ ht), hσ]
        exact (hrd_w.1 t ht hσK).congr (fun _ hτ ↦ hdd_eq_w hτ) (hdd_eq_w ht)
      · have hldK : K.IsLeftDense t := by
          refine isLeftDense_iff_forall_pos.mpr ⟨ht, fun δ hδ ↦ ?_⟩
          rcases (isLeftDense_iff_forall_pos.mp hld).2 δ hδ with ⟨s, hsS, hds, hst⟩
          exact ⟨s, mem_kappa_of_lt hsS hbS
            (hst.trans_le ((hb₁_max t ht).trans hb₁_lt.le)), hds, hst⟩
        rcases hrd_w.2 t ht hldK with ⟨L, hL⟩
        have hsub_io : S.kappa ∩ Set.Iio t = (K : Set ℝ) ∩ Set.Iio t := rfl
        rw [hsub_io]
        exact ⟨L, hL.congr' (eventually_nhdsWithin_of_forall fun _ hs ↦
          (hdd_eq_w hs.1).symm)⟩
    have hdd_crd : K.IsCrdDelta (S.deltaDeriv u) := hw.congr hdd_eq_w.symm
    refine ⟨⟨hu_crd, fun h ↦ ?_⟩,
      fun t ht ↦ hdd_eq_w (S.kappa2_subset_kappa ht),
      fun t _ ↦ ?_, hu_on_K, hub⟩
    · have hsub : h = hne1 := Subsingleton.elim _ _
      subst hsub
      exact hdd_crd
    · rw [deltaDeriv2_eq_of_nonempty hne1]
      exact deltaDeriv_congr_of_eqOn hdd_eq_w

/-! ### 3. Theorems 1.2 and 1.3 (Constant Coefficients) -/

private theorem hyersUlamStabilityConstInhom2_of_kappaTimeScale
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) {f : ℝ → ℝ}
    (hfK : ∀ h : (T.subinterval a b ha hb hab).kappa.Nonempty,
      ((T.subinterval a b ha hb hab).kappaTimeScale h).IsRdContinuous f) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f := by
  let S := T.subinterval a b ha hb hab
  have hbS : b ∈ S := mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩
  by_cases hemp : S.kappa2 = ∅
  · exact hasHyersUlamStabilityConstInhom2_of_kappa2_eq_empty α β f hemp
  · have hne2 : S.kappa2.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hne1 : S.kappa.Nonempty := hne2.mono S.kappa2_subset_kappa
    let K := S.kappaTimeScale hne1
    let b₁ := sSup (K : Set ℝ)
    obtain ⟨hb₁, hb₁_max, hb₁_le⟩ := kappaTimeScale_sup_props ha hb hab hne1
    rcases hroots.exists_lt with ⟨r₁, hr₁, r₂, hr₂, -, -, -, hsum, hprod⟩
    have hβ : 0 < β := hprod ▸ mul_pos hr₁ hr₂
    have hK_pos : 0 < 1 / β + 2 * (b - b₁) / r₂ := by
      have h1 : 0 < 1 / β := one_div_pos.mpr hβ
      have h2 : 0 ≤ 2 * (b - b₁) / r₂ := div_nonneg (by linarith) hr₂.le
      linarith
    rw [hasHyersUlamStabilityConstInhom2_iff]
    refine ⟨1 / β + 2 * (b - b₁) / r₂, hK_pos, fun ε hε y hy happrox ↦ ?_⟩
    obtain ⟨hyK, hyK_dd⟩ := isCrdDelta_kappaTimeScale_of_isCrdDelta2 hne1 hy
    let g : ℝ → ℝ := fun t ↦ S.deltaDeriv y t - r₁ * y t
    have hg : K.IsCrdDelta g := (hy.2 hne1).sub (hyK.const_mul r₁)
    have hg_approx : ∀ t ∈ K.kappa, |K.deltaDeriv g t - r₂ * g t - f t| ≤ ε := by
      intro t ht
      have ht2 : t ∈ S.kappa2 := by rwa [kappa_kappaTimeScale] at ht
      have hdd : K.deltaDeriv g t = S.deltaDeriv2 y t - r₁ * S.deltaDeriv y t := by
        rw [deltaDeriv_sub ht ((hy.2 hne1).deltaDifferentiableAt ht)
          ((hyK.const_mul r₁).deltaDifferentiableAt ht),
          deltaDeriv_const_mul, hyK_dd t ht, deltaDeriv2_eq_of_nonempty hne1]
      have hid : K.deltaDeriv g t - r₂ * g t - f t =
          S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t - f t := by
        rw [hdd]
        dsimp [g]
        linear_combination -(S.deltaDeriv y t) * hsum + (y t) * hprod
      rw [hid]
      exact happrox t ht2
    let z := K.vopBackward (fun _ ↦ r₂) f b₁ (g b₁)
    obtain ⟨hz, hz_eq, hz_bound⟩ :=
      vopBackward_const_pos_stab hb₁ hr₂ hε.le (hfK hne1) hg hg_approx
    have hy_approx : ∀ t ∈ K.kappa, |K.deltaDeriv y t - r₁ * y t - z t| ≤ (1 / r₂) * ε := by
      intro t ht
      rw [hyK_dd t ht]
      exact hz_bound t ht.1 (hb₁_max t ht.1)
    let u₀ := K.vopBackward (fun _ ↦ r₁) z b₁ (y b₁)
    obtain ⟨hu₀, hu₀_eq, hu₀_bound⟩ :=
      vopBackward_const_pos_stab hb₁ hr₁ (mul_nonneg (one_div_nonneg.mpr hr₂.le) hε.le)
        hz.isRdContinuous hyK hy_approx
    have hu₀_eq' : ∀ t ∈ K.kappa, K.deltaDeriv u₀ t = (fun τ ↦ r₁ * u₀ τ + z τ) t := by
      intro t ht
      linarith [hu₀_eq t ht]
    obtain ⟨u, hu_crd2, hu_dd1, hu_dd2, hu_on_K, hub⟩ :=
      extend_from_kappaTimeScale ha hb hab hne1 hu₀ ((hu₀.const_mul r₁).add hz) hu₀_eq'
    refine ⟨u, hu_crd2, fun t ht ↦ ?_, fun t ht_icc ↦ ?_⟩
    · have htK : t ∈ K.kappa := by rwa [kappa_kappaTimeScale]
      rw [hu_dd1 t ht, hu_dd2 t ht,
        deltaDeriv_add htK ((hu₀.const_mul r₁).deltaDifferentiableAt htK)
          (hz.deltaDifferentiableAt htK),
        deltaDeriv_const_mul, hu₀_eq' t htK, hu_on_K t htK.1]
      have hz_t : K.deltaDeriv z t = r₂ * z t + f t := by linarith [hz_eq t htK]
      have hα : α = -(r₁ + r₂) := by linarith
      rw [hz_t, ← hprod, hα]
      ring
    · have htS : t ∈ S := ht_icc
      by_cases htb : t = b
      · by_cases hbκ : b ∈ S.kappa
        · have hb_eq : b₁ = b := le_antisymm hb₁_le (hb₁_max b hbκ)
          have h1 : |y b - u₀ b| ≤ (1 / β) * ε := by
            have hle := hu₀_bound b hbκ (hb₁_max b hbκ)
            have hprod_eq : (1 / r₁) * ((1 / r₂) * ε) = (1 / β) * ε := by
              rw [← hprod]; field_simp
            rwa [hprod_eq] at hle
          rw [htb, hu_on_K b hbκ, hb_eq]
          have h0 : (0 : ℝ) ≤ 2 * (b - b) / r₂ := by simp
          exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h0) hε.le)
        · have hy_jump : y b = y b₁ + (b - b₁) * S.deltaDeriv y b₁ := by
            have hσ_b₁ : S.sigma b₁ = b := sigma_sSup_kappa_eq ha hb hab hne1 hbκ
            have h := (hy.1.deltaDifferentiableAt hb₁).sigma_apply (S.kappa_subset hb₁)
            rw [hσ_b₁, mu_def, hσ_b₁] at h
            linarith
          have h1 : |y b₁ - u₀ b₁| ≤ (1 / β) * ε := by
            have hle := hu₀_bound b₁ hb₁ le_rfl
            have hprod_eq : (1 / r₁) * ((1 / r₂) * ε) = (1 / β) * ε := by
              rw [← hprod]; field_simp
            rwa [hprod_eq] at hle
          have h2 : |g b₁ - z b₁| ≤ (1 / r₂) * ε := hz_bound b₁ hb₁ le_rfl
          have hid : y b - u b =
              (y b₁ - u₀ b₁) + (b - b₁) * ((g b₁ - z b₁) + r₁ * (y b₁ - u₀ b₁)) := by
            rw [hy_jump, hub]
            dsimp only [b₁, z, u₀, g]
            ring
          rw [htb, hid]
          calc
            |(y b₁ - u₀ b₁) + (b - b₁) * ((g b₁ - z b₁) + r₁ * (y b₁ - u₀ b₁))|
              ≤ |y b₁ - u₀ b₁| + |(b - b₁) * ((g b₁ - z b₁) + r₁ * (y b₁ - u₀ b₁))| :=
                abs_add_le _ _
            _ = |y b₁ - u₀ b₁| + (b - b₁) * |(g b₁ - z b₁) + r₁ * (y b₁ - u₀ b₁)| := by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb₁_le)]
            _ ≤ |y b₁ - u₀ b₁| + (b - b₁) * (|g b₁ - z b₁| + r₁ * |y b₁ - u₀ b₁|) := by
                gcongr
                exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr₁])
            _ ≤ (1 / β) * ε + (b - b₁) * ((1 / r₂) * ε + r₁ * ((1 / β) * ε)) := by
                gcongr
            _ = (1 / β + 2 * (b - b₁) / r₂) * ε := by
                rw [← hprod]; field_simp; ring
      · have htK : t ∈ K := mem_kappa_of_lt htS hbS
          (lt_of_le_of_ne (mem_icc_iff.mp ht_icc).2.2 htb)
        rw [hu_on_K t htK]
        have h1 : |y t - u₀ t| ≤ (1 / β) * ε := by
          have hle := hu₀_bound t htK (hb₁_max t htK)
          have hprod_eq : (1 / r₁) * ((1 / r₂) * ε) = (1 / β) * ε := by
            rw [← hprod]; field_simp
          rwa [hprod_eq] at hle
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg (by linarith) hr₂.le)) hε.le)

/-- **Theorem 1.3** (`arXiv:1008.3726v1`, `main.tex:136-142`, Eq. (1.2) at `main.tex:130-132`): if
the characteristic equation `λ ^ 2 + α * λ + β = 0` has two distinct positive real roots,
`f ∈ C_rd[a, b]_𝕋`, and the forward jump `σ` maps `[a, b]_𝕋^{κ²}` into `[a, b]_𝕋^κ`, then the
inhomogeneous constant-coefficient linear dynamic equation
`x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)` has Hyers–Ulam stability on `[a, b]_𝕋`. -/
theorem hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β)
    {f : ℝ → ℝ} (hf : (T.subinterval a b ha hb hab).IsRdContinuous f)
    (hσ : ∀ t ∈ (T.subinterval a b ha hb hab).kappa2,
      (T.subinterval a b ha hb hab).sigma t ∈ (T.subinterval a b ha hb hab).kappa) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f :=
  hyersUlamStabilityConstInhom2_of_kappaTimeScale T ha hb hab hroots
    fun h ↦ hf.kappaTimeScale h hσ

/-- **Theorem 1.2** (`arXiv:1008.3726v1`, `main.tex:90-92`, Eq. (1.1) at `main.tex:80-82`): if the
characteristic equation `λ ^ 2 + α * λ + β = 0` has two distinct positive real roots, then the
homogeneous constant-coefficient linear dynamic equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = 0`
has Hyers–Ulam stability on `[a, b]_𝕋`. -/
theorem hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) :
    HasHyersUlamStabilityConst2 T ha hb hab α β :=
  (hasHyersUlamStabilityConstInhom2_zero_iff ha hb hab α β).mp
    (hyersUlamStabilityConstInhom2_of_kappaTimeScale T ha hb hab hroots
      fun _ ↦ isRdContinuous_const _ 0)

/-! ### 4. Discriminant corollaries and canonical time-scale specializations -/

/-- Discriminant form of Theorem 1.3: when `α < 0`, `0 < β`, and `0 < α ^ 2 - 4 * β`, the
inhomogeneous constant-coefficient equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)` has
Hyers–Ulam stability on `[a, b]_𝕋`. -/
theorem hyersUlamStabilityConstInhom2_of_discriminant
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β) (hdisc : 0 < α ^ 2 - 4 * β)
    {f : ℝ → ℝ} (hf : (T.subinterval a b ha hb hab).IsRdContinuous f)
    (hσ : ∀ t ∈ (T.subinterval a b ha hb hab).kappa2,
      (T.subinterval a b ha hb hab).sigma t ∈ (T.subinterval a b ha hb hab).kappa) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f :=
  hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots T ha hb hab
    (hasTwoDistinctPosRoots_iff_discriminant.mpr ⟨hα, hβ, hdisc⟩) hf hσ

/-- Discriminant form of Theorem 1.2: when `α < 0`, `0 < β`, and `0 < α ^ 2 - 4 * β`, the
homogeneous constant-coefficient equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = 0` has
Hyers–Ulam stability on `[a, b]_𝕋`. -/
theorem hyersUlamStabilityConst2_of_discriminant
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β) (hdisc : 0 < α ^ 2 - 4 * β) :
    HasHyersUlamStabilityConst2 T ha hb hab α β :=
  hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots T ha hb hab
    (hasTwoDistinctPosRoots_iff_discriminant.mpr ⟨hα, hβ, hdisc⟩)

private lemma sigma_mem_kappa_subinterval_real {a b : ℝ} (hab : a ≤ b) :
    ∀ t ∈ (real.subinterval a b (mem_real a) (mem_real b) hab).kappa2,
      (real.subinterval a b (mem_real a) (mem_real b) hab).sigma t ∈
        (real.subinterval a b (mem_real a) (mem_real b) hab).kappa := by
  let S := real.subinterval a b (mem_real a) (mem_real b) hab
  intro t ht
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [kappa2_subinterval_self] at ht
  · have hS_eq : S = iccSpan a b hab := TimeScale.ext (by simp [S, icc_def])
    have hκ : S.kappa = (S : Set ℝ) := by
      rw [hS_eq, kappa_iccSpan hlt, coe_iccSpan]
    exact sigma_mem_kappa_of_kappa_eq_self hκ t ht

/-- Continuous ODE specialization (`𝕋 = ℝ`) of Theorem 1.3: on `[a, b] ⊆ ℝ`, if
`λ ^ 2 + α * λ + β = 0` has two distinct positive real roots and `f` is continuous on `[a, b]`,
then `x''(t) + α * x'(t) + β * x(t) = f(t)` has Hyers–Ulam stability on `[a, b]`. -/
theorem hyersUlamStabilityConstInhom2_real {a b : ℝ} (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    HasHyersUlamStabilityConstInhom2 real (mem_real a) (mem_real b) hab α β f := by
  have hf_rd : (real.subinterval a b (mem_real a) (mem_real b) hab).IsRdContinuous f := by
    have hcoe : ((real.subinterval a b (mem_real a) (mem_real b) hab : TimeScale) : Set ℝ) =
        Set.Icc a b := by simp [icc_def]
    exact isRdContinuous_of_continuousOn (hcoe.symm ▸ hf)
  exact hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots real
    (mem_real a) (mem_real b) hab hroots hf_rd (sigma_mem_kappa_subinterval_real hab)

/-- Continuous ODE specialization (`𝕋 = ℝ`) of Theorem 1.2: on `[a, b] ⊆ ℝ`, if
`λ ^ 2 + α * λ + β = 0` has two distinct positive real roots, then
`x''(t) + α * x'(t) + β * x(t) = 0` has Hyers–Ulam stability on `[a, b]`. -/
theorem hyersUlamStabilityConst2_real {a b : ℝ} (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) :
    HasHyersUlamStabilityConst2 real (mem_real a) (mem_real b) hab α β :=
  hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots real (mem_real a) (mem_real b) hab hroots

private lemma isRdContinuous_subinterval_step {h a b : ℝ} (hh : 0 < h)
    (ha : a ∈ step h hh) (hb : b ∈ step h hh) (hab : a ≤ b) (f : ℝ → ℝ) :
    ((step h hh).subinterval a b ha hb hab).IsRdContinuous f := by
  let S := (step h hh).subinterval a b ha hb hab
  have hcont : ContinuousOn f (S : Set ℝ) := by
    intro t ht
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨h, hh, fun s hs hd ↦ ?_⟩
    rcases (mem_subinterval_iff.mp ht).1 with ⟨n, rfl⟩
    rcases (mem_subinterval_iff.mp hs).1 with ⟨m, rfl⟩
    rw [Real.dist_eq] at hd ⊢
    have hsub : |(m : ℝ) * h - (n : ℝ) * h| = ((|m - n| : ℤ) : ℝ) * h := by
      have h1 : (m : ℝ) * h - (n : ℝ) * h = ((m - n : ℤ) : ℝ) * h := by push_cast; ring
      rw [h1, abs_mul, abs_of_pos hh]
      norm_cast
    rw [hsub] at hd
    have hlt : |m - n| < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith : ((|m - n| : ℤ) : ℝ) * h < 1 * h) hh.le
    rw [abs_lt] at hlt
    obtain rfl : m = n := by omega
    simpa using hε
  exact isRdContinuous_of_continuousOn hcont

/-- Uniform difference-equation specialization (`𝕋 = hℤ`, `h > 0`) of Theorem 1.3: on `[a, b]_{hℤ}`,
if `λ ^ 2 + α * λ + β = 0` has two distinct positive real roots, then for every `f : ℝ → ℝ`,
`x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)` has Hyers–Ulam stability on `[a, b]_{hℤ}`. -/
theorem hyersUlamStabilityConstInhom2_step {h a b : ℝ} (hh : 0 < h)
    (ha : a ∈ step h hh) (hb : b ∈ step h hh) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) (f : ℝ → ℝ) :
    HasHyersUlamStabilityConstInhom2 (step h hh) ha hb hab α β f :=
  hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots (step h hh) ha hb hab hroots
    (isRdContinuous_subinterval_step hh ha hb hab f)
    (sigma_mem_kappa_subinterval_step hh ha hb hab)

/-- Uniform difference-equation specialization (`𝕋 = hℤ`, `h > 0`) of Theorem 1.2: on `[a, b]_{hℤ}`,
if `λ ^ 2 + α * λ + β = 0` has two distinct positive real roots, then
`x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = 0` has Hyers–Ulam stability on `[a, b]_{hℤ}`. -/
theorem hyersUlamStabilityConst2_step {h a b : ℝ} (hh : 0 < h)
    (ha : a ∈ step h hh) (hb : b ∈ step h hh) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) :
    HasHyersUlamStabilityConst2 (step h hh) ha hb hab α β :=
  hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots (step h hh) ha hb hab hroots

/-- Forward difference-equation specialization (`𝕋 = ℤ`) of Theorem 1.3. -/
theorem hyersUlamStabilityConstInhom2_int {a b : ℝ}
    (ha : a ∈ int) (hb : b ∈ int) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) (f : ℝ → ℝ) :
    HasHyersUlamStabilityConstInhom2 int ha hb hab α β f :=
  hyersUlamStabilityConstInhom2_step zero_lt_one ha hb hab hroots f

/-- Forward difference-equation specialization (`𝕋 = ℤ`) of Theorem 1.2. -/
theorem hyersUlamStabilityConst2_int {a b : ℝ}
    (ha : a ∈ int) (hb : b ∈ int) (hab : a ≤ b)
    {α β : ℝ} (hroots : HasTwoDistinctPosRoots α β) :
    HasHyersUlamStabilityConst2 int ha hb hab α β :=
  hyersUlamStabilityConst2_step zero_lt_one ha hb hab hroots

end Papers.arxiv_1008_3726
