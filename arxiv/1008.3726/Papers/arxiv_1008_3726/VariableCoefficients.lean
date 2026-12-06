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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hyers–Ulam Stability of Variable-Coefficient Linear Dynamic Equations

This module formalizes Douglas R. Anderson's Hyers–Ulam stability theorems for first- and
second-order linear dynamic equations with variable coefficients on a compact time-scale
subinterval `[a, b]_𝕋 = T.subinterval a b ha hb hab` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1008_3726.hyersUlamStabilityVar1_of_bddAbove_duhamel`: Lemma 1.4
  (`main.tex:152-162`, Eq. (1.5) at `main.tex:156-158`), establishing Hyers–Ulam stability of the
  first-order variable-coefficient dynamic equation `x^Δ(t) - d(t) * x(t) - f(t) = 0` on
  `[a, b]_𝕋` whenever `d, f ∈ C_rd([a, b]_𝕋)`, `d` is regressive on `[a, b]_𝕋`, and the Duhamel
  factor `|e_d(t, a)| * ∫_a^t |e_d(a, σ(s))| Δs` is bounded above on `[a, b]_𝕋`.
* `Papers.arxiv_1008_3726.hyersUlamStabilityVar1_of_isRegressive`: compact-interval
  corollary discharging the Duhamel supremum bound via
  `PaperLib.Analysis.TimeScale.IsRegressive.bddAbove_duhamel`, with specialization
  `hyersUlamStabilityVar1_real`.
* `Papers.arxiv_1008_3726.hyersUlamStabilityVar2_of_riccati_of_bddAbove`: Theorem 1.5
  (`main.tex:187-199`, Eq. (1.4) at `main.tex:145-147`, Eqs. (1.6)–(1.7) at `main.tex:191-197`),
  establishing Hyers–Ulam stability of the inhomogeneous second-order variable-coefficient dynamic
  equation `x^{ΔΔ}(t) + p(t) * x^Δ(t) + q(t) * x(t) = f(t)` on `[a, b]_𝕋` via Riccati
  factorization `z^Δ(t) + p(t) * z(t) - z(t) * z(σ(t)) = q(t)` and cascaded first-order variation
  of parameters.
* `Papers.arxiv_1008_3726.hyersUlamStabilityVar2_of_riccati` and
  `Papers.arxiv_1008_3726.hyersUlamStabilityVar2_of_riccati_of_kappa_eq_self`: compact-interval
  corollaries discharging both Duhamel bounds automatically.
* `Papers.arxiv_1008_3726.hasHyersUlamStabilityVar2_euler_witness` and
  `Papers.arxiv_1008_3726.hasHyersUlamStabilityVar2_euler_hom_witness`: concrete non-vacuous
  variable-coefficient stability witnesses on `[0, 1]_ℝ` (`q(t) = -2 / (t + 1)^2`,
  `z(t) = 1 / (t + 1)`).

## Source correspondence

* `arXiv:1008.3726v1`, Section 1:
  - Lemma 1.4 (`main.tex:152-162`, Eq. (1.5) at `main.tex:156-158`):
    `hyersUlamStabilityVar1_of_bddAbove_duhamel`, `hyersUlamStabilityVar1_of_isRegressive`.
  - Theorem 1.5 (`main.tex:187-199`, Eq. (1.4) at `main.tex:145-147`, Eqs. (1.6)–(1.7) at
    `main.tex:191-197`):
    `hyersUlamStabilityVar2_of_riccati_of_bddAbove`, `hyersUlamStabilityVar2_of_riccati`.

## Formalization notes

* `arXiv:1008.3726v1`, Theorem 1.5 (`main.tex:187-199`, Eq. (1.4) at `main.tex:145-147`): when
  `[a, b]_𝕋` has a left-dense point `t ∈ [a, b]_𝕋^{κ²}` whose forward jump `σ_{[a, b]_𝕋}(t)` is
  a left-scattered maximum of `[a, b]_𝕋` (`σ_{[a, b]_𝕋}(t) ∉ [a, b]_𝕋^κ`), an inhomogeneous
  forcing term `f ∈ C_rd[a, b]_𝕋` need not remain right-dense continuous on `[a, b]_𝕋^κ` (see
  `Papers.arxiv_1008_3726.Errata`). Theorem 1.5 holds whenever
  `∀ t ∈ [a, b]_𝕋^{κ²}, σ_{[a, b]_𝕋}(t) ∈ [a, b]_𝕋^κ`.
-/

public section

namespace Papers.arxiv_1008_3726

open PaperLib.Analysis
open PaperLib.Analysis.TimeScale

/-! ### 1. First-order Duhamel variation-of-parameters error bounds -/

/-- Pointwise Duhamel error estimate for the forward variation-of-parameters operator: if
`d ∈ ℛ(S, ℝ)`, `f ∈ C_rd(S)`, `a ≤ t` in `S`, and `g ∈ C_rd^Δ(S)` satisfies
`|g^Δ(s) - d(s) g(s) - f(s)| ≤ ε` for all `s ∈ S.ico a t`, then
`|g(t) - S.vopForward d f a (g a) t| ≤ (|S.exp d t a| * ∫_a^t |S.exp d a (S.sigma s)| Δs) * ε`. -/
private lemma abs_vopForward_sub_le {S : TimeScale} {d f : ℝ → ℝ}
    (hd : S.IsRegressive d) (hf : S.IsRdContinuous f)
    {a t ε : ℝ} (ha : a ∈ S) (ht : t ∈ S) (hat : a ≤ t)
    {g : ℝ → ℝ} (hg : S.IsCrdDelta g)
    (happrox : ∀ s ∈ S.ico a t, |S.deltaDeriv g s - d s * g s - f s| ≤ ε) :
    |g t - S.vopForward d f a (g a) t| ≤
      (|S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) * ε := by
  rcases hg.exists_isRdContinuous_eqOn_ico ha ht hat with ⟨g', hg', hg'_eq⟩
  let ℓ : ℝ → ℝ := fun s ↦ S.deltaDeriv g s - d s * g s - f s
  let ℓ' : ℝ → ℝ := fun s ↦ g' s - d s * g s - f s
  have hℓ'_rd : S.IsRdContinuous ℓ' := (hg'.sub (hd.isRdContinuous.mul hg.isRdContinuous)).sub hf
  have hℓ_eq : Set.EqOn ℓ ℓ' (S.ico a t) := fun s hs ↦ by
    dsimp [ℓ, ℓ']
    rw [hg'_eq hs]
  have hℓ'_le : ∀ s ∈ S.ico a t, |ℓ' s| ≤ ε := fun s hs ↦ by
    rw [← hℓ_eq hs]
    exact happrox s hs
  have hg_eq : g t = S.vopForward d (fun s ↦ f s + ℓ s) a (g a) t :=
    hd.eq_vopForward_of_deltaDeriv_sub_eq ha hg (fun s _ ↦ by dsimp [ℓ]; ring) ht
  have hkernel_rd : S.IsRdContinuous (fun s ↦ S.exp d a (S.sigma s)) :=
    isRdContinuous_comp_sigma_of_continuousOn (hd.continuousOn_exp_right ha)
  have hint_congr :
      S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * (f s + ℓ s)) a t =
        S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * f s) a t +
          S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * ℓ' s) a t := by
    have h1 :
        S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * (f s + ℓ s)) a t =
          S.deltaIntegral
            (fun s ↦ S.exp d a (S.sigma s) * f s + S.exp d a (S.sigma s) * ℓ' s) a t :=
      deltaIntegral_congr_ico ha hat fun s hs ↦ by rw [hℓ_eq hs]; ring
    rw [h1, deltaIntegral_add ha ht (hkernel_rd.mul hf) (hkernel_rd.mul hℓ'_rd)]
  have hdiff : g t - S.vopForward d f a (g a) t =
      S.exp d t a * S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * ℓ' s) a t := by
    rw [hg_eq, vopForward_eq_mul hd ha ht, vopForward_eq_mul hd ha ht, hint_congr]
    ring
  have habs_int :
      |S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * ℓ' s) a t| ≤
        S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t * ε := by
    calc
      |S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * ℓ' s) a t|
        ≤ S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s) * ℓ' s|) a t :=
          abs_deltaIntegral_le ha ht hat (hkernel_rd.mul hℓ'_rd)
      _ ≤ S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)| * ε) a t :=
          deltaIntegral_mono_on ha ht hat (hkernel_rd.mul hℓ'_rd).abs
            ((hd.isRdContinuous_abs_exp_sigma ha).mul_const ε) fun s hs ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hℓ'_le s hs) (abs_nonneg _)
      _ = S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t * ε :=
          deltaIntegral_mul_const _ _ ε a t
  rw [hdiff, abs_mul]
  calc
    |S.exp d t a| * |S.deltaIntegral (fun s ↦ S.exp d a (S.sigma s) * ℓ' s) a t|
      ≤ |S.exp d t a| * (S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t * ε) :=
        mul_le_mul_of_nonneg_left habs_int (abs_nonneg _)
    _ = (|S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) * ε := by
        ring

/-! ### 2. Lemma 1.4: First-order variable-coefficient Hyers–Ulam stability -/

/-- **Lemma 1.4** (`arXiv:1008.3726v1`, `main.tex:152-162`, Eq. (1.5) at `main.tex:156-158`): let
`S = T.subinterval a b ha hb hab` be a compact time-scale subinterval `[a, b]_𝕋`, let
`d, f ∈ C_rd([a, b]_𝕋)` with `1 + μ(t) d(t) ≠ 0` for all `t ∈ [a, b]_𝕋`, and assume the Duhamel
kernel factor `|e_d(t, a)| * ∫_a^t |e_d(a, σ(s))| Δs` is bounded above on `[a, b]_𝕋`. Then the
first-order variable-coefficient linear dynamic equation `x^Δ(t) - d(t) * x(t) - f(t) = 0` has
Hyers–Ulam stability on `[a, b]_𝕋`. -/
theorem hyersUlamStabilityVar1_of_bddAbove_duhamel
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {d f : ℝ → ℝ}
    (hd_rd : (T.subinterval a b ha hb hab).IsRdContinuous d)
    (hf_rd : (T.subinterval a b ha hb hab).IsRdContinuous f)
    (hd_reg : ∀ t ∈ T.icc a b, 1 + (T.subinterval a b ha hb hab).mu t * d t ≠ 0)
    (hbdd : let S := T.subinterval a b ha hb hab
      BddAbove ((fun t ↦ |S.exp d t a| *
        S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) '' T.icc a b)) :
    HasHyersUlamStabilityVar1 T ha hb hab d f := by
  let S := T.subinterval a b ha hb hab
  have hd : S.IsRegressive d := isRegressive_iff.mpr
    ⟨hd_rd, fun t ht ↦ hd_reg t (coe_subinterval T a b ha hb hab ▸ ht)⟩
  have haS : a ∈ S := mem_subinterval_iff.mpr ⟨ha, le_rfl, hab⟩
  have ha_icc : a ∈ T.icc a b := mem_icc_iff.mpr ⟨ha, le_rfl, hab⟩
  let M := sSup ((fun t ↦ |S.exp d t a| *
    S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) '' T.icc a b)
  have hM_nn : 0 ≤ M := (hd.duhamel_nonneg haS haS le_rfl).trans
    (le_csSup hbdd (Set.mem_image_of_mem _ ha_icc))
  refine ⟨M + 1, by linarith, fun ε hε g hg happrox ↦ ?_⟩
  let w := S.vopForward d f a (g a)
  refine ⟨w, hd.isCrdDelta_vopForward hf_rd haS (g a), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp [w]
    rw [hd.deltaDeriv_vopForward hf_rd haS ht]
    ring
  · obtain ⟨htT, hat, htb⟩ := mem_icc_iff.mp ht
    have htS : t ∈ S := mem_subinterval_iff.mpr ⟨htT, hat, htb⟩
    have h_ico : ∀ s ∈ S.ico a t, |S.deltaDeriv g s - d s * g s - f s| ≤ ε := fun s hs ↦
      happrox s (mem_kappa_of_lt (mem_ico_iff.mp hs).1 htS (mem_ico_iff.mp hs).2.2)
    have hle_duhamel : |S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t ≤ M :=
      le_csSup hbdd (Set.mem_image_of_mem _ ht)
    calc
      |g t - w t|
        ≤ (|S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) * ε :=
          abs_vopForward_sub_le hd hf_rd haS htS hat hg h_ico
      _ ≤ M * ε := mul_le_mul_of_nonneg_right hle_duhamel hε.le
      _ ≤ (M + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le

private lemma icc_subinterval_self {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) :
    (T.subinterval a b ha hb hab).icc a b = T.icc a b := by
  ext x
  simp only [mem_icc_iff, mem_subinterval_iff]
  tauto

/-- Compact-interval corollary of Lemma 1.4: for any regressive coefficient
`d ∈ ℛ([a, b]_𝕋, ℝ)` and forcing `f ∈ C_rd([a, b]_𝕋)`, the first-order dynamic equation
`x^Δ(t) - d(t) * x(t) - f(t) = 0` has Hyers–Ulam stability on `[a, b]_𝕋`. -/
theorem hyersUlamStabilityVar1_of_isRegressive
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {d f : ℝ → ℝ}
    (hd : (T.subinterval a b ha hb hab).IsRegressive d)
    (hf : (T.subinterval a b ha hb hab).IsRdContinuous f) :
    HasHyersUlamStabilityVar1 T ha hb hab d f := by
  let S := T.subinterval a b ha hb hab
  have haS : a ∈ S := mem_subinterval_iff.mpr ⟨ha, le_rfl, hab⟩
  have hbS : b ∈ S := mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩
  have hbdd : BddAbove ((fun t ↦ |S.exp d t a| *
      S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) '' T.icc a b) := by
    rw [← icc_subinterval_self ha hb hab]
    exact hd.bddAbove_duhamel haS hbS hab
  exact hyersUlamStabilityVar1_of_bddAbove_duhamel T ha hb hab hd.isRdContinuous hf
    (fun t ht ↦ hd.one_add_mu_mul_ne_zero (mem_subinterval_iff.mpr (mem_icc_iff.mp ht))) hbdd

/-- Continuous-time specialization of Lemma 1.4 on `[a, b]_ℝ`: any `d, f ∈ C_rd([a, b]_ℝ)` induce
Hyers–Ulam stability for `x'(t) - d(t) x(t) - f(t) = 0` on `[a, b]`. -/
theorem hyersUlamStabilityVar1_real {a b : ℝ} (hab : a ≤ b) {d f : ℝ → ℝ}
    (hd : (real.subinterval a b (mem_real a) (mem_real b) hab).IsRdContinuous d)
    (hf : (real.subinterval a b (mem_real a) (mem_real b) hab).IsRdContinuous f) :
    HasHyersUlamStabilityVar1 real (mem_real a) (mem_real b) hab d f := by
  let S := real.subinterval a b (mem_real a) (mem_real b) hab
  have hd_reg : S.IsRegressive d := isRegressive_iff.mpr ⟨hd, fun t ht ↦ by
    obtain ⟨_, hat, htb⟩ := mem_subinterval_iff.mp ht
    rcases eq_or_lt_of_le htb with rfl | hlt
    · rw [mu_subinterval_right, zero_mul, add_zero]
      exact one_ne_zero
    · rw [mu_subinterval_of_lt (mem_real a) (mem_real b) hab
          (mem_ico_iff.mpr ⟨mem_real t, hat, hlt⟩),
        mu_real, zero_mul, add_zero]
      exact one_ne_zero⟩
  exact hyersUlamStabilityVar1_of_isRegressive real (mem_real a) (mem_real b) hab hd_reg hf

/-! ### 3. Derived-domain transfer helpers for Riccati factorization -/

/-- When `S.sigma` maps `S.kappa2` into `S.kappa` and `S.kappa` is nonempty, regressivity on `S`
restricts to regressivity on `S.kappaTimeScale hκ`. -/
private lemma isRegressive_kappaTimeScale {S : TimeScale} (hκ : S.kappa.Nonempty)
    (hσ : ∀ t ∈ S.kappa2, S.sigma t ∈ S.kappa) {d : ℝ → ℝ} (hd : S.IsRegressive d) :
    (S.kappaTimeScale hκ).IsRegressive d := by
  refine isRegressive_iff.mpr ⟨hd.isRdContinuous.kappaTimeScale hκ hσ, fun t ht ↦ ?_⟩
  rw [mem_kappaTimeScale_iff] at ht
  by_cases hhi : (S.kappa ∩ Set.Ioi t).Nonempty
  · rcases hhi with ⟨u, hu, htu⟩
    rw [mu_kappaTimeScale_of_mem_kappa hκ (S.kappa_subset ht)
      (S.sigma_mem_kappa_of_lt (S.kappa_subset ht) hu htu)]
    exact hd.one_add_mu_mul_ne_zero (S.kappa_subset ht)
  · have hμ0 : (S.kappaTimeScale hκ).mu t = 0 :=
      mu_eq_zero_iff.mpr ((S.kappaTimeScale hκ).sigma_eq_self hhi)
    rw [hμ0, zero_mul, add_zero]
    exact one_ne_zero

/-- When `S.sigma` maps `S.kappa2` into `S.kappa` and `S.kappa` is nonempty, `C_rd^Δ(S)`
restricts to `C_rd^Δ(S.kappaTimeScale hκ)`. -/
private lemma isCrdDelta_kappaTimeScale {S : TimeScale} (hκ : S.kappa.Nonempty)
    (hσ : ∀ t ∈ S.kappa2, S.sigma t ∈ S.kappa) {φ : ℝ → ℝ} (hφ : S.IsCrdDelta φ) :
    (S.kappaTimeScale hκ).IsCrdDelta φ := by
  let S₁ := S.kappaTimeScale hκ
  have heq : Set.EqOn (S₁.deltaDeriv φ) (S.deltaDeriv φ) S.kappa2 := fun t ht ↦
    deltaDeriv_kappaTimeScale_of_sigma_mem_kappa hκ φ (S.kappa2_subset ht) (hσ t ht)
  refine isCrdDelta_iff.mpr ⟨fun t ht ↦ ?_, fun t ht hsig₁ ↦ ?_, fun t ht hld₁ ↦ ?_⟩
  · rw [kappa_kappaTimeScale] at ht
    exact ((hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa hκ
      (S.kappa2_subset ht) (hσ t ht)).mpr
        ((hφ.deltaDifferentiableAt (S.kappa2_subset_kappa ht)).hasDeltaDerivAt
          (S.kappa2_subset_kappa ht))).deltaDifferentiableAt
  · rw [kappa_kappaTimeScale] at ht
    have hsig : S.sigma t = t := by
      rwa [sigma_kappaTimeScale_of_mem_kappa hκ (S.kappa2_subset ht) (hσ t ht)] at hsig₁
    have hc := ((isCrdDelta_iff.mp hφ).2.1 t (S.kappa2_subset_kappa ht) hsig).mono
      (kappa_kappaTimeScale S hκ ▸ S.kappa2_subset_kappa)
    exact hc.congr (fun _ hs ↦ heq (kappa_kappaTimeScale S hκ ▸ hs)) (heq ht)
  · rw [kappa_kappaTimeScale] at ht
    have hld : S.IsLeftDense t := by
      rcases isLeftDense_iff_forall_pos.mp hld₁ with ⟨_, hp⟩
      refine isLeftDense_iff_forall_pos.mpr ⟨S.kappa2_subset ht, fun δ hδ ↦ ?_⟩
      rcases hp δ hδ with ⟨s, hsκ, hds, hst⟩
      exact ⟨s, S.kappa_subset hsκ, hds, hst⟩
    rcases (isCrdDelta_iff.mp hφ).2.2 t (S.kappa2_subset_kappa ht) hld with ⟨L, hL⟩
    have hsub : S₁.kappa ∩ Set.Iio t ⊆ S.kappa ∩ Set.Iio t :=
      Set.inter_subset_inter_left _ (kappa_kappaTimeScale S hκ ▸ S.kappa2_subset_kappa)
    exact ⟨L, (hL.mono_left (nhdsWithin_mono t hsub)).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦
        (heq (kappa_kappaTimeScale S hκ ▸ hs.1)).symm)⟩

/-- Invariance of the delta integral when restricting from `S` to `S.kappaTimeScale hκ` between
endpoints `u, v ∈ S.kappa`. -/
private lemma deltaIntegral_kappaTimeScale_eq {S : TimeScale} (hκ : S.kappa.Nonempty)
    {u v : ℝ} (hu : u ∈ S.kappa) (hv : v ∈ S.kappa) (f : ℝ → ℝ) :
    (S.kappaTimeScale hκ).deltaIntegral f u v = S.deltaIntegral f u v := by
  let S₁ := S.kappaTimeScale hκ
  have hle_case : ∀ {p q : ℝ}, p ∈ S.kappa → q ∈ S.kappa → p ≤ q →
      ∫ x in Set.Ico p q, S₁.stepExt f x = ∫ x in Set.Ico p q, S.stepExt f x := by
    intro p q hp hq _
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    rw [stepExt_def, stepExt_def]
    congr 1
    have hp₁ : p ∈ S₁ := mem_kappaTimeScale_iff.mpr hp
    have hSx_lt : S.floorProj x < q :=
      (S.floorProj_le_of_le (S.kappa_subset hp) hx.1).trans_lt hx.2
    have hSx_₁ : S.floorProj x ∈ S₁ := mem_kappaTimeScale_iff.mpr
      (S.mem_kappa_of_le (S.floorProj_mem x) hq hSx_lt.le)
    exact le_antisymm
      (S.le_floorProj_of_mem (S.kappa_subset (S₁.floorProj_mem x))
        (S₁.floorProj_le_of_le hp₁ hx.1))
      (S₁.le_floorProj_of_mem hSx_₁ (S.floorProj_le_of_le (S.kappa_subset hp) hx.1))
  rcases le_or_gt u v with huv | hvu
  · rw [deltaIntegral_of_le huv, deltaIntegral_of_le huv]
    exact hle_case hu hv huv
  · rw [deltaIntegral_of_gt hvu, deltaIntegral_of_gt hvu, neg_inj]
    exact hle_case hv hu hvu.le

/-- Agreement of the forward variation-of-parameters formula on `S.kappaTimeScale hκ` and on `S`
for `a ≤ t` in `S.kappa`. -/
private lemma vopForward_kappaTimeScale_eq {S : TimeScale} (hκ : S.kappa.Nonempty)
    (d f : ℝ → ℝ) {a xₐ t : ℝ} (ha : a ∈ S.kappa) (ht : t ∈ S.kappa) (hat : a ≤ t) :
    (S.kappaTimeScale hκ).vopForward d f a xₐ t = S.vopForward d f a xₐ t := by
  let S₁ := S.kappaTimeScale hκ
  have ha₁ : a ∈ S₁ := mem_kappaTimeScale_iff.mpr ha
  rw [vopForward_def, vopForward_def, exp_kappaTimeScale_eq hκ ht ha d]
  congr 1
  have hcongr :
      S₁.deltaIntegral (fun s ↦ S₁.exp d t (S₁.sigma s) * f s) a t =
        S₁.deltaIntegral (fun s ↦ S.exp d t (S.sigma s) * f s) a t := by
    refine deltaIntegral_congr_ico ha₁ hat fun s hs ↦ ?_
    obtain ⟨hs₁, -, hst⟩ := mem_ico_iff.mp hs
    have hsκ : s ∈ S.kappa := mem_kappaTimeScale_iff.mp hs₁
    have hσs : S.sigma s ∈ S.kappa := S.sigma_mem_kappa_of_lt (S.kappa_subset hsκ) ht hst
    rw [sigma_kappaTimeScale_of_mem_kappa hκ (S.kappa_subset hsκ) hσs,
      exp_kappaTimeScale_eq hκ ht hσs d]
  rw [hcongr, deltaIntegral_kappaTimeScale_eq hκ ha ht]

/-- Pointwise Riccati factorization identity on `S.kappa2`: when
`z^Δ(t) + p(t) z(t) - z(t) z(σ(t)) = q(t)` at `t ∈ S.kappa`, the first-order residual of
`g = y^Δ + z * y` with respect to `d = z^σ - p` equals the second-order residual of `y` at
`t ∈ S.kappa2`. -/
private lemma riccati_residual_eq {S : TimeScale} (hκ : S.kappa.Nonempty)
    (hσ : ∀ t ∈ S.kappa2, S.sigma t ∈ S.kappa)
    {p q f z y : ℝ → ℝ} (hz : S.IsCrdDelta z) (hy : S.IsCrdDelta2 y)
    (hriccati : ∀ t ∈ S.kappa, S.deltaDeriv z t + p t * z t - z t * z (S.sigma t) = q t)
    {t : ℝ} (ht : t ∈ S.kappa2) :
    (S.kappaTimeScale hκ).deltaDeriv (fun s ↦ S.deltaDeriv y s + z s * y s) t -
        (z (S.sigma t) - p t) * (S.deltaDeriv y t + z t * y t) - f t =
      S.deltaDeriv2 y t + p t * S.deltaDeriv y t + q t * y t - f t := by
  let S₁ := S.kappaTimeScale hκ
  have ht₁ : t ∈ S₁.kappa := by rwa [kappa_kappaTimeScale]
  have htκ : t ∈ S.kappa := S.kappa2_subset_kappa ht
  have htS : t ∈ S := S.kappa_subset htκ
  have hdy₁ : S₁.IsCrdDelta (S.deltaDeriv y) := (isCrdDelta2_iff.mp hy).2 hκ
  have hz₁ : S₁.IsCrdDelta z := isCrdDelta_kappaTimeScale hκ hσ hz
  have hy₁ : S₁.IsCrdDelta y := isCrdDelta_kappaTimeScale hκ hσ hy.1
  rw [deltaDeriv_add ht₁ (hdy₁.deltaDifferentiableAt ht₁)
      ((hz₁.mul hy₁).deltaDifferentiableAt ht₁),
    deltaDeriv_mul ht₁ (hz₁.deltaDifferentiableAt ht₁) (hy₁.deltaDifferentiableAt ht₁),
    ← deltaDeriv2_eq_of_nonempty hκ,
    sigma_kappaTimeScale_of_mem_kappa hκ htS (hσ t ht),
    deltaDeriv_kappaTimeScale_of_sigma_mem_kappa hκ z htS (hσ t ht),
    deltaDeriv_kappaTimeScale_of_sigma_mem_kappa hκ y htS (hσ t ht),
    ← hriccati t htκ]
  ring

/-! ### 4. Theorem 1.5: Second-order variable-coefficient Hyers–Ulam stability -/

/-- **Theorem 1.5** (`arXiv:1008.3726v1`, `main.tex:187-199`, Eq. (1.4) at `main.tex:145-147`,
Eqs. (1.6)–(1.7) at `main.tex:191-197`):
let `S = T.subinterval a b ha hb hab` be a compact time-scale subinterval `[a, b]_𝕋` with
`S.sigma` mapping `S.kappa2` into `S.kappa`, let `p, f ∈ C_rd([a, b]_𝕋)` and `q : ℝ → ℝ`, and
assume the dynamic Riccati equation `z^Δ(t) + p(t) z(t) - z(t) z(σ(t)) = q(t)` on `S.kappa`
admits a solution `z ∈ C_rd^Δ([a, b]_𝕋)` such that `d(t) := z(σ(t)) - p(t)` and `-z(t)` are
regressive on `[a, b]_𝕋` and both Duhamel factors
`|e_d(t, a)| * ∫_a^t |e_d(a, σ(s))| Δs` and `|e_{-z}(t, a)| * ∫_a^t |e_{-z}(a, σ(s))| Δs`
are bounded above on `[a, b]_𝕋`. Then `x^{ΔΔ}(t) + p(t) x^Δ(t) + q(t) x(t) = f(t)` has
Hyers–Ulam stability on `[a, b]_𝕋`. (Right-dense continuity of `q` is not required because `q` is
determined on `S.kappa` by the Riccati equation.) -/
theorem hyersUlamStabilityVar2_of_riccati_of_bddAbove
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {p q f z : ℝ → ℝ}
    (hp : (T.subinterval a b ha hb hab).IsRdContinuous p)
    (hf : (T.subinterval a b ha hb hab).IsRdContinuous f)
    (hz : (T.subinterval a b ha hb hab).IsCrdDelta z)
    (hσ : let S := T.subinterval a b ha hb hab
      ∀ t ∈ S.kappa2, S.sigma t ∈ S.kappa)
    (hriccati : let S := T.subinterval a b ha hb hab
      ∀ t ∈ S.kappa, S.deltaDeriv z t + p t * z t - z t * z (S.sigma t) = q t)
    (hd_reg : let S := T.subinterval a b ha hb hab
      ∀ t ∈ T.icc a b, 1 + S.mu t * (z (S.sigma t) - p t) ≠ 0)
    (hz_reg : let S := T.subinterval a b ha hb hab
      ∀ t ∈ T.icc a b, 1 - S.mu t * z t ≠ 0)
    (hbdd₁ : let S := T.subinterval a b ha hb hab
      let d := fun t ↦ z (S.sigma t) - p t
      BddAbove ((fun t ↦ |S.exp d t a| *
        S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) '' T.icc a b))
    (hbdd₂ : let S := T.subinterval a b ha hb hab
      BddAbove ((fun t ↦ |S.exp (fun s ↦ -z s) t a| *
        S.deltaIntegral (fun s ↦ |S.exp (fun r ↦ -z r) a (S.sigma s)|) a t) '' T.icc a b)) :
    HasHyersUlamStabilityVar2 T ha hb hab p q f := by
  let S := T.subinterval a b ha hb hab
  by_cases hemp : S.kappa2 = ∅
  · exact hasHyersUlamStabilityVar2_of_kappa2_eq_empty p q f hemp
  · have hκ2 : S.kappa2.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hκ1 : S.kappa.Nonempty := hκ2.mono S.kappa2_subset_kappa
    let S₁ := S.kappaTimeScale hκ1
    let d : ℝ → ℝ := fun t ↦ z (S.sigma t) - p t
    let negZ : ℝ → ℝ := fun t ↦ -z t
    have hd_rd : S.IsRdContinuous d :=
      (isRdContinuous_comp_sigma_of_continuousOn hz.continuousOn).sub hp
    have hd : S.IsRegressive d := isRegressive_iff.mpr
      ⟨hd_rd, fun t ht ↦ hd_reg t (coe_subinterval T a b ha hb hab ▸ ht)⟩
    have hnegZ : S.IsRegressive negZ := isRegressive_iff.mpr ⟨hz.isRdContinuous.neg, fun t ht ↦ by
      have h : 1 - S.mu t * z t ≠ 0 := hz_reg t (coe_subinterval T a b ha hb hab ▸ ht)
      have heq : 1 + S.mu t * negZ t = 1 - S.mu t * z t := by dsimp [negZ]; ring
      rwa [heq]⟩
    have haS : a ∈ S := mem_subinterval_iff.mpr ⟨ha, le_rfl, hab⟩
    have hbS : b ∈ S := mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩
    have ha_icc : a ∈ T.icc a b := mem_icc_iff.mpr ⟨ha, le_rfl, hab⟩
    have haκ : a ∈ S.kappa := by
      rcases hκ1 with ⟨c, hc⟩
      exact S.mem_kappa_of_le haS hc (mem_subinterval_iff.mp (S.kappa_subset hc)).2.1
    let M₁ := sSup ((fun t ↦ |S.exp d t a| *
      S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) '' T.icc a b)
    let M₂ := sSup ((fun t ↦ |S.exp negZ t a| *
      S.deltaIntegral (fun s ↦ |S.exp negZ a (S.sigma s)|) a t) '' T.icc a b)
    have hM₁_nn : 0 ≤ M₁ := (hd.duhamel_nonneg haS haS le_rfl).trans
      (le_csSup hbdd₁ (Set.mem_image_of_mem _ ha_icc))
    have hM₂_nn : 0 ≤ M₂ := (hnegZ.duhamel_nonneg haS haS le_rfl).trans
      (le_csSup hbdd₂ (Set.mem_image_of_mem _ ha_icc))
    let K := max (M₂ * M₁)
      (|1 - S.mu (S.rho b) * z (S.rho b)| * (M₂ * M₁) + S.mu (S.rho b) * M₁) + 1
    have hK_pos : 0 < K := by
      have hprod : 0 ≤ M₂ * M₁ := mul_nonneg hM₂_nn hM₁_nn
      linarith [le_max_left (M₂ * M₁)
        (|1 - S.mu (S.rho b) * z (S.rho b)| * (M₂ * M₁) + S.mu (S.rho b) * M₁)]
    refine ⟨K, hK_pos, fun ε hε y hy happrox ↦ ?_⟩
    let g : ℝ → ℝ := fun t ↦ S.deltaDeriv y t + z t * y t
    let w : ℝ → ℝ := S.vopForward d f a (g a)
    let u : ℝ → ℝ := S.vopForward negZ w a (y a)
    have hw : S.IsCrdDelta w := hd.isCrdDelta_vopForward hf haS (g a)
    have hu : S.IsCrdDelta u := hnegZ.isCrdDelta_vopForward hw.isRdContinuous haS (y a)
    have hw_eq : ∀ t ∈ S.kappa, S.deltaDeriv w t = d t * w t + f t := fun t ht ↦
      hd.deltaDeriv_vopForward hf haS ht
    have hu_eq : ∀ t ∈ S.kappa, S.deltaDeriv u t = -z t * u t + w t := fun t ht ↦
      hnegZ.deltaDeriv_vopForward hw.isRdContinuous haS ht
    have hdu_eqOn : Set.EqOn (S.deltaDeriv u) (fun t ↦ w t - z t * u t) (S₁ : Set ℝ) := by
      intro t ht
      rw [hu_eq t (mem_kappaTimeScale_iff.mp ht)]
      ring
    have hu2 : S.IsCrdDelta2 u := isCrdDelta2_iff.mpr ⟨hu, fun hne ↦ by
      have heqS : S.kappaTimeScale hne = S₁ := TimeScale.ext rfl
      rw [heqS]
      exact ((isCrdDelta_kappaTimeScale hκ1 hσ hw).sub
        ((isCrdDelta_kappaTimeScale hκ1 hσ hz).mul
          (isCrdDelta_kappaTimeScale hκ1 hσ hu))).congr hdu_eqOn.symm⟩
    have hu_sol : ∀ t ∈ S.kappa2, S.deltaDeriv2 u t + p t * S.deltaDeriv u t + q t * u t = f t := by
      intro t ht
      have ht₁ : t ∈ S₁.kappa := by rwa [kappa_kappaTimeScale]
      have htκ : t ∈ S.kappa := S.kappa2_subset_kappa ht
      have htS : t ∈ S := S.kappa_subset htκ
      have hw₁ : S₁.IsCrdDelta w := isCrdDelta_kappaTimeScale hκ1 hσ hw
      have hz₁ : S₁.IsCrdDelta z := isCrdDelta_kappaTimeScale hκ1 hσ hz
      have hu₁ : S₁.IsCrdDelta u := isCrdDelta_kappaTimeScale hκ1 hσ hu
      have hdd : S.deltaDeriv2 u t =
          S.deltaDeriv w t - (S.deltaDeriv z t * u t + z (S.sigma t) * S.deltaDeriv u t) := by
        rw [deltaDeriv2_eq_of_nonempty hκ1,
          deltaDeriv_congr_of_eqOn (f₂ := fun s ↦ w s - z s * u s) hdu_eqOn,
          deltaDeriv_sub ht₁ (hw₁.deltaDifferentiableAt ht₁)
            ((hz₁.mul hu₁).deltaDifferentiableAt ht₁),
          deltaDeriv_mul ht₁ (hz₁.deltaDifferentiableAt ht₁) (hu₁.deltaDifferentiableAt ht₁),
          sigma_kappaTimeScale_of_mem_kappa hκ1 htS (hσ t ht),
          deltaDeriv_kappaTimeScale_of_sigma_mem_kappa hκ1 w htS (hσ t ht),
          deltaDeriv_kappaTimeScale_of_sigma_mem_kappa hκ1 z htS (hσ t ht),
          deltaDeriv_kappaTimeScale_of_sigma_mem_kappa hκ1 u htS (hσ t ht)]
      rw [hdd, hw_eq t htκ, hu_eq t htκ, ← hriccati t htκ]
      dsimp [d]
      ring
    have hg_bound : ∀ t ∈ S.kappa, |g t - w t| ≤ M₁ * ε := by
      intro t ht
      have htS : t ∈ S := S.kappa_subset ht
      have hat : a ≤ t := (mem_subinterval_iff.mp htS).2.1
      have hd₁ : S₁.IsRegressive d := isRegressive_kappaTimeScale hκ1 hσ hd
      have hf₁ : S₁.IsRdContinuous f := hf.kappaTimeScale hκ1 hσ
      have hg₁ : S₁.IsCrdDelta g := ((isCrdDelta2_iff.mp hy).2 hκ1).add
        ((isCrdDelta_kappaTimeScale hκ1 hσ hz).mul (isCrdDelta_kappaTimeScale hκ1 hσ hy.1))
      have ha₁ : a ∈ S₁ := mem_kappaTimeScale_iff.mpr haκ
      have ht₁ : t ∈ S₁ := mem_kappaTimeScale_iff.mpr ht
      have happrox₁ : ∀ s ∈ S₁.ico a t, |S₁.deltaDeriv g s - d s * g s - f s| ≤ ε := by
        intro s hs
        obtain ⟨hs₁, -, hst⟩ := mem_ico_iff.mp hs
        have hsκ : s ∈ S.kappa := mem_kappaTimeScale_iff.mp hs₁
        have hs₂ : s ∈ S.kappa2 := ⟨hsκ, Or.inl ⟨t, ht, hst⟩⟩
        rw [riccati_residual_eq hκ1 hσ hz hy hriccati hs₂]
        exact happrox s hs₂
      have hw₁_eq : g t - w t = g t - S₁.vopForward d f a (g a) t := by
        rw [vopForward_kappaTimeScale_eq hκ1 d f haκ ht hat]
      have hker₁ :
          (|S₁.exp d t a| * S₁.deltaIntegral (fun s ↦ |S₁.exp d a (S₁.sigma s)|) a t) =
            (|S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) := by
        rw [exp_kappaTimeScale_eq hκ1 ht haκ d]
        congr 1
        have hcongr :
            S₁.deltaIntegral (fun s ↦ |S₁.exp d a (S₁.sigma s)|) a t =
              S₁.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t := by
          refine deltaIntegral_congr_ico ha₁ hat fun s hs ↦ ?_
          obtain ⟨hs₁, -, hst⟩ := mem_ico_iff.mp hs
          have hsκ : s ∈ S.kappa := mem_kappaTimeScale_iff.mp hs₁
          have hσs : S.sigma s ∈ S.kappa := S.sigma_mem_kappa_of_lt (S.kappa_subset hsκ) ht hst
          rw [sigma_kappaTimeScale_of_mem_kappa hκ1 (S.kappa_subset hsκ) hσs,
            exp_kappaTimeScale_eq hκ1 haκ hσs d]
        exact hcongr.trans (deltaIntegral_kappaTimeScale_eq hκ1 haκ ht _)
      have hle_M₁ : |S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t ≤ M₁ :=
        le_csSup hbdd₁ (Set.mem_image_of_mem _ (coe_subinterval T a b ha hb hab ▸ htS))
      calc
        |g t - w t|
          = |g t - S₁.vopForward d f a (g a) t| := congrArg abs hw₁_eq
        _ ≤ (|S₁.exp d t a| * S₁.deltaIntegral (fun s ↦ |S₁.exp d a (S₁.sigma s)|) a t) * ε :=
            abs_vopForward_sub_le hd₁ hf₁ ha₁ ht₁ hat hg₁ happrox₁
        _ = (|S.exp d t a| * S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) * ε := by
            rw [hker₁]
        _ ≤ M₁ * ε := mul_le_mul_of_nonneg_right hle_M₁ hε.le
    have hy_kappa_bound : ∀ t ∈ S.kappa, |y t - u t| ≤ (M₂ * M₁) * ε := by
      intro t ht
      have htS : t ∈ S := S.kappa_subset ht
      have hat : a ≤ t := (mem_subinterval_iff.mp htS).2.1
      have happrox₂ : ∀ s ∈ S.ico a t, |S.deltaDeriv y s - negZ s * y s - w s| ≤ M₁ * ε := by
        intro s hs
        obtain ⟨hsS, -, hst⟩ := mem_ico_iff.mp hs
        have hsκ : s ∈ S.kappa := mem_kappa_of_lt hsS htS hst
        have hrew : S.deltaDeriv y s - negZ s * y s - w s = g s - w s := by
          dsimp [negZ, g]
          ring
        rw [hrew]
        exact hg_bound s hsκ
      have hle_M₂ :
          |S.exp negZ t a| * S.deltaIntegral (fun s ↦ |S.exp negZ a (S.sigma s)|) a t ≤ M₂ :=
        le_csSup hbdd₂ (Set.mem_image_of_mem _ (coe_subinterval T a b ha hb hab ▸ htS))
      calc
        |y t - u t|
          ≤ (|S.exp negZ t a| * S.deltaIntegral (fun s ↦ |S.exp negZ a (S.sigma s)|) a t) *
              (M₁ * ε) :=
            abs_vopForward_sub_le hnegZ hw.isRdContinuous haS htS hat hy.1 happrox₂
        _ ≤ M₂ * (M₁ * ε) := mul_le_mul_of_nonneg_right hle_M₂ (mul_nonneg hM₁_nn hε.le)
        _ = (M₂ * M₁) * ε := by ring
    refine ⟨u, hu2, hu_sol, fun t ht ↦ ?_⟩
    have htS : t ∈ S := mem_subinterval_iff.mpr (mem_icc_iff.mp ht)
    by_cases htκ : t ∈ S.kappa
    · calc
        |y t - u t| ≤ (M₂ * M₁) * ε := hy_kappa_bound t htκ
        _ ≤ K * ε := mul_le_mul_of_nonneg_right
            ((le_max_left (M₂ * M₁) _).trans (le_add_of_nonneg_right zero_le_one)) hε.le
    · have hmax_t : ∀ s ∈ S, s ≤ t := fun s hs ↦
        not_lt.mp fun hts ↦ htκ (mem_kappa_of_lt htS hs hts)
      have htb_eq : t = b := le_antisymm (mem_icc_iff.mp ht).2.2 (hmax_t b hbS)
      rw [htb_eq]
      have hbκ : b ∉ S.kappa := htb_eq ▸ htκ
      have hlow : ((S : Set ℝ) ∩ Set.Iio b).Nonempty := ⟨a, haS, lt_of_le_of_ne hab fun h ↦
        hbκ (h ▸ haκ)⟩
      have hrho : S.rho b < b := lt_of_le_of_ne (S.rho_le b) fun heq ↦
        hbκ (mem_kappa_iff.mpr ⟨hbS, Or.inr (isLeftDense_iff.mpr ⟨hbS, hlow, heq⟩)⟩)
      let c₁ := S.rho b
      have hc₁S : c₁ ∈ S := S.rho_mem hbS
      have hc₁κ : c₁ ∈ S.kappa := mem_kappa_of_lt hc₁S hbS hrho
      have hsig_c₁ : S.sigma c₁ = b := sigma_rho_of_isLeftScattered hbS hrho
      have hy_jump : y b = y c₁ + S.mu c₁ * S.deltaDeriv y c₁ := by
        rw [← hsig_c₁]
        exact (hy.1.deltaDifferentiableAt hc₁κ).sigma_apply hc₁S
      have hu_jump : u b = u c₁ + S.mu c₁ * S.deltaDeriv u c₁ := by
        rw [← hsig_c₁]
        exact (hu.deltaDifferentiableAt hc₁κ).sigma_apply hc₁S
      have hdiff_b : y b - u b =
          (1 - S.mu c₁ * z c₁) * (y c₁ - u c₁) + S.mu c₁ * (g c₁ - w c₁) := by
        rw [hy_jump, hu_jump, hu_eq c₁ hc₁κ]
        dsimp [g]
        ring
      have hbound_b : |y b - u b| ≤
          (|1 - S.mu c₁ * z c₁| * (M₂ * M₁) + S.mu c₁ * M₁) * ε := by
        rw [hdiff_b]
        calc
          |(1 - S.mu c₁ * z c₁) * (y c₁ - u c₁) + S.mu c₁ * (g c₁ - w c₁)|
            ≤ |(1 - S.mu c₁ * z c₁) * (y c₁ - u c₁)| + |S.mu c₁ * (g c₁ - w c₁)| :=
              abs_add_le _ _
          _ = |1 - S.mu c₁ * z c₁| * |y c₁ - u c₁| + S.mu c₁ * |g c₁ - w c₁| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (S.mu_nonneg c₁)]
          _ ≤ |1 - S.mu c₁ * z c₁| * ((M₂ * M₁) * ε) + S.mu c₁ * (M₁ * ε) :=
              add_le_add (mul_le_mul_of_nonneg_left (hy_kappa_bound c₁ hc₁κ) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hg_bound c₁ hc₁κ) (S.mu_nonneg c₁))
          _ = (|1 - S.mu c₁ * z c₁| * (M₂ * M₁) + S.mu c₁ * M₁) * ε := by ring
      calc
        |y b - u b| ≤ (|1 - S.mu c₁ * z c₁| * (M₂ * M₁) + S.mu c₁ * M₁) * ε := hbound_b
        _ ≤ K * ε := mul_le_mul_of_nonneg_right
            ((le_max_right (M₂ * M₁) _).trans (le_add_of_nonneg_right zero_le_one)) hε.le

/-- Compact-interval corollary of Theorem 1.5: discharges both Duhamel boundedness hypotheses
`hbdd₁` and `hbdd₂` automatically via
`PaperLib.Analysis.TimeScale.IsRegressive.bddAbove_duhamel`. -/
theorem hyersUlamStabilityVar2_of_riccati
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {p q f z : ℝ → ℝ}
    (hp : (T.subinterval a b ha hb hab).IsRdContinuous p)
    (hf : (T.subinterval a b ha hb hab).IsRdContinuous f)
    (hz : (T.subinterval a b ha hb hab).IsCrdDelta z)
    (hσ : let S := T.subinterval a b ha hb hab
      ∀ t ∈ S.kappa2, S.sigma t ∈ S.kappa)
    (hriccati : let S := T.subinterval a b ha hb hab
      ∀ t ∈ S.kappa, S.deltaDeriv z t + p t * z t - z t * z (S.sigma t) = q t)
    (hd_reg : let S := T.subinterval a b ha hb hab
      ∀ t ∈ T.icc a b, 1 + S.mu t * (z (S.sigma t) - p t) ≠ 0)
    (hz_reg : let S := T.subinterval a b ha hb hab
      ∀ t ∈ T.icc a b, 1 - S.mu t * z t ≠ 0) :
    HasHyersUlamStabilityVar2 T ha hb hab p q f := by
  let S := T.subinterval a b ha hb hab
  let d : ℝ → ℝ := fun t ↦ z (S.sigma t) - p t
  let negZ : ℝ → ℝ := fun t ↦ -z t
  have hd : S.IsRegressive d := isRegressive_iff.mpr
    ⟨(isRdContinuous_comp_sigma_of_continuousOn hz.continuousOn).sub hp,
      fun t ht ↦ hd_reg t (coe_subinterval T a b ha hb hab ▸ ht)⟩
  have hnegZ : S.IsRegressive negZ := isRegressive_iff.mpr ⟨hz.isRdContinuous.neg, fun t ht ↦ by
    have h : 1 - S.mu t * z t ≠ 0 := hz_reg t (coe_subinterval T a b ha hb hab ▸ ht)
    have heq : 1 + S.mu t * negZ t = 1 - S.mu t * z t := by dsimp [negZ]; ring
    rwa [heq]⟩
  have haS : a ∈ S := mem_subinterval_iff.mpr ⟨ha, le_rfl, hab⟩
  have hbS : b ∈ S := mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩
  have hbdd₁ : BddAbove ((fun t ↦ |S.exp d t a| *
      S.deltaIntegral (fun s ↦ |S.exp d a (S.sigma s)|) a t) '' T.icc a b) := by
    rw [← icc_subinterval_self ha hb hab]
    exact hd.bddAbove_duhamel haS hbS hab
  have hbdd₂ : BddAbove ((fun t ↦ |S.exp negZ t a| *
      S.deltaIntegral (fun s ↦ |S.exp negZ a (S.sigma s)|) a t) '' T.icc a b) := by
    rw [← icc_subinterval_self ha hb hab]
    exact hnegZ.bddAbove_duhamel haS hbS hab
  exact hyersUlamStabilityVar2_of_riccati_of_bddAbove T ha hb hab hp hf hz hσ hriccati
    hd_reg hz_reg hbdd₁ hbdd₂

/-- Specialization of Theorem 1.5 (`main.tex:187-199`) to compact subintervals `[a, b]_𝕋`
satisfying `S.kappa = S` (such as nondegenerate real intervals `[a, b]_ℝ` with `a < b`),
discharging `S.sigma t ∈ S.kappa` automatically. -/
theorem hyersUlamStabilityVar2_of_riccati_of_kappa_eq_self
    (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hκ : (T.subinterval a b ha hb hab).kappa = (T.subinterval a b ha hb hab : Set ℝ))
    {p q f z : ℝ → ℝ}
    (hp : (T.subinterval a b ha hb hab).IsRdContinuous p)
    (hf : (T.subinterval a b ha hb hab).IsRdContinuous f)
    (hz : (T.subinterval a b ha hb hab).IsCrdDelta z)
    (hriccati : let S := T.subinterval a b ha hb hab
      ∀ t ∈ S.kappa, S.deltaDeriv z t + p t * z t - z t * z (S.sigma t) = q t)
    (hd_reg : let S := T.subinterval a b ha hb hab
      ∀ t ∈ T.icc a b, 1 + S.mu t * (z (S.sigma t) - p t) ≠ 0)
    (hz_reg : let S := T.subinterval a b ha hb hab
      ∀ t ∈ T.icc a b, 1 - S.mu t * z t ≠ 0) :
    HasHyersUlamStabilityVar2 T ha hb hab p q f :=
  hyersUlamStabilityVar2_of_riccati T ha hb hab hp hf hz
    (sigma_mem_kappa_of_kappa_eq_self hκ) hriccati hd_reg hz_reg

/-! ### 5. Concrete non-vacuous variable-coefficient witnesses -/

/-- Concrete continuous variable-coefficient witness for Theorem 1.5 on `[0, 1]_ℝ`: the Euler-type
equation `x''(t) - (2 / (t + 1) ^ 2) * x(t) = f(t)` admits the exact Riccati solution
`z(t) = 1 / (t + 1)` (`z'(t) - z(t) ^ 2 = -2 / (t + 1) ^ 2`) and hence has Hyers–Ulam stability
for every `f ∈ C_rd([0, 1]_ℝ)`. -/
theorem hasHyersUlamStabilityVar2_euler_witness
    {f : ℝ → ℝ}
    (hf : (real.subinterval 0 1 (mem_real 0) (mem_real 1) zero_le_one).IsRdContinuous f) :
    HasHyersUlamStabilityVar2 real (mem_real 0) (mem_real 1) zero_le_one
      (fun _ ↦ 0) (fun t ↦ -2 / (t + 1) ^ 2) f := by
  let S := real.subinterval 0 1 (mem_real 0) (mem_real 1) zero_le_one
  let z : ℝ → ℝ := fun t ↦ 1 / (t + 1)
  let dz : ℝ → ℝ := fun t ↦ -1 / (t + 1) ^ 2
  have hS_eq : S = iccSpan 0 1 zero_le_one := TimeScale.ext (by simp [S, icc_def, coe_iccSpan])
  have hκ_eq : S.kappa = (S : Set ℝ) := by
    rw [hS_eq, kappa_iccSpan zero_lt_one, coe_iccSpan]
  have hsig : ∀ t ∈ S, S.sigma t = t := fun t ht ↦ by
    rw [hS_eq] at ht ⊢
    exact sigma_iccSpan_of_mem zero_le_one ht
  have hμ : ∀ t ∈ S, S.mu t = 0 := fun t ht ↦ mu_eq_zero_iff.mpr (hsig t ht)
  have hpos1 : ∀ t ∈ S, t + 1 ≠ 0 := fun t ht ↦ by
    obtain ⟨_, hat, _⟩ := mem_subinterval_iff.mp ht
    linarith
  have hdz_at : ∀ t ∈ S, S.HasDeltaDerivAt z (dz t) t := by
    intro t ht
    rw [hasDeltaDerivAt_iff_hasDerivWithinAt (hsig t ht)]
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (dz t) t := by
      have hinv := HasDerivAt.inv h1 (hpos1 t ht)
      simpa only [Pi.inv_def, dz, neg_div] using hinv
    simpa only [z, one_div] using h2.hasDerivWithinAt
  have hdz_cont : ContinuousOn dz (S : Set ℝ) :=
    continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero 2 (hpos1 t ht)
  have hz : S.IsCrdDelta z := by
    refine isCrdDelta_iff.mpr ⟨fun t ht ↦ (hdz_at t (S.kappa_subset ht)).deltaDifferentiableAt,
      fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
    · have heq : Set.EqOn (S.deltaDeriv z) dz S.kappa := fun s hs ↦
        (hdz_at s (S.kappa_subset hs)).deltaDeriv_eq hs
      exact (hdz_cont.mono S.kappa_subset t ht).congr heq (heq ht)
    · refine ⟨dz t, ?_⟩
      have htS : t ∈ S := S.kappa_subset ht
      have hev : S.deltaDeriv z =ᶠ[nhdsWithin t (S.kappa ∩ Set.Iio t)] dz :=
        eventually_nhdsWithin_of_forall fun s hs ↦
          (hdz_at s (S.kappa_subset hs.1)).deltaDeriv_eq hs.1
      exact ((hdz_cont t htS).mono_left
        (nhdsWithin_mono t (Set.inter_subset_left.trans S.kappa_subset))).congr' hev.symm
  have hriccati : ∀ t ∈ S.kappa,
      S.deltaDeriv z t + (0 : ℝ) * z t - z t * z (S.sigma t) = -2 / (t + 1) ^ 2 := by
    intro t ht
    have htS : t ∈ S := S.kappa_subset ht
    rw [(hdz_at t htS).deltaDeriv_eq ht, hsig t htS]
    dsimp [dz, z]
    have hne := hpos1 t htS
    field_simp
    ring
  have hd_reg : ∀ t ∈ real.icc 0 1, 1 + S.mu t * (z (S.sigma t) - 0) ≠ 0 := fun t ht ↦ by
    have htS : t ∈ S := mem_subinterval_iff.mpr (mem_icc_iff.mp ht)
    rw [hμ t htS, zero_mul, add_zero]
    exact one_ne_zero
  have hz_reg : ∀ t ∈ real.icc 0 1, 1 - S.mu t * z t ≠ 0 := fun t ht ↦ by
    have htS : t ∈ S := mem_subinterval_iff.mpr (mem_icc_iff.mp ht)
    rw [hμ t htS, zero_mul, sub_zero]
    exact one_ne_zero
  exact hyersUlamStabilityVar2_of_riccati_of_kappa_eq_self real (mem_real 0) (mem_real 1)
    zero_le_one hκ_eq (isRdContinuous_const S 0) hf hz hriccati hd_reg hz_reg

/-- Homogeneous specialization of `hasHyersUlamStabilityVar2_euler_witness` on `[0, 1]_ℝ` for
`x''(t) - (2 / (t + 1) ^ 2) * x(t) = 0`. -/
theorem hasHyersUlamStabilityVar2_euler_hom_witness :
    HasHyersUlamStabilityVar2 real (mem_real 0) (mem_real 1) zero_le_one
      (fun _ ↦ 0) (fun t ↦ -2 / (t + 1) ^ 2) (fun _ ↦ 0) :=
  hasHyersUlamStabilityVar2_euler_witness (isRdContinuous_const _ 0)

end Papers.arxiv_1008_3726
