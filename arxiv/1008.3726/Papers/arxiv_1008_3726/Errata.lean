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
# Counterexample to Unconstrained Right-Dense Continuous Forcing in Theorems 1.3 and 1.5

This module constructs an explicit compact time-scale counterexample showing that Theorems 1.3 and
1.5 of Douglas R. Anderson (`arXiv:1008.3726v1`) require the derived-set forward-jump condition
`∀ t ∈ [a, b]_𝕋^{κ²}, σ_{[a, b]_𝕋}(t) ∈ [a, b]_𝕋^κ` (equivalently, that the forcing term `f`
remain right-dense continuous on `[a, b]_𝕋^κ`).

On the compact time scale
`S = {0} ∪ {1 - 1 / (n + 2) | n ∈ ℕ} ∪ {1, 2} = [0, 2]_S`,
the maximum `2` is left-scattered (`ρ(2) = 1 < 2`), so `S^κ = S \ {2}`, while `1 = max(S^κ)` is
left-dense in `S`, so `1 ∈ S^{κ²} = S^κ` even though `σ_S(1) = 2 ∉ S^κ`. The indicator function
`f = 1_{{1}}` belongs to `C_rd(S)` (since `1` is right-scattered in `S` and
`lim_{t → 1⁻} f(t) = 0`), the zero function `y ≡ 0` satisfies `|y^{ΔΔ} - 3 y^Δ + 2 y - f| ≤ 1` on
`S^{κ²}`, and the constant Riccati root `z ≡ -1` solves `z^Δ - 3 z - z z^σ = 2` with
`1 + μ(z^σ + 3) > 0` and `1 + μ > 0`, yet no `u ∈ C_rd^{Δ²}(S)` satisfies `u^{ΔΔ} - 3 u^Δ + 2 u = f`
on `S^{κ²}`.

## Main declarations

* `Papers.arxiv_1008_3726.counterexampleTimeScale`: the compact time scale
  `S = {0} ∪ {1 - 1 / (n + 2) | n ∈ ℕ} ∪ {1, 2}`.
* `Papers.arxiv_1008_3726.one_mem_kappa2_counterexampleTimeScale` and
  `Papers.arxiv_1008_3726.sigma_one_notMem_kappa_counterexampleTimeScale`: proof that
  `1 ∈ S^{κ²}` while `σ_S(1) = 2 ∉ S^κ`.
* `Papers.arxiv_1008_3726.isRdContinuous_indicator_one`: proof that `Set.indicator {1} 1` belongs
  to `C_rd(S)`.
* `Papers.arxiv_1008_3726.not_exists_sol_constInhom2_counterexample`,
  `Papers.arxiv_1008_3726.not_hasHyersUlamStabilityConstInhom2_counterexample`,
  `Papers.arxiv_1008_3726.not_hasHyersUlamStabilityVar2_counterexample`,
  `Papers.arxiv_1008_3726.errata_constInhom2_counterexample`, and
  `Papers.arxiv_1008_3726.errata_var2_counterexample`: nonexistence of a `C_rd^{Δ²}(S)` solution
  and joint-hypothesis counterexamples refuting Theorems 1.3 and 1.5 without `σ_S(S^{κ²}) ⊆ S^κ`.

## Source correspondence

* `arXiv:1008.3726v1`, Section 1:
  - Theorem 1.3 (`main.tex:136-142`, Eq. (1.2) at `main.tex:130-132`).
  - Theorem 1.5 (`main.tex:187-199`, Eq. (1.4) at `main.tex:145-147`).

## Formalization notes

* `arXiv:1008.3726v1`, Theorems 1.3 (`main.tex:136-142`) and 1.5 (`main.tex:187-199`): omitting
  the derived-set forward-jump condition `σ_{[a, b]_𝕋}([a, b]_𝕋^{κ²}) ⊆ [a, b]_𝕋^κ` allows a
  forcing function `f ∈ C_rd[a, b]_𝕋` to jump discontinuously at a left-dense point of
  `[a, b]_𝕋^{κ²}` whose forward jump is removed in `[a, b]_𝕋^κ`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1008_3726

open PaperLib.Analysis
open PaperLib.Analysis.TimeScale

private noncomputable def seqPt (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 2)

private lemma seqPt_pos (n : ℕ) : 0 < seqPt n := by
  dsimp [seqPt]
  have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
  linarith

private lemma seqPt_lt_one (n : ℕ) : seqPt n < 1 := by
  dsimp [seqPt]
  have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  linarith [one_div_pos.mpr h1]

private lemma seqPt_strictMono : StrictMono seqPt := by
  intro m n hmn
  dsimp [seqPt]
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hlt : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
  linarith [one_div_lt_one_div_of_lt hm hlt]

private lemma tendsto_seqPt : Filter.Tendsto seqPt Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    convert hcomp using 2 with n
    push_cast
    ring
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2))
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at hsub
  exact hsub

private noncomputable def counterexampleCarrier : Set ℝ :=
  {0} ∪ Set.range seqPt ∪ {1, 2}

private lemma isClosed_counterexampleCarrier : IsClosed counterexampleCarrier := by
  have hcomp : IsCompact (insert (1 : ℝ) (Set.range seqPt)) :=
    tendsto_seqPt.isCompact_insert_range
  have heq : counterexampleCarrier =
      ({0} ∪ {2}) ∪ (insert (1 : ℝ) (Set.range seqPt)) := by
    ext x
    simp only [counterexampleCarrier, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  rw [heq]
  exact (isClosed_singleton.union isClosed_singleton).union hcomp.isClosed

/-- The compact time scale `S = {0} ∪ {1 - 1 / (n + 2) | n ∈ ℕ} ∪ {1, 2}` on `[0, 2]`. -/
@[nolint defsWithUnderscore]
noncomputable def counterexampleTimeScale : TimeScale :=
  ⟨counterexampleCarrier, isClosed_counterexampleCarrier, ⟨0, Or.inl (Or.inl rfl)⟩⟩

private lemma mem_counterexample_iff {t : ℝ} :
    t ∈ counterexampleTimeScale ↔ t = 0 ∨ (∃ n : ℕ, seqPt n = t) ∨ t = 1 ∨ t = 2 := by
  change t ∈ ({0} ∪ Set.range seqPt ∪ {1, 2} : Set ℝ) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Set.mem_insert_iff]
  tauto

/-- `0` belongs to `counterexampleTimeScale`. -/
theorem zero_mem_counterexampleTimeScale : (0 : ℝ) ∈ counterexampleTimeScale :=
  mem_counterexample_iff.mpr (Or.inl rfl)

/-- `1` belongs to `counterexampleTimeScale`. -/
theorem one_mem_counterexampleTimeScale : (1 : ℝ) ∈ counterexampleTimeScale :=
  mem_counterexample_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- `2` belongs to `counterexampleTimeScale`. -/
theorem two_mem_counterexampleTimeScale : (2 : ℝ) ∈ counterexampleTimeScale :=
  mem_counterexample_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))

private lemma seqPt_mem_counterexample (n : ℕ) : seqPt n ∈ counterexampleTimeScale :=
  mem_counterexample_iff.mpr (Or.inr (Or.inl ⟨n, rfl⟩))

private lemma mem_counterexample_le_two {t : ℝ} (ht : t ∈ counterexampleTimeScale) : t ≤ 2 := by
  rcases mem_counterexample_iff.mp ht with rfl | ⟨n, rfl⟩ | rfl | rfl
  · norm_num
  · linarith [seqPt_lt_one n]
  · norm_num
  · exact le_rfl

private lemma mem_counterexample_nonneg {t : ℝ} (ht : t ∈ counterexampleTimeScale) : 0 ≤ t := by
  rcases mem_counterexample_iff.mp ht with rfl | ⟨n, rfl⟩ | rfl | rfl
  · exact le_rfl
  · exact (seqPt_pos n).le
  · norm_num
  · norm_num

private lemma subinterval_counterexample_eq :
    counterexampleTimeScale.subinterval 0 2
      zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two =
    counterexampleTimeScale := by
  ext t
  change t ∈ counterexampleTimeScale.subinterval 0 2
    zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two ↔
    t ∈ counterexampleTimeScale
  rw [mem_subinterval_iff]
  exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, mem_counterexample_nonneg ht, mem_counterexample_le_two ht⟩⟩

private lemma lt_two_le_one {t : ℝ} (ht : t ∈ counterexampleTimeScale) (ht2 : t < 2) : t ≤ 1 := by
  rcases mem_counterexample_iff.mp ht with rfl | ⟨n, rfl⟩ | rfl | rfl
  · norm_num
  · exact (seqPt_lt_one n).le
  · exact le_rfl
  · linarith

private lemma sigma_counterexample_one : counterexampleTimeScale.sigma 1 = 2 := by
  refine le_antisymm (sigma_le_of_lt two_mem_counterexampleTimeScale one_lt_two) ?_
  rw [sigma_eq_sInf ⟨2, two_mem_counterexampleTimeScale, one_lt_two⟩]
  refine le_csInf ⟨2, two_mem_counterexampleTimeScale, one_lt_two⟩ fun s ⟨hs, h1s⟩ ↦ ?_
  by_contra! hs2
  linarith [lt_two_le_one hs hs2, Set.mem_Ioi.mp h1s]

private lemma rho_counterexample_two : counterexampleTimeScale.rho 2 = 1 := by
  refine le_antisymm ?_ (le_rho_of_lt one_mem_counterexampleTimeScale one_lt_two)
  rw [rho_eq_sSup ⟨1, one_mem_counterexampleTimeScale, one_lt_two⟩]
  refine csSup_le ⟨1, one_mem_counterexampleTimeScale, one_lt_two⟩ fun s ⟨hs, hs2⟩ ↦ ?_
  exact lt_two_le_one hs hs2

private lemma two_notMem_kappa_counterexample :
    (2 : ℝ) ∉ counterexampleTimeScale.kappa := by
  intro h2
  rcases mem_kappa_iff.mp h2 with ⟨-, ⟨s, hs, h2s⟩ | hld⟩
  · linarith [mem_counterexample_le_two hs, Set.mem_Ioi.mp h2s]
  · linarith [hld.2.2, rho_counterexample_two]

private lemma isLeftDense_counterexample_one : counterexampleTimeScale.IsLeftDense 1 := by
  refine isLeftDense_iff_forall_pos.mpr ⟨one_mem_counterexampleTimeScale, fun δ hδ ↦ ?_⟩
  rcases Metric.tendsto_atTop.mp tendsto_seqPt δ hδ with ⟨N, hN⟩
  refine ⟨seqPt N, seqPt_mem_counterexample N, ?_, seqPt_lt_one N⟩
  have hd := hN N le_rfl
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (seqPt_lt_one N))] at hd
  linarith

private lemma kappa_counterexample_eq :
    counterexampleTimeScale.kappa = (counterexampleTimeScale : Set ℝ) \ {2} := by
  ext t
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ht ↦ ⟨counterexampleTimeScale.kappa_subset ht, fun h2 ↦ ?_⟩, fun ⟨ht, ht2⟩ ↦ ?_⟩
  · subst h2
    exact two_notMem_kappa_counterexample ht
  · have hlt : t < 2 := lt_of_le_of_ne (mem_counterexample_le_two ht) ht2
    exact mem_kappa_of_lt ht two_mem_counterexampleTimeScale hlt

/-- `1` belongs to the second derived set `counterexampleTimeScale.kappa2`. -/
theorem one_mem_kappa2_counterexampleTimeScale : (1 : ℝ) ∈ counterexampleTimeScale.kappa2 := by
  have hκ1 : (1 : ℝ) ∈ counterexampleTimeScale.kappa := by
    rw [kappa_counterexample_eq]
    exact ⟨one_mem_counterexampleTimeScale, by norm_num⟩
  have hne : counterexampleTimeScale.kappa.Nonempty := ⟨1, hκ1⟩
  rw [← kappa_kappaTimeScale counterexampleTimeScale hne]
  refine mem_kappa_iff.mpr ⟨hκ1, Or.inr (isLeftDense_iff_forall_pos.mpr ⟨hκ1, fun δ hδ ↦ ?_⟩)⟩
  rcases isLeftDense_iff_forall_pos.mp isLeftDense_counterexample_one with ⟨-, hnear⟩
  rcases hnear δ hδ with ⟨s, hs, hds, hs1⟩
  refine ⟨s, ?_, hds, hs1⟩
  change s ∈ counterexampleTimeScale.kappa
  rw [kappa_counterexample_eq]
  exact ⟨hs, fun h2 ↦ by rw [Set.mem_singleton_iff] at h2; linarith⟩

/-- The forward jump `counterexampleTimeScale.sigma 1 = 2` does not belong to
`counterexampleTimeScale.kappa`. -/
theorem sigma_one_notMem_kappa_counterexampleTimeScale :
    counterexampleTimeScale.sigma 1 ∉ counterexampleTimeScale.kappa := by
  rw [sigma_counterexample_one]
  exact two_notMem_kappa_counterexample

private lemma isolated_in_counterexample_of_ne_one {t : ℝ}
    (ht : t ∈ counterexampleTimeScale) (ht1 : t ≠ 1) :
    ∃ δ > 0, ∀ s ∈ counterexampleTimeScale, |s - t| < δ → s = t := by
  rcases mem_counterexample_iff.mp ht with rfl | ⟨n, rfl⟩ | rfl | rfl
  · refine ⟨1 / 4, by norm_num, fun s hs hd ↦ ?_⟩
    rcases mem_counterexample_iff.mp hs with rfl | ⟨m, rfl⟩ | rfl | rfl
    · rfl
    · have h1 : (1 / 2 : ℝ) ≤ seqPt m := by
        dsimp [seqPt]
        have h2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h3 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
        linarith
      rw [sub_zero, abs_of_pos (seqPt_pos m)] at hd
      linarith
    · rw [sub_zero, abs_of_pos zero_lt_one] at hd; linarith
    · rw [sub_zero, abs_of_pos zero_lt_two] at hd; linarith
  · let δ₁ := if n = 0 then (1 / 4 : ℝ) else seqPt n - seqPt (n - 1)
    let δ₂ := seqPt (n + 1) - seqPt n
    have hδ₁ : 0 < δ₁ := by
      dsimp [δ₁]
      split_ifs with hn
      · norm_num
      · exact sub_pos.mpr (seqPt_strictMono (Nat.pred_lt hn))
    have hδ₂ : 0 < δ₂ := sub_pos.mpr (seqPt_strictMono (Nat.lt_succ_self n))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd ↦ ?_⟩
    have hd1 : |s - seqPt n| < δ₁ := hd.trans_le (min_le_left _ _)
    have hd2 : |s - seqPt n| < δ₂ := hd.trans_le (min_le_right _ _)
    rcases mem_counterexample_iff.mp hs with rfl | ⟨m, rfl⟩ | rfl | rfl
    · exfalso
      by_cases hn : n = 0
      · subst hn
        have hval : seqPt 0 = 1 / 2 := by dsimp [seqPt]; norm_num
        dsimp [δ₁] at hd1
        rw [hval, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hd1
        linarith
      · have hpos : 0 < seqPt (n - 1) := seqPt_pos (n - 1)
        have hlt : seqPt (n - 1) < seqPt n := seqPt_strictMono (Nat.pred_lt hn)
        dsimp [δ₁] at hd1
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn), zero_sub, abs_neg,
          abs_of_pos (hpos.trans hlt)] at hd1
        linarith
    · by_contra hmn
      have hne_mn : m ≠ n := fun h ↦ hmn (congrArg seqPt h)
      rcases Nat.lt_or_gt_of_ne hne_mn with hlt | hgt
      · have hle : m ≤ n - 1 := Nat.le_pred_of_lt hlt
        have hn0 : n ≠ 0 := by omega
        have hstep : seqPt m ≤ seqPt (n - 1) := seqPt_strictMono.monotone hle
        have hlt' : seqPt m < seqPt n := seqPt_strictMono hlt
        dsimp [δ₁] at hd1
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn0),
          abs_of_neg (sub_neg.mpr hlt')] at hd1
        linarith
      · have hge : n + 1 ≤ m := hgt
        have hstep : seqPt (n + 1) ≤ seqPt m := seqPt_strictMono.monotone hge
        have hgt' : seqPt n < seqPt m := seqPt_strictMono hgt
        dsimp [δ₂] at hd2
        rw [abs_of_pos (sub_pos.mpr hgt')] at hd2
        linarith
    · exfalso
      have hlt : seqPt n < seqPt (n + 1) := seqPt_strictMono (Nat.lt_succ_self n)
      have hlt1 : seqPt (n + 1) < 1 := seqPt_lt_one (n + 1)
      dsimp [δ₂] at hd2
      rw [abs_of_pos (sub_pos.mpr (hlt.trans hlt1))] at hd2
      linarith
    · exfalso
      have hlt : seqPt n < seqPt (n + 1) := seqPt_strictMono (Nat.lt_succ_self n)
      have hlt1 : seqPt (n + 1) < 1 := seqPt_lt_one (n + 1)
      dsimp [δ₂] at hd2
      rw [abs_of_pos (sub_pos.mpr (by linarith : seqPt n < 2))] at hd2
      linarith
  · exact absurd rfl ht1
  · refine ⟨1 / 2, by norm_num, fun s hs hd ↦ ?_⟩
    rcases mem_counterexample_iff.mp hs with rfl | ⟨m, rfl⟩ | rfl | rfl
    · rw [zero_sub, abs_neg, abs_of_pos zero_lt_two] at hd; linarith
    · rw [abs_of_neg (by linarith [seqPt_lt_one m])] at hd; linarith [seqPt_lt_one m]
    · rw [abs_of_neg (by norm_num : (1 : ℝ) - 2 < 0)] at hd; linarith
    · rfl

/-- The indicator function `f = Set.indicator {1} (fun _ ↦ (1 : ℝ))` is right-dense continuous on
`counterexampleTimeScale`. -/
theorem isRdContinuous_indicator_one :
    counterexampleTimeScale.IsRdContinuous (Set.indicator {1} (fun _ ↦ (1 : ℝ))) := by
  let f : ℝ → ℝ := Set.indicator {1} (fun _ ↦ (1 : ℝ))
  refine isRdContinuous_iff.mpr ⟨fun t ht hσ ↦ ?_, fun t ht hld ↦ ?_⟩
  · have ht1 : t ≠ 1 := fun h1 ↦ by
      subst h1
      rw [sigma_counterexample_one] at hσ
      norm_num at hσ
    rcases isolated_in_counterexample_of_ne_one ht ht1 with ⟨δ, hδ, hiso⟩
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨δ, hδ, fun s hs hd ↦ ?_⟩
    rw [Real.dist_eq] at hd
    rw [hiso s hs hd, dist_self]
    exact hε
  · have ht1 : t = 1 := by
      by_contra ht1
      rcases isolated_in_counterexample_of_ne_one ht ht1 with ⟨δ, hδ, hiso⟩
      rcases (isLeftDense_iff_forall_pos.mp hld).2 δ hδ with ⟨s, hs, hds, hst⟩
      exact hst.ne (hiso s hs (abs_lt.mpr ⟨by linarith, by linarith⟩))
    subst ht1
    refine ⟨0, Metric.tendsto_nhdsWithin_nhds.mpr
      fun ε hε ↦ ⟨1, zero_lt_one, fun s ⟨_, hs1⟩ _ ↦ ?_⟩⟩
    have hne : s ≠ 1 := (Set.mem_Iio.mp hs1).ne
    simp [hne, hε]

/-- No function `u ∈ C_rd^{Δ²}(counterexampleTimeScale)` solves
`u^{ΔΔ}(t) - 3 * u^Δ(t) + 2 * u(t) = Set.indicator {1} 1 t` on
`counterexampleTimeScale.kappa2`. -/
theorem not_exists_sol_constInhom2_counterexample :
    ¬ ∃ u : ℝ → ℝ, counterexampleTimeScale.IsCrdDelta2 u ∧
      ∀ t ∈ counterexampleTimeScale.kappa2,
        counterexampleTimeScale.deltaDeriv2 u t + (-3) * counterexampleTimeScale.deltaDeriv u t +
          2 * u t = Set.indicator {1} (fun _ ↦ (1 : ℝ)) t := by
  rintro ⟨u, hu, hsol⟩
  have hκ1 : (1 : ℝ) ∈ counterexampleTimeScale.kappa :=
    counterexampleTimeScale.kappa2_subset_kappa one_mem_kappa2_counterexampleTimeScale
  have hne1 : counterexampleTimeScale.kappa.Nonempty := ⟨1, hκ1⟩
  let K := counterexampleTimeScale.kappaTimeScale hne1
  have hκ2 : (1 : ℝ) ∈ K.kappa := by
    rw [kappa_kappaTimeScale]
    exact one_mem_kappa2_counterexampleTimeScale
  have hseq_κ2 : ∀ n : ℕ, seqPt n ∈ counterexampleTimeScale.kappa2 := by
    intro n
    rw [← kappa_kappaTimeScale counterexampleTimeScale hne1]
    have hmem : seqPt n ∈ K := by
      change seqPt n ∈ counterexampleTimeScale.kappa
      rw [kappa_counterexample_eq]
      exact ⟨seqPt_mem_counterexample n,
        fun h2 ↦ by rw [Set.mem_singleton_iff] at h2; linarith [seqPt_lt_one n]⟩
    exact mem_kappa_of_lt hmem hκ1 (seqPt_lt_one n)
  have hseq_κ1 : ∀ n : ℕ, seqPt n ∈ K := fun n ↦
    counterexampleTimeScale.kappa2_subset_kappa (hseq_κ2 n)
  have hσK1 : K.sigma 1 = 1 := by
    refine le_antisymm ?_ (K.le_sigma 1)
    rw [sigma_eq_self]
    rintro ⟨s, hsK, h1s⟩
    have hs_diff : s ∈ (counterexampleTimeScale : Set ℝ) \ {2} := by
      rwa [← kappa_counterexample_eq]
    have hs2 : s < 2 := lt_of_le_of_ne (mem_counterexample_le_two hs_diff.1) hs_diff.2
    linarith [lt_two_le_one hs_diff.1 hs2, Set.mem_Ioi.mp h1s]
  have hu0 : Filter.Tendsto (fun n : ℕ ↦ u (seqPt n)) Filter.atTop (nhds (u 1)) :=
    (hu.1.continuousOn 1 one_mem_counterexampleTimeScale).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_seqPt
        (Filter.Eventually.of_forall seqPt_mem_counterexample))
  have hd1 : K.HasDeltaDerivAt (counterexampleTimeScale.deltaDeriv u)
      (K.deltaDeriv (counterexampleTimeScale.deltaDeriv u) 1) 1 := by
    rcases (hu.2 hne1).1 1 hκ2 with ⟨f', hf'⟩
    rwa [hf'.deltaDeriv_eq]
  have hu1 : Filter.Tendsto (fun n : ℕ ↦ counterexampleTimeScale.deltaDeriv u (seqPt n))
      Filter.atTop (nhds (counterexampleTimeScale.deltaDeriv u 1)) :=
    hd1.continuousWithinAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_seqPt
        (Filter.Eventually.of_forall fun n ↦ show seqPt n ∈ K from hseq_κ1 n))
  have hu2_eq : ∀ t : ℝ, counterexampleTimeScale.deltaDeriv2 u t =
      K.deltaDeriv (counterexampleTimeScale.deltaDeriv u) t := fun t ↦
    counterexampleTimeScale.deltaDeriv2_eq_of_nonempty hne1
  have hu2 : Filter.Tendsto (fun n : ℕ ↦ counterexampleTimeScale.deltaDeriv2 u (seqPt n))
      Filter.atTop (nhds (counterexampleTimeScale.deltaDeriv2 u 1)) := by
    simp_rw [hu2_eq]
    exact ((hu.2 hne1).2.1 1 hκ2 hσK1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_seqPt
        (Filter.Eventually.of_forall fun n ↦ by
          rw [kappa_kappaTimeScale]; exact hseq_κ2 n))
  have hlim_lhs : Filter.Tendsto
      (fun n : ℕ ↦ counterexampleTimeScale.deltaDeriv2 u (seqPt n) +
        (-3) * counterexampleTimeScale.deltaDeriv u (seqPt n) + 2 * u (seqPt n))
      Filter.atTop
      (nhds (counterexampleTimeScale.deltaDeriv2 u 1 +
        (-3) * counterexampleTimeScale.deltaDeriv u 1 + 2 * u 1)) :=
    (hu2.add (hu1.const_mul (-3))).add (hu0.const_mul 2)
  have hzero_seq : ∀ n : ℕ,
      counterexampleTimeScale.deltaDeriv2 u (seqPt n) +
        (-3) * counterexampleTimeScale.deltaDeriv u (seqPt n) + 2 * u (seqPt n) = 0 := by
    intro n
    rw [hsol (seqPt n) (hseq_κ2 n)]
    have hne : seqPt n ≠ 1 := (seqPt_lt_one n).ne
    simp [hne]
  have hlim_zero : counterexampleTimeScale.deltaDeriv2 u 1 +
      (-3) * counterexampleTimeScale.deltaDeriv u 1 + 2 * u 1 = 0 :=
    tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr fun n ↦ (hzero_seq n).symm)
  have h_one := hsol 1 one_mem_kappa2_counterexampleTimeScale
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem] at h_one
  linarith

/-- Theorem 1.3 of `arXiv:1008.3726v1` fails on `[0, 2]_{counterexampleTimeScale}` when the
derived-set forward-jump hypothesis `σ_S(S^{κ²}) ⊆ S^κ` is omitted, even though
`λ^2 - 3λ + 2 = 0` has distinct positive roots `1, 2` and `f = Set.indicator {1} 1 ∈ C_rd(S)`. -/
theorem not_hasHyersUlamStabilityConstInhom2_counterexample :
    ¬ HasHyersUlamStabilityConstInhom2 counterexampleTimeScale
      zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two
      (-3) 2 (Set.indicator {1} (fun _ ↦ (1 : ℝ))) := by
  rw [hasHyersUlamStabilityConstInhom2_iff]
  rintro ⟨K, _, hstab⟩
  let S := counterexampleTimeScale.subinterval 0 2
    zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two
  have hy0 : S.IsCrdDelta2 (fun _ ↦ 0) := isCrdDelta2_const S 0
  have happrox : ∀ t ∈ S.kappa2,
      |S.deltaDeriv2 (fun _ ↦ 0) t + (-3) * S.deltaDeriv (fun _ ↦ 0) t + 2 * (0 : ℝ) -
        Set.indicator {1} (fun _ ↦ (1 : ℝ)) t| ≤ 1 := by
    intro t _
    have hd1 : S.deltaDeriv (fun _ ↦ (0 : ℝ)) t = 0 := deltaDeriv_const S 0 t
    have hd2 : S.deltaDeriv2 (fun _ ↦ (0 : ℝ)) t = 0 := by
      by_cases hne : S.kappa.Nonempty
      · rw [S.deltaDeriv2_eq_of_nonempty hne]
        have hfn : S.deltaDeriv (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext (deltaDeriv_const S 0)
        rw [hfn, deltaDeriv_const]
      · exact S.deltaDeriv2_eq_zero_of_not_nonempty hne
    rw [hd1, hd2]
    simp only [mul_zero, add_zero, zero_sub, abs_neg]
    by_cases ht1 : t = 1
    · subst ht1; simp
    · simp [ht1]
  rcases hstab 1 zero_lt_one (fun _ ↦ 0) hy0 happrox with ⟨u, hu, hsol, -⟩
  rw [subinterval_counterexample_eq] at hu hsol
  exact not_exists_sol_constInhom2_counterexample ⟨u, hu, hsol⟩

/-- Theorem 1.5 of `arXiv:1008.3726v1` likewise fails on `[0, 2]_{counterexampleTimeScale}` when
`σ_S(S^{κ²}) ⊆ S^κ` is omitted, even with constant coefficients `p ≡ -3`, `q ≡ 2`, Riccati root
`z ≡ -1` (`1 + μ(z^σ - p) = 1 + 2μ > 0`, `1 - μ z = 1 + μ > 0`), and `f = Set.indicator {1} 1`. -/
theorem not_hasHyersUlamStabilityVar2_counterexample :
    ¬ HasHyersUlamStabilityVar2 counterexampleTimeScale
      zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two
      (fun _ ↦ -3) (fun _ ↦ 2) (Set.indicator {1} (fun _ ↦ (1 : ℝ))) := by
  rw [hasHyersUlamStabilityVar2_const_iff]
  exact not_hasHyersUlamStabilityConstInhom2_counterexample

/-- Joint-hypothesis counterexample to Theorem 1.3 (Eq. (1.2)) of `arXiv:1008.3726v1` when
`σ_S(S^{κ²}) ⊆ S^κ` is omitted: on `S = counterexampleTimeScale = [0, 2]_S`, `λ^2 - 3λ + 2 = 0`
has two distinct positive roots, `f = Set.indicator {1} 1 ∈ C_rd(S)`, `1 ∈ S^{κ²}` with
`σ_S(1) = 2 ∉ S^κ`, and yet `HasHyersUlamStabilityConstInhom2` fails. -/
theorem errata_constInhom2_counterexample :
    let S := counterexampleTimeScale.subinterval 0 2
      zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two
    let f : ℝ → ℝ := Set.indicator {1} (fun _ ↦ (1 : ℝ))
    HasTwoDistinctPosRoots (-3) 2 ∧
      S.IsRdContinuous f ∧
      (1 : ℝ) ∈ S.kappa2 ∧
      S.sigma 1 ∉ S.kappa ∧
      ¬ HasHyersUlamStabilityConstInhom2 counterexampleTimeScale
        zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two (-3) 2 f := by
  intro S f
  have hS : S = counterexampleTimeScale := subinterval_counterexample_eq
  refine ⟨hasTwoDistinctPosRoots_neg_three_two, ?_, ?_, ?_,
    not_hasHyersUlamStabilityConstInhom2_counterexample⟩
  · rw [hS]; exact isRdContinuous_indicator_one
  · rw [hS]; exact one_mem_kappa2_counterexampleTimeScale
  · rw [hS]; exact sigma_one_notMem_kappa_counterexampleTimeScale

/-- Joint-hypothesis counterexample to Theorem 1.5 (Eq. (1.4)) of `arXiv:1008.3726v1` when
`σ_S(S^{κ²}) ⊆ S^κ` is omitted: on `S = counterexampleTimeScale = [0, 2]_S` with `p ≡ -3`, `q ≡ 2`,
`f = Set.indicator {1} 1`, and constant Riccati solution `z ≡ -1`, all regularity, Riccati,
regressivity, and Duhamel boundedness hypotheses of Theorem 1.5 hold jointly while
`HasHyersUlamStabilityVar2` fails. -/
theorem errata_var2_counterexample :
    let S := counterexampleTimeScale.subinterval 0 2
      zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two
    let p : ℝ → ℝ := fun _ ↦ -3
    let q : ℝ → ℝ := fun _ ↦ 2
    let f : ℝ → ℝ := Set.indicator {1} (fun _ ↦ (1 : ℝ))
    let z : ℝ → ℝ := fun _ ↦ -1
    let d : ℝ → ℝ := fun t ↦ z (S.sigma t) - p t
    S.IsRdContinuous p ∧
      S.IsRdContinuous q ∧
      S.IsRdContinuous f ∧
      S.IsCrdDelta z ∧
      (∀ t ∈ S.kappa, S.deltaDeriv z t + p t * z t - z t * z (S.sigma t) = q t) ∧
      (∀ t ∈ counterexampleTimeScale.icc 0 2, 1 + S.mu t * d t ≠ 0) ∧
      (∀ t ∈ counterexampleTimeScale.icc 0 2, 1 - S.mu t * z t ≠ 0) ∧
      BddAbove ((fun t ↦ |S.exp d t 0| *
        S.deltaIntegral (fun s ↦ |S.exp d 0 (S.sigma s)|) 0 t) ''
          counterexampleTimeScale.icc 0 2) ∧
      BddAbove ((fun t ↦ |S.exp (fun s ↦ -z s) t 0| *
        S.deltaIntegral (fun s ↦ |S.exp (fun r ↦ -z r) 0 (S.sigma s)|) 0 t) ''
          counterexampleTimeScale.icc 0 2) ∧
      (1 : ℝ) ∈ S.kappa2 ∧
      S.sigma 1 ∉ S.kappa ∧
      ¬ HasHyersUlamStabilityVar2 counterexampleTimeScale
        zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two p q f := by
  intro S p q f z d
  have hp : S.IsRdContinuous p := isRdContinuous_const S (-3)
  have hq : S.IsRdContinuous q := isRdContinuous_const S 2
  have hf : S.IsRdContinuous f := by
    rw [show S = counterexampleTimeScale from subinterval_counterexample_eq]
    exact isRdContinuous_indicator_one
  have hz : S.IsCrdDelta z := isCrdDelta_const S (-1)
  have hric : ∀ t ∈ S.kappa, S.deltaDeriv z t + p t * z t - z t * z (S.sigma t) = q t := by
    intro t _
    change S.deltaDeriv (fun _ ↦ (-1 : ℝ)) t + (-3) * (-1) - (-1) * (-1) = 2
    rw [deltaDeriv_const]
    norm_num
  have hd_reg_icc : ∀ t ∈ counterexampleTimeScale.icc 0 2, 1 + S.mu t * d t ≠ 0 := by
    intro t _
    have hμ : 0 ≤ S.mu t := S.mu_nonneg t
    have hpos : 0 < 1 + S.mu t * d t := by
      change 0 < 1 + S.mu t * ((-1 : ℝ) - (-3))
      linarith
    exact hpos.ne'
  have hz_reg_icc : ∀ t ∈ counterexampleTimeScale.icc 0 2, 1 - S.mu t * z t ≠ 0 := by
    intro t _
    have hμ : 0 ≤ S.mu t := S.mu_nonneg t
    have hpos : 0 < 1 - S.mu t * z t := by
      change 0 < 1 - S.mu t * (-1 : ℝ)
      linarith
    exact hpos.ne'
  have haS : (0 : ℝ) ∈ S :=
    mem_subinterval_iff.mpr ⟨zero_mem_counterexampleTimeScale, le_rfl, zero_le_two⟩
  have hbS : (2 : ℝ) ∈ S :=
    mem_subinterval_iff.mpr ⟨two_mem_counterexampleTimeScale, zero_le_two, le_rfl⟩
  have hicc_eq : S.icc 0 2 = counterexampleTimeScale.icc 0 2 := by
    ext t
    simp only [S, mem_icc_iff, mem_subinterval_iff]
    tauto
  have hd_reg : S.IsRegressive d := isRegressive_iff.mpr
    ⟨(isRdContinuous_comp_sigma_of_continuousOn hz.continuousOn).sub hp, fun t ht ↦
      hd_reg_icc t (coe_subinterval counterexampleTimeScale 0 2
        zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two ▸ ht)⟩
  have hnegZ_reg : S.IsRegressive (fun s ↦ -z s) :=
    isRegressive_iff.mpr ⟨hz.isRdContinuous.neg, fun t ht ↦ by
      have h := hz_reg_icc t (coe_subinterval counterexampleTimeScale 0 2
        zero_mem_counterexampleTimeScale two_mem_counterexampleTimeScale zero_le_two ▸ ht)
      simpa [z, sub_eq_add_neg] using h⟩
  have hbdd₁ : BddAbove ((fun t ↦ |S.exp d t 0| *
      S.deltaIntegral (fun s ↦ |S.exp d 0 (S.sigma s)|) 0 t) ''
        counterexampleTimeScale.icc 0 2) := by
    rw [← hicc_eq]
    exact hd_reg.bddAbove_duhamel haS hbS zero_le_two
  have hbdd₂ : BddAbove ((fun t ↦ |S.exp (fun s ↦ -z s) t 0| *
      S.deltaIntegral (fun s ↦ |S.exp (fun r ↦ -z r) 0 (S.sigma s)|) 0 t) ''
        counterexampleTimeScale.icc 0 2) := by
    rw [← hicc_eq]
    exact hnegZ_reg.bddAbove_duhamel haS hbS zero_le_two
  have hS : S = counterexampleTimeScale := subinterval_counterexample_eq
  refine ⟨hp, hq, hf, hz, hric, hd_reg_icc, hz_reg_icc, hbdd₁, hbdd₂, ?_, ?_,
    not_hasHyersUlamStabilityVar2_counterexample⟩
  · rw [hS]; exact one_mem_kappa2_counterexampleTimeScale
  · rw [hS]; exact sigma_one_notMem_kappa_counterexampleTimeScale

end Papers.arxiv_1008_3726
