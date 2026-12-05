module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouxin Chen, Long Pei, "Existence and
   uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory",
   arXiv:1003.1441 (v1), https://arxiv.org/abs/1003.1441. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1003_1441.GoverningEquation
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dynamical Shooting Partition and Global Solution of `(3.12)`

This module formalizes the dynamical shooting analysis in Section 4 of Chen and Pei
(*Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian gauge
theory*, `arXiv:1003.1441v1`):

1. The shooting sets `betaNeg`, `betaZero`, and `betaPos` (`main.tex:506-512`) and Lemma 2
   (`main.tex:514-528`): for $m < -1$, $\mathbb{R}$ is the pairwise disjoint union
   $\beta^- \cup \beta^0 \cup \beta^+$.
2. Forward trapping via `(4.4)` and Lemma 3 (`main.tex:531-643`): $\beta^-$ and $\beta^+$
   are open and nonempty.
3. Lemma 4 (`main.tex:644-654`): $\beta^0$ is closed and nonempty, with $n > 0$ and
   $V(t; m, n) < -1$ for all $t \ge 0$ when $n \in \beta^0$.
4. Lemma 5 (`main.tex:655-664`): $\lim_{t \to \infty} V(t; m, n) = -1$ for $n \in \beta^0$.
5. Monotone comparison in the shooting slope $n$, Lemma 6 (`main.tex:665-683`), the unique
   critical shooting slope `shootSlope`, and the Remarks (`main.tex:931-935`) showing
   $\beta^- = (-\infty, \mathrm{shootSlope}\ m)$ and $\beta^+ = (\mathrm{shootSlope}\ m, \infty)$.
6. The global solution `critSol` of `(3.12)` (`main.tex:699-720`) and the general property
   that any solution of `IsModifiedBVP` satisfies $V < -1$, $V' < 0$, and strict
   antitonicity on $\mathbb{R}$.

## Main declarations

- `Papers.«arxiv-1003.1441».betaNeg`, `Papers.«arxiv-1003.1441».betaZero`,
  `Papers.«arxiv-1003.1441».betaPos`: the three shooting data sets.
- `Papers.«arxiv-1003.1441».betaNeg_union_betaZero_union_betaPos`: Lemma 2.
- `Papers.«arxiv-1003.1441».isOpen_betaNeg`, `Papers.«arxiv-1003.1441».isOpen_betaPos`:
  Lemma 3.
- `Papers.«arxiv-1003.1441».isClosed_betaZero`, `Papers.«arxiv-1003.1441».nonempty_betaZero`:
  Lemma 4.
- `Papers.«arxiv-1003.1441».tendsto_shootSol_atTop_of_mem_betaZero`: Lemma 5.
- `Papers.«arxiv-1003.1441».existsUnique_mem_betaZero`,
  `Papers.«arxiv-1003.1441».shootSlope`: Lemma 6 and the unique critical shooting slope.
- `Papers.«arxiv-1003.1441».betaNeg_eq_Iio`, `Papers.«arxiv-1003.1441».betaPos_eq_Ioi`:
  interval characterization from the Remarks.
- `Papers.«arxiv-1003.1441».critSol`, `Papers.«arxiv-1003.1441».critVel`,
  `Papers.«arxiv-1003.1441».isModifiedBVP_critSol`,
  `Papers.«arxiv-1003.1441».isModifiedBVP_strictAnti_lt_neg_one`: global solution of `(3.12)`
  and monotonicity/sign of arbitrary `(3.12)` solutions.

## Source correspondence

- `main.tex:506-528`: `betaNeg`, `betaZero`, `betaPos`, `pairwiseDisjoint_beta`,
  `betaNeg_union_betaZero_union_betaPos`.
- `main.tex:531-643`: `mem_betaPos_of_trapped`, `nonempty_betaNeg`, `isOpen_betaNeg`,
  `nonempty_betaPos`, `isOpen_betaPos`.
- `main.tex:644-664`: `isClosed_betaZero`, `nonempty_betaZero`,
  `shootSol_lt_neg_one_of_mem_betaZero`, `tendsto_shootSol_atTop_of_mem_betaZero`.
- `main.tex:665-683, 931-935`: `shootVel_lt_shootVel_of_lt`, `shootSol_lt_shootSol_of_lt`,
  `existsUnique_mem_betaZero`, `shootSlope`, `betaNeg_eq_Iio`, `betaPos_eq_Ioi`.
- `main.tex:699-720`: `critSol`, `critVel`, `isModifiedBVP_critSol`,
  `isModifiedBVP_strictAnti_lt_neg_one`.

## Formalization notes

- In `main.tex:519-520`, `650`, and `660`, the printed text refers to the equilibrium value
  as $0$ instead of $-1$ (the equilibrium of `(4.3)` is $V = -1$).
- In `main.tex:675`, the linearized comparison equation prints $w'' + w' = R'(\xi) w$ rather
  than $w'' + 3 w' = R'(\xi) w$.
- In `main.tex:931-933`, the Remarks print $m < 0$ instead of $m < -1$ and write
  $\beta^+ = (b, \infty)$ instead of $\beta^+ = (n, \infty)$.
-/

public section

namespace Papers.arxiv_1003_1441

open Filter MeasureTheory Set Topology

/-! ### 1. Shooting Sets $\beta^-$, $\beta^0$, $\beta^+$ and Partition -/

/-- Shooting set $\beta^-(m)$ of initial slopes $n$ for which $V_t(t; m, n)$ becomes
negative at some $t > 0$. -/
def betaNeg (m : ℝ) : Set ℝ :=
  {n | ∃ t > (0 : ℝ), shootVel m n t < 0}

private lemma betaNeg_eq_internal (m : ℝ) :
    betaNeg m = {n | ∃ t > (0 : ℝ), shootVel m n t < 0} := rfl

lemma betaNeg_def (m : ℝ) :
    betaNeg m = {n | ∃ t > (0 : ℝ), shootVel m n t < 0} :=
  betaNeg_eq_internal m

@[simp, grind =]
lemma mem_betaNeg_iff {m n : ℝ} :
    n ∈ betaNeg m ↔ ∃ t > (0 : ℝ), shootVel m n t < 0 := by
  rw [betaNeg_def]
  rfl

/-- Shooting set $\beta^0(m)$ of initial slopes $n$ for which $V_t(t; m, n) > 0$ and
$V(t; m, n) \le -1$ for all $t > 0$. -/
def betaZero (m : ℝ) : Set ℝ :=
  {n | ∀ t > (0 : ℝ), 0 < shootVel m n t ∧ shootSol m n t ≤ -1}

private lemma betaZero_eq_internal (m : ℝ) :
    betaZero m = {n | ∀ t > (0 : ℝ), 0 < shootVel m n t ∧ shootSol m n t ≤ -1} := rfl

lemma betaZero_def (m : ℝ) :
    betaZero m = {n | ∀ t > (0 : ℝ), 0 < shootVel m n t ∧ shootSol m n t ≤ -1} :=
  betaZero_eq_internal m

@[simp, grind =]
lemma mem_betaZero_iff {m n : ℝ} :
    n ∈ betaZero m ↔ ∀ t > (0 : ℝ), 0 < shootVel m n t ∧ shootSol m n t ≤ -1 := by
  rw [betaZero_def]
  rfl

/-- Shooting set $\beta^+(m)$ of initial slopes $n$ for which $V_t(t; m, n) > 0$ for all
$t \ge 0$ and $V(t; m, n) > -1$ for some $t > 0$. -/
def betaPos (m : ℝ) : Set ℝ :=
  {n | (∀ t ≥ (0 : ℝ), 0 < shootVel m n t) ∧ ∃ t > (0 : ℝ), -1 < shootSol m n t}

private lemma betaPos_eq_internal (m : ℝ) :
    betaPos m =
      {n | (∀ t ≥ (0 : ℝ), 0 < shootVel m n t) ∧ ∃ t > (0 : ℝ), -1 < shootSol m n t} := rfl

lemma betaPos_def (m : ℝ) :
    betaPos m =
      {n | (∀ t ≥ (0 : ℝ), 0 < shootVel m n t) ∧ ∃ t > (0 : ℝ), -1 < shootSol m n t} :=
  betaPos_eq_internal m

@[simp, grind =]
lemma mem_betaPos_iff {m n : ℝ} :
    n ∈ betaPos m ↔
      (∀ t ≥ (0 : ℝ), 0 < shootVel m n t) ∧ ∃ t > (0 : ℝ), -1 < shootSol m n t := by
  rw [betaPos_def]
  rfl

private lemma eventually_lt_right_of_hasDerivAt_neg {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hd : d < 0) : ∀ᶠ t in 𝓝[>] t₀, f t < f t₀ := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  filter_upwards [hslope (Iio_mem_nhds hd), self_mem_nhdsWithin] with t hlt ht
  have hsub : 0 < t - t₀ := sub_pos.mpr (mem_Ioi.mp ht)
  change slope f t₀ t < 0 at hlt
  rw [slope_def_field, div_lt_iff₀ hsub] at hlt
  linarith

private lemma eventually_lt_left_of_hasDerivAt_pos {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hd : 0 < d) : ∀ᶠ t in 𝓝[<] t₀, f t < f t₀ := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_lt (mem_Iio.mp ht))
  filter_upwards [hslope (Ioi_mem_nhds hd), self_mem_nhdsWithin] with t hgt ht
  have hsub : t - t₀ < 0 := sub_neg.mpr (mem_Iio.mp ht)
  change 0 < slope f t₀ t at hgt
  rw [slope_def_field, lt_div_iff_of_neg hsub, zero_mul] at hgt
  linarith

private lemma eventually_gt_right_of_hasDerivAt_pos {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hd : 0 < d) : ∀ᶠ t in 𝓝[>] t₀, f t₀ < f t := by
  filter_upwards [eventually_lt_right_of_hasDerivAt_neg hf.neg (neg_lt_zero.mpr hd)] with t ht
  change -f t < -f t₀ at ht
  linarith

private lemma eventually_gt_left_of_hasDerivAt_neg {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hd : d < 0) : ∀ᶠ t in 𝓝[<] t₀, f t₀ < f t := by
  filter_upwards [eventually_lt_left_of_hasDerivAt_pos hf.neg (neg_pos.mpr hd)] with t ht
  change -f t < -f t₀ at ht
  linarith

private lemma exists_first_zero_of_pos_of_exists_nonpos {f : ℝ → ℝ} (hf : Continuous f) {a t : ℝ}
    (ha : 0 < f a) (hat : a ≤ t) (ht : f t ≤ 0) :
    ∃ tstar > a, (∀ s ∈ Ico a tstar, 0 < f s) ∧ f tstar = 0 := by
  let S : Set ℝ := {s : ℝ | a ≤ s ∧ f s ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, hat, ht⟩
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Iic.preimage hf)
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_not : a ∉ S := fun h0 ↦ absurd h0.2 (not_le.mpr ha)
  have htstar_gt : a < tstar := lt_of_le_of_ne htstar_mem.1 fun heq ↦ ha_not (heq ▸ htstar_mem)
  have hIco : ∀ s ∈ Ico a tstar, 0 < f s := by
    intro s hs
    by_contra hs_le
    exact absurd (csInf_le hS_bdd ⟨hs.1, not_lt.mp hs_le⟩) (not_le.mpr hs.2)
  have hge0 : 0 ≤ f tstar := by
    have htend : Tendsto f (𝓝[<] tstar) (𝓝 (f tstar)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT htstar_gt] with s hs
    exact (hIco s ⟨hs.1.le, hs.2⟩).le
  exact ⟨tstar, htstar_gt, hIco, le_antisymm htstar_mem.2 hge0⟩

lemma disjoint_betaNeg_betaZero (m : ℝ) : Disjoint (betaNeg m) (betaZero m) := by
  rw [Set.disjoint_left]
  intro n hnNeg hnZero
  obtain ⟨t, ht, hvel⟩ := mem_betaNeg_iff.mp hnNeg
  exact absurd hvel (not_lt.mpr ((mem_betaZero_iff.mp hnZero) t ht).1.le)

lemma disjoint_betaNeg_betaPos (m : ℝ) : Disjoint (betaNeg m) (betaPos m) := by
  rw [Set.disjoint_left]
  intro n hnNeg hnPos
  obtain ⟨t, ht, hvel⟩ := mem_betaNeg_iff.mp hnNeg
  exact absurd hvel (not_lt.mpr ((mem_betaPos_iff.mp hnPos).1 t ht.le).le)

lemma disjoint_betaZero_betaPos (m : ℝ) : Disjoint (betaZero m) (betaPos m) := by
  rw [Set.disjoint_left]
  intro n hnZero hnPos
  obtain ⟨t, ht, hsol⟩ := (mem_betaPos_iff.mp hnPos).2
  exact absurd hsol (not_lt.mpr ((mem_betaZero_iff.mp hnZero) t ht).2)

/-- The three shooting sets $\beta^-(m)$, $\beta^0(m)$, and $\beta^+(m)$ are pairwise disjoint
for every $m \in \mathbb{R}$. -/
lemma pairwiseDisjoint_beta (m : ℝ) :
    ({betaNeg m, betaZero m, betaPos m} : Set (Set ℝ)).PairwiseDisjoint id := by
  simp only [PairwiseDisjoint, Set.Pairwise, mem_insert_iff, mem_singleton_iff, Function.onFun,
    id_eq]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
    first
    | exact absurd rfl hxy
    | exact disjoint_betaNeg_betaZero m
    | exact (disjoint_betaNeg_betaZero m).symm
    | exact disjoint_betaNeg_betaPos m
    | exact (disjoint_betaNeg_betaPos m).symm
    | exact disjoint_betaZero_betaPos m
    | exact (disjoint_betaZero_betaPos m).symm

/-- Every nonpositive initial slope lies in $\beta^-(m)$ when $m < -1$. -/
lemma nonpos_mem_betaNeg {m : ℝ} (hm : m < -1) : Iic (0 : ℝ) ⊆ betaNeg m := by
  intro n hn
  rw [mem_betaNeg_iff]
  rcases lt_or_eq_of_le (mem_Iic.mp hn) with hn_neg | rfl
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), shootVel m n t < 0 :=
      (continuous_shootVel_apply m n).continuousAt.eventually
        (Iio_mem_nhds (by simpa using hn_neg))
    have hev_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), shootVel m n t < 0 :=
      hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, hvel, ht0⟩ := (hev_gt.and self_mem_nhdsWithin).exists
    exact ⟨t, ht0, hvel⟩
  · have hderiv : HasDerivAt (shootVel m 0) (monopoleRHS m) 0 := by
      simpa using hasDerivAt_shootVel m 0 0
    have hev := eventually_lt_right_of_hasDerivAt_neg hderiv (monopoleRHS_lt_zero hm)
    obtain ⟨t, hlt, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, ht0, by simpa using hlt⟩

private lemma shootVel_pos_of_not_mem_betaNeg {m n : ℝ} (hm : m < -1) (hn : n ∉ betaNeg m) :
    ∀ t ≥ (0 : ℝ), 0 < shootVel m n t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [shootVel_zero]
    by_contra hle
    exact hn (nonpos_mem_betaNeg hm (not_lt.mp hle))
  · have hge : 0 ≤ shootVel m n t := by
      by_contra hlt
      exact hn (mem_betaNeg_iff.mpr ⟨t, ht0, not_le.mp hlt⟩)
    rcases eq_or_lt_of_le hge with heq | hpos
    · exfalso
      have heq0 : shootVel m n t = 0 := heq.symm
      rcases lt_trichotomy (shootSol m n t) (-1) with hlt | hsol | hgt
      · have hderiv : HasDerivAt (shootVel m n) (monopoleRHS (shootSol m n t)) t := by
          have hd := hasDerivAt_shootVel m n t
          rwa [heq0, mul_zero, zero_add] at hd
        obtain ⟨u, hult, hu⟩ := ((eventually_lt_right_of_hasDerivAt_neg hderiv
          (monopoleRHS_lt_zero hlt)).and self_mem_nhdsWithin).exists
        rw [heq0] at hult
        exact hn (mem_betaNeg_iff.mpr ⟨u, ht0.trans (mem_Ioi.mp hu), hult⟩)
      · have hconst : shootSol m n (t + (-t)) = -1 := by
          rw [shootSol_add, hsol, heq0, (shootSol_eq_neg_one_const (-t)).1]
        rw [add_neg_cancel, shootSol_zero] at hconst
        linarith
      · have hderiv : HasDerivAt (shootVel m n) (monopoleRHS (shootSol m n t)) t := by
          have hd := hasDerivAt_shootVel m n t
          rwa [heq0, mul_zero, zero_add] at hd
        obtain ⟨u, hult, hu⟩ := ((eventually_lt_left_of_hasDerivAt_pos hderiv
          (monopoleRHS_pos hgt)).and (Ioo_mem_nhdsLT ht0)).exists
        rw [heq0] at hult
        exact hn (mem_betaNeg_iff.mpr ⟨u, hu.1, hult⟩)
    · exact hpos

/-- For $m < -1$, the shooting sets $\beta^-(m)$, $\beta^0(m)$, and $\beta^+(m)$ partition
$\mathbb{R}$. -/
theorem betaNeg_union_betaZero_union_betaPos {m : ℝ} (hm : m < -1) :
    betaNeg m ∪ betaZero m ∪ betaPos m = Set.univ := by
  ext n
  refine ⟨fun _ ↦ mem_univ n, fun _ ↦ ?_⟩
  by_cases hnNeg : n ∈ betaNeg m
  · exact Or.inl (Or.inl hnNeg)
  · have hvel : ∀ t ≥ (0 : ℝ), 0 < shootVel m n t :=
      shootVel_pos_of_not_mem_betaNeg hm hnNeg
    by_cases hgt : ∃ t > (0 : ℝ), -1 < shootSol m n t
    · exact Or.inr (mem_betaPos_iff.mpr ⟨hvel, hgt⟩)
    · push Not at hgt
      exact Or.inl (Or.inr (mem_betaZero_iff.mpr fun t ht ↦ ⟨hvel t ht.le, hgt t ht⟩))

private lemma mem_betaPartition {m n : ℝ} (hm : m < -1) :
    n ∈ betaNeg m ∨ n ∈ betaZero m ∨ n ∈ betaPos m := by
  have hunion : n ∈ betaNeg m ∪ betaZero m ∪ betaPos m := by
    rw [betaNeg_union_betaZero_union_betaPos hm]
    exact mem_univ n
  rcases hunion with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### 2. Forward Trapping, Openness, and Nonemptiness -/

private lemma exp_three_mul_shootVel_sub (m n a b : ℝ) :
    Real.exp (3 * b) * shootVel m n b - Real.exp (3 * a) * shootVel m n a =
      ∫ s in a..b, monopoleRHS (shootSol m n s) * Real.exp (3 * s) := by
  have hEq (t : ℝ) : Real.exp (3 * t) * shootVel m n t =
      n + ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s) := by
    rw [shootVel_eq_integral, mul_comm (Real.exp (3 * t)), mul_assoc, ← Real.exp_add]
    simp
  rw [hEq b, hEq a]
  have hcont : Continuous fun s : ℝ ↦ monopoleRHS (shootSol m n s) * Real.exp (3 * s) :=
    (continuous_monopoleRHS.comp (continuous_shootSol_apply m n)).mul (by fun_prop)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  linarith

/-- Forward trapping criterion: for any $m, n \in \mathbb{R}$, if $V_t(t; m, n) > 0$ on
$[0, t_0]$ and $V(t_0; m, n) > -1$ for some $t_0 > 0$, then $n \in \beta^+(m)$. -/
lemma mem_betaPos_of_trapped {m n t₀ : ℝ} (ht₀ : 0 < t₀)
    (hvel : ∀ t ∈ Icc (0 : ℝ) t₀, 0 < shootVel m n t)
    (hgt : -1 < shootSol m n t₀) : n ∈ betaPos m := by
  rw [mem_betaPos_iff]
  refine ⟨fun t ht ↦ ?_, t₀, ht₀, hgt⟩
  by_cases ht_le : t ≤ t₀
  · exact hvel t ⟨ht, ht_le⟩
  · by_contra hle
    obtain ⟨t₁, ht₀_lt, hvel_Ico, ht₁_eq⟩ := exists_first_zero_of_pos_of_exists_nonpos
      (continuous_shootVel_apply m n) (hvel t₀ ⟨ht₀.le, le_rfl⟩)
      (not_le.mp ht_le).le (not_lt.mp hle)
    have hsol_mono : StrictMonoOn (shootSol m n) (Icc t₀ t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁)
        (continuous_shootSol_apply m n).continuousOn fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_shootSol m n s).deriv]
      exact hvel_Ico s ⟨hs.1.le, hs.2⟩
    have hsol_gt : ∀ s ∈ Icc t₀ t₁, -1 < shootSol m n s := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hgt
      · exact hgt.trans (hsol_mono ⟨le_rfl, ht₀_lt.le⟩ hs hlt)
    have hcont : Continuous fun s : ℝ ↦ monopoleRHS (shootSol m n s) * Real.exp (3 * s) :=
      (continuous_monopoleRHS.comp (continuous_shootSol_apply m n)).mul (by fun_prop)
    have hint_pos :
        0 < ∫ s in t₀..t₁, monopoleRHS (shootSol m n s) * Real.exp (3 * s) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hcont.intervalIntegrable t₀ t₁) (fun s hs ↦ ?_) ht₀_lt
      exact mul_pos (monopoleRHS_pos (hsol_gt s (Ioo_subset_Icc_self hs))) (Real.exp_pos _)
    have hsub := exp_three_mul_shootVel_sub m n t₀ t₁
    have hleft_pos : 0 < Real.exp (3 * t₀) * shootVel m n t₀ :=
      mul_pos (Real.exp_pos _) (hvel t₀ ⟨ht₀.le, le_rfl⟩)
    rw [ht₁_eq, mul_zero, zero_sub] at hsub
    linarith

/-- For $m < -1$, the shooting set $\beta^-(m)$ is nonempty. -/
lemma nonempty_betaNeg {m : ℝ} (hm : m < -1) : (betaNeg m).Nonempty :=
  ⟨0, nonpos_mem_betaNeg hm (le_refl 0)⟩

/-- For every $m \in \mathbb{R}$, the shooting set $\beta^-(m)$ is open. -/
lemma isOpen_betaNeg (m : ℝ) : IsOpen (betaNeg m) := by
  rw [isOpen_iff_mem_nhds]
  intro n₀ hn₀
  obtain ⟨t, ht, hvel⟩ := mem_betaNeg_iff.mp hn₀
  have hcont : Continuous fun n : ℝ ↦ shootVel m n t :=
    continuous_shootVel.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hopen : IsOpen {n : ℝ | shootVel m n t < 0} := isOpen_lt hcont continuous_const
  exact Filter.mem_of_superset (hopen.mem_nhds hvel) fun n hn ↦ mem_betaNeg_iff.mpr ⟨t, ht, hn⟩

/-- For every $m \in \mathbb{R}$, the shooting set $\beta^+(m)$ is nonempty. -/
lemma nonempty_betaPos (m : ℝ) : (betaPos m).Nonempty := by
  have hc_pos : 0 < (1 - Real.exp (-3 : ℝ)) / 3 := by
    have hexp : Real.exp (-3 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  let c₀ : ℝ := 2 * Real.exp 3
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let n : ℝ := max (c₀ + 1) ((-1 - m + c₀ + 1) / ((1 - Real.exp (-3)) / 3))
  have hn1 : c₀ + 1 ≤ n := le_max_left _ _
  have hn2 : (-1 - m + c₀ + 1) / ((1 - Real.exp (-3)) / 3) ≤ n := le_max_right _ _
  have hcont : Continuous fun s : ℝ ↦ monopoleRHS (shootSol m n s) * Real.exp (3 * s) :=
    (continuous_monopoleRHS.comp (continuous_shootSol_apply m n)).mul (by fun_prop)
  have hint_ge : ∀ t ∈ Icc (0 : ℝ) 1,
      -c₀ ≤ ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s) := by
    intro t ht
    have hmono : ∫ _ in (0 : ℝ)..t, (-c₀ : ℝ) ≤
        ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s) := by
      refine intervalIntegral.integral_mono_on ht.1 (continuous_const.intervalIntegrable 0 t)
        (hcont.intervalIntegrable 0 t) fun s hs ↦ ?_
      have hRHS := neg_two_lt_monopoleRHS (shootSol m n s)
      have hexp_pos : 0 < Real.exp (3 * s) := Real.exp_pos _
      have hexp_le : Real.exp (3 * s) ≤ Real.exp 3 :=
        Real.exp_le_exp.mpr (by linarith [hs.2.trans ht.2])
      dsimp only [c₀]
      nlinarith
    have hconst : ∫ _ in (0 : ℝ)..t, (-c₀ : ℝ) = t * (-c₀) := by
      simp [intervalIntegral.integral_const]
    nlinarith [ht.2]
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, 0 < shootVel m n t := fun t ht ↦ by
    rw [shootVel_eq_integral]
    exact mul_pos (by linarith [hint_ge t ht]) (Real.exp_pos _)
  have hsol : -1 < shootSol m n 1 := by
    rw [shootSol_eq_integral]
    have hc_inner : Continuous fun s₁ : ℝ ↦ Real.exp (-3 * s₁) *
        ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) := by
      have hc_prim := intervalIntegral.continuous_primitive
        (fun a b ↦ hcont.intervalIntegrable (μ := volume) a b) 0
      exact (by fun_prop : Continuous fun s₁ : ℝ ↦ Real.exp (-3 * s₁)).mul hc_prim
    have hdbl : -c₀ ≤ ∫ s₁ in (0 : ℝ)..1, Real.exp (-3 * s₁) *
        ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) := by
      have hmono : ∫ _ in (0 : ℝ)..1, (-c₀ : ℝ) ≤ ∫ s₁ in (0 : ℝ)..1, Real.exp (-3 * s₁) *
          ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (continuous_const.intervalIntegrable 0 1) (hc_inner.intervalIntegrable 0 1)
          fun s₁ hs₁ ↦ ?_
        have hexp_pos : 0 < Real.exp (-3 * s₁) := Real.exp_pos _
        have hexp_le : Real.exp (-3 * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs₁.1])
        have hin := hint_ge s₁ hs₁
        nlinarith
      simpa [intervalIntegral.integral_const] using hmono
    have hmul := (div_le_iff₀ hc_pos).mp hn2
    linarith
  exact ⟨n, mem_betaPos_of_trapped one_pos hvel hsol⟩

/-- For every $m \in \mathbb{R}$, the shooting set $\beta^+(m)$ is open. -/
lemma isOpen_betaPos (m : ℝ) : IsOpen (betaPos m) := by
  rw [isOpen_iff_mem_nhds]
  intro n₀ hn₀
  obtain ⟨hvel₀, t₀, ht₀, hgt₀⟩ := mem_betaPos_iff.mp hn₀
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < shootVel m p.2 p.1}
  have hcont_vel : Continuous fun p : ℝ × ℝ ↦ shootVel m p.2 p.1 :=
    continuous_shootVel.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hsub : Icc (0 : ℝ) t₀ ×ˢ {n₀} ⊆ U := by
    rintro ⟨t, n⟩ ⟨ht, rfl⟩
    exact hvel₀ t ht.1
  obtain ⟨_, v, _, hv_open, hsu, htv, huv⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton (isOpen_lt continuous_const hcont_vel) hsub
  have hcont_sol : Continuous fun n : ℝ ↦ shootSol m n t₀ :=
    continuous_shootSol.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let W : Set ℝ := v ∩ {n : ℝ | -1 < shootSol m n t₀}
  have hW_open : IsOpen W := hv_open.inter (isOpen_lt continuous_const hcont_sol)
  refine Filter.mem_of_superset (hW_open.mem_nhds ⟨htv rfl, hgt₀⟩) fun n hn ↦ ?_
  refine mem_betaPos_of_trapped ht₀ (fun t ht ↦ ?_) hn.2
  exact huv (mk_mem_prod (hsu ht) hn.1)

/-! ### 3. Closedness, Nonemptiness, and Asymptotic Limit on $\beta^0$ -/

/-- For $m < -1$, the critical shooting set $\beta^0(m)$ is closed. -/
lemma isClosed_betaZero {m : ℝ} (hm : m < -1) : IsClosed (betaZero m) := by
  rw [← isOpen_compl_iff]
  have hcompl : (betaZero m)ᶜ = betaNeg m ∪ betaPos m := by
    ext n
    simp only [mem_compl_iff, mem_union]
    refine ⟨fun hn0 ↦ ?_, ?_⟩
    · rcases mem_betaPartition hm (n := n) with h | h | h
      · exact Or.inl h
      · exact absurd h hn0
      · exact Or.inr h
    · rintro (h | h) hn0
      · exact (disjoint_betaNeg_betaZero m).notMem_of_mem_left h hn0
      · exact (disjoint_betaZero_betaPos m).notMem_of_mem_right h hn0
  rw [hcompl]
  exact (isOpen_betaNeg m).union (isOpen_betaPos m)

/-- For $m < -1$, the critical shooting set $\beta^0(m)$ is nonempty. -/
lemma nonempty_betaZero {m : ℝ} (hm : m < -1) : (betaZero m).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hunion : (univ : Set ℝ) ⊆ betaNeg m ∪ betaPos m := by
    have h := betaNeg_union_betaZero_union_betaPos hm
    rw [hne, union_empty] at h
    exact h.symm.subset
  obtain ⟨x, _, hx_neg, hx_pos⟩ := isPreconnected_univ (betaNeg m) (betaPos m)
    (isOpen_betaNeg m) (isOpen_betaPos m) hunion
    (by simpa using nonempty_betaNeg hm) (by simpa using nonempty_betaPos m)
  exact (disjoint_betaNeg_betaPos m).notMem_of_mem_left hx_neg hx_pos

lemma pos_of_mem_betaZero {m n : ℝ} (hm : m < -1) (hn : n ∈ betaZero m) : 0 < n := by
  by_contra hle
  exact (disjoint_betaNeg_betaZero m).notMem_of_mem_left
    (nonpos_mem_betaNeg hm (not_lt.mp hle)) hn

lemma strictMonoOn_shootSol_of_mem_betaZero {m n : ℝ} (hn : n ∈ betaZero m) :
    StrictMonoOn (shootSol m n) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_shootSol_apply m n).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_shootSol m n t).deriv]
  exact ((mem_betaZero_iff.mp hn) t ht).1

/-- For $m < -1$ and $n \in \beta^0(m)$, $V(t; m, n) < -1$ for all $t \ge 0$. -/
lemma shootSol_lt_neg_one_of_mem_betaZero {m n t : ℝ} (hm : m < -1)
    (hn : n ∈ betaZero m) (ht : 0 ≤ t) : shootSol m n t < -1 := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simpa using hm
  · have hlt := strictMonoOn_shootSol_of_mem_betaZero hn ht (mem_Ici.mpr (by linarith))
      (by linarith : t < t + 1)
    exact hlt.trans_le ((mem_betaZero_iff.mp hn) (t + 1) (by linarith)).2

/-- For $m < -1$ and $n \in \beta^0(m)$, the reversed-time solution $V(t; m, n)$ tends to $-1$
as $t \to \infty$. -/
theorem tendsto_shootSol_atTop_of_mem_betaZero {m n : ℝ} (hm : m < -1)
    (hn : n ∈ betaZero m) : Tendsto (shootSol m n) atTop (𝓝 (-1)) := by
  let f : ℝ → ℝ := fun t ↦ shootSol m n (max 0 t)
  have hf_mono : Monotone f := fun a b hab ↦ (strictMonoOn_shootSol_of_mem_betaZero hn).monotoneOn
    (le_max_left 0 a) (le_max_left 0 b) (max_le_max le_rfl hab)
  have hf_bdd : BddAbove (range f) := ⟨-1, fun _ ⟨t, ht⟩ ↦
    ht ▸ (shootSol_lt_neg_one_of_mem_betaZero hm hn (le_max_left 0 t)).le⟩
  let Vinf : ℝ := ⨆ t : ℝ, f t
  have hlim : Tendsto (shootSol m n) atTop (𝓝 Vinf) :=
    (tendsto_atTop_ciSup hf_mono hf_bdd).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [f, max_eq_right ht])
  have hle_Vinf : ∀ t ≥ (0 : ℝ), shootSol m n t ≤ Vinf := fun t ht ↦ by
    have hft : f t = shootSol m n t := by simp [f, max_eq_right ht]
    rw [← hft]
    exact le_ciSup hf_bdd t
  have hVinf_le : Vinf ≤ -1 :=
    ciSup_le fun t ↦ (shootSol_lt_neg_one_of_mem_betaZero hm hn (le_max_left 0 t)).le
  rcases eq_or_lt_of_le hVinf_le with hEq | hLt
  · rwa [← hEq]
  · exfalso
    let c : ℝ := -monopoleRHS Vinf
    have hc : 0 < c := by dsimp [c]; linarith [monopoleRHS_lt_zero hLt]
    have hRHS_le : ∀ s ≥ (0 : ℝ), monopoleRHS (shootSol m n s) ≤ -c := fun s hs ↦ by
      have hmono := strictMono_monopoleRHS.monotone (hle_Vinf s hs)
      dsimp [c]
      linarith
    have hcont : Continuous fun s : ℝ ↦ monopoleRHS (shootSol m n s) * Real.exp (3 * s) :=
      (continuous_monopoleRHS.comp (continuous_shootSol_apply m n)).mul (by fun_prop)
    have hcont_c : Continuous fun s : ℝ ↦ (-c) * Real.exp (3 * s) := by fun_prop
    have hvel_le : ∀ t ≥ (0 : ℝ),
        shootVel m n t ≤ (n - c * (Real.exp (3 * t) - 1) / 3) * Real.exp (-3 * t) := by
      intro t ht
      rw [shootVel_eq_integral]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hint_le : ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s) ≤
          ∫ s in (0 : ℝ)..t, (-c) * Real.exp (3 * s) :=
        intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
          (hcont_c.intervalIntegrable 0 t) fun s hs ↦
          mul_le_mul_of_nonneg_right (hRHS_le s hs.1) (Real.exp_pos _).le
      have hprim : ∀ s : ℝ,
          HasDerivAt (fun u ↦ (-c / 3) * Real.exp (3 * u)) ((-c) * Real.exp (3 * s)) s := by
        intro s
        have hexp : HasDerivAt (fun u ↦ Real.exp (3 * u)) (Real.exp (3 * s) * 3) s :=
          ((hasDerivAt_id s).const_mul 3).exp.congr_deriv (by simp only [id_eq]; ring)
        exact (hexp.const_mul (-c / 3)).congr_deriv (by ring)
      have hcalc : ∫ s in (0 : ℝ)..t, (-c) * Real.exp (3 * s) =
          -c * (Real.exp (3 * t) - 1) / 3 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
          (hcont_c.intervalIntegrable 0 t)]
        simp only [mul_zero, Real.exp_zero]
        ring
      linarith
    have hexp3 : Tendsto (fun t : ℝ ↦ Real.exp (3 * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
    have hlim_rhs : Tendsto (fun t : ℝ ↦ n - c * (Real.exp (3 * t) - 1) / 3) atTop atBot := by
      rw [tendsto_atBot]
      intro B
      filter_upwards [hexp3.eventually (eventually_gt_atTop (3 * (n - B) / c + 1))] with t ht
      have hmul := (div_lt_iff₀ hc).mp (by linarith : 3 * (n - B) / c < Real.exp (3 * t) - 1)
      linarith [mul_comm (Real.exp (3 * t) - 1) c]
    obtain ⟨t, htneg, ht1⟩ :=
      ((hlim_rhs.eventually (eventually_lt_atBot 0)).and (eventually_ge_atTop (1 : ℝ))).exists
    have hpos_vel := ((mem_betaZero_iff.mp hn) t (by linarith)).1
    have hle_vel := hvel_le t (by linarith)
    have hneg_vel := mul_neg_of_neg_of_pos htneg (Real.exp_pos (-3 * t))
    linarith

/-! ### 4. Monotone Comparison, Uniqueness of $\beta^0$, and Interval Partition -/

/-- Monotone comparison in the shooting slope $n$: for any $m \in \mathbb{R}$ and
$n_1 < n_2$, $V_t(t; m, n_1) < V_t(t; m, n_2)$ for all $t \ge 0$. -/
theorem shootVel_lt_shootVel_of_lt {m n₁ n₂ : ℝ} (hn : n₁ < n₂) :
    ∀ t ≥ (0 : ℝ), shootVel m n₁ t < shootVel m n₂ t := by
  let w : ℝ → ℝ := fun t ↦ shootSol m n₂ t - shootSol m n₁ t
  let w' : ℝ → ℝ := fun t ↦ shootVel m n₂ t - shootVel m n₁ t
  have hw0 : w 0 = 0 := by simp [w]
  have hw'0 : 0 < w' 0 := by simp [w', hn]
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦
    (hasDerivAt_shootSol m n₂ t).fun_sub (hasDerivAt_shootSol m n₁ t)
  have hw'_deriv : ∀ t : ℝ, HasDerivAt w'
      (-3 * w' t + (monopoleRHS (shootSol m n₂ t) - monopoleRHS (shootSol m n₁ t))) t := fun t ↦
    ((hasDerivAt_shootVel m n₂ t).fun_sub (hasDerivAt_shootVel m n₁ t)).congr_deriv (by ring)
  intro t ht
  by_contra hle
  have hcont_w' : Continuous w' :=
    (continuous_shootVel_apply m n₂).sub (continuous_shootVel_apply m n₁)
  obtain ⟨tstar, htstar_pos, hw'_Ico, hw'_tstar⟩ := exists_first_zero_of_pos_of_exists_nonpos
    hcont_w' hw'0 ht (by simpa [w'] using hle)
  have hw_mono : StrictMonoOn w (Icc 0 tstar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 tstar)
      ((continuous_shootSol_apply m n₂).sub
        (continuous_shootSol_apply m n₁)).continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hw_deriv s).deriv]
    exact hw'_Ico s ⟨hs.1.le, hs.2⟩
  have hsol_lt : shootSol m n₁ tstar < shootSol m n₂ tstar := by
    have hlt := hw_mono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos
    rw [hw0] at hlt
    dsimp only [w] at hlt
    linarith
  have hd_pos : HasDerivAt w'
      (monopoleRHS (shootSol m n₂ tstar) - monopoleRHS (shootSol m n₁ tstar)) tstar := by
    have hd := hw'_deriv tstar
    rwa [hw'_tstar, mul_zero, zero_add] at hd
  have hev := eventually_lt_left_of_hasDerivAt_pos hd_pos
    (sub_pos.mpr (strictMono_monopoleRHS hsol_lt))
  obtain ⟨u, hult, hu⟩ := (hev.and (Ioo_mem_nhdsLT htstar_pos)).exists
  rw [hw'_tstar] at hult
  exact absurd hult (not_lt.mpr (hw'_Ico u ⟨hu.1.le, hu.2⟩).le)

private lemma strictMonoOn_shootSol_sub_of_lt {m a b : ℝ} (hab : a < b) :
    StrictMonoOn (fun t ↦ shootSol m b t - shootSol m a t) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((continuous_shootSol_apply m b).sub (continuous_shootSol_apply m a)).continuousOn
    fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hd : HasDerivAt (fun t ↦ shootSol m b t - shootSol m a t)
      (shootVel m b s - shootVel m a s) s :=
    (hasDerivAt_shootSol m b s).fun_sub (hasDerivAt_shootSol m a s)
  rw [hd.deriv]
  exact sub_pos.mpr (shootVel_lt_shootVel_of_lt hab s hs.le)

/-- Monotone comparison in the shooting slope $n$: for any $m \in \mathbb{R}$ and
$n_1 < n_2$, $V(t; m, n_1) < V(t; m, n_2)$ for all $t > 0$. -/
theorem shootSol_lt_shootSol_of_lt {m n₁ n₂ : ℝ} (hn : n₁ < n₂) :
    ∀ t > (0 : ℝ), shootSol m n₁ t < shootSol m n₂ t := fun t ht ↦ by
  have hlt := strictMonoOn_shootSol_sub_of_lt (m := m) hn le_rfl ht.le ht
  simp only [shootSol_zero, sub_self] at hlt
  linarith

/-- For $m < -1$, the critical shooting set $\beta^0(m)$ is a singleton. -/
theorem existsUnique_mem_betaZero {m : ℝ} (hm : m < -1) :
    ∃! n : ℝ, n ∈ betaZero m := by
  have hlt_absurd : ∀ {a b : ℝ}, a ∈ betaZero m → b ∈ betaZero m → a < b → False := by
    intro a b ha hb hab
    have hw_mono := strictMonoOn_shootSol_sub_of_lt (m := m) hab
    have hw1_pos : 0 < shootSol m b 1 - shootSol m a 1 :=
      sub_pos.mpr (shootSol_lt_shootSol_of_lt hab 1 one_pos)
    have hlim0 : Tendsto (fun t ↦ shootSol m b t - shootSol m a t) atTop (𝓝 0) := by
      simpa using (tendsto_shootSol_atTop_of_mem_betaZero hm hb).sub
        (tendsto_shootSol_atTop_of_mem_betaZero hm ha)
    have hw1_le : shootSol m b 1 - shootSol m a 1 ≤ 0 := by
      refine ge_of_tendsto hlim0 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact hw_mono.monotoneOn zero_le_one (zero_le_one.trans ht) ht
    linarith
  obtain ⟨n₀, hn₀⟩ := nonempty_betaZero hm
  refine ⟨n₀, hn₀, fun n₁ hn₁ ↦ ?_⟩
  rcases lt_trichotomy n₁ n₀ with hlt | rfl | hgt
  · exact absurd hlt (hlt_absurd hn₁ hn₀)
  · rfl
  · exact absurd hgt (hlt_absurd hn₀ hn₁)

/-- The unique critical shooting slope $n(m) \in \beta^0(m)$ for $m < -1$, extended by $0$
for $m \ge -1$. -/
noncomputable def shootSlope (m : ℝ) : ℝ :=
  if hm : m < -1 then Classical.choose (existsUnique_mem_betaZero hm).exists else 0

lemma shootSlope_apply_of_ge {m : ℝ} (hm : -1 ≤ m) : shootSlope m = 0 := by
  simp [shootSlope, not_lt.mpr hm]

lemma shootSlope_mem_betaZero {m : ℝ} (hm : m < -1) : shootSlope m ∈ betaZero m := by
  have h := Classical.choose_spec (existsUnique_mem_betaZero hm).exists
  simpa [shootSlope, hm] using h

lemma eq_shootSlope_of_mem_betaZero {m n : ℝ} (hm : m < -1) (hn : n ∈ betaZero m) :
    n = shootSlope m :=
  (existsUnique_mem_betaZero hm).unique hn (shootSlope_mem_betaZero hm)

lemma mem_betaZero_iff_eq_shootSlope {m n : ℝ} (hm : m < -1) :
    n ∈ betaZero m ↔ n = shootSlope m :=
  ⟨eq_shootSlope_of_mem_betaZero hm, fun h ↦ h ▸ shootSlope_mem_betaZero hm⟩

lemma betaZero_eq_singleton {m : ℝ} (hm : m < -1) :
    betaZero m = {shootSlope m} := by
  ext n
  exact mem_betaZero_iff_eq_shootSlope hm

lemma shootSlope_pos {m : ℝ} (hm : m < -1) : 0 < shootSlope m :=
  pos_of_mem_betaZero hm (shootSlope_mem_betaZero hm)

/-- For $m < -1$, $\beta^-(m)$ equals the open ray $(-\infty, \mathrm{shootSlope}\ m)$. -/
theorem betaNeg_eq_Iio {m : ℝ} (hm : m < -1) :
    betaNeg m = Iio (shootSlope m) := by
  ext n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · exact (disjoint_betaNeg_betaZero m).notMem_of_mem_left hn (shootSlope_mem_betaZero hm)
    · obtain ⟨t, ht, hvel⟩ := mem_betaNeg_iff.mp hn
      have hcmp := shootVel_lt_shootVel_of_lt (m := m) hlt t ht.le
      have hpos := ((mem_betaZero_iff.mp (shootSlope_mem_betaZero hm)) t ht).1
      linarith
  · rcases mem_betaPartition hm (n := n) with h | h | h
    · exact h
    · have := eq_shootSlope_of_mem_betaZero hm h
      linarith [mem_Iio.mp hn]
    · obtain ⟨t, ht, hgt⟩ := (mem_betaPos_iff.mp h).2
      have hcmp := shootSol_lt_shootSol_of_lt (m := m) (mem_Iio.mp hn) t ht
      have hle := ((mem_betaZero_iff.mp (shootSlope_mem_betaZero hm)) t ht).2
      linarith

/-- For $m < -1$, $\beta^+(m)$ equals the open ray $(\mathrm{shootSlope}\ m, \infty)$. -/
theorem betaPos_eq_Ioi {m : ℝ} (hm : m < -1) :
    betaPos m = Ioi (shootSlope m) := by
  ext n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · exact (disjoint_betaZero_betaPos m).notMem_of_mem_right hn (shootSlope_mem_betaZero hm)
    · obtain ⟨t, ht, hgt⟩ := (mem_betaPos_iff.mp hn).2
      have hcmp := shootSol_lt_shootSol_of_lt (m := m) hlt t ht
      have hle' := ((mem_betaZero_iff.mp (shootSlope_mem_betaZero hm)) t ht).2
      linarith
  · rcases mem_betaPartition hm (n := n) with h | h | h
    · rw [betaNeg_eq_Iio hm] at h
      linarith [mem_Iio.mp h, mem_Ioi.mp hn]
    · have := eq_shootSlope_of_mem_betaZero hm h
      linarith [mem_Ioi.mp hn]
    · exact h

/-! ### 5. Global Solution of `(3.12)` and Forward Monotonicity -/

/-- Forward-time critical trajectory $V_m(s) = V(-s; m, \mathrm{shootSlope}\ m)$. -/
noncomputable def critSol (m s : ℝ) : ℝ :=
  shootSol m (shootSlope m) (-s)

/-- Velocity $V_m'(s) = -V_t(-s; m, \mathrm{shootSlope}\ m)$ of the critical trajectory. -/
noncomputable def critVel (m s : ℝ) : ℝ :=
  -shootVel m (shootSlope m) (-s)

private lemma critSol_eq_internal (m : ℝ) :
    critSol m = fun s ↦ shootSol m (shootSlope m) (-s) := rfl

lemma critSol_def (m : ℝ) :
    critSol m = fun s ↦ shootSol m (shootSlope m) (-s) :=
  critSol_eq_internal m

@[simp, grind =]
lemma critSol_apply (m s : ℝ) :
    critSol m s = shootSol m (shootSlope m) (-s) := by
  rw [critSol_def]

private lemma critVel_eq_internal (m : ℝ) :
    critVel m = fun s ↦ -shootVel m (shootSlope m) (-s) := rfl

lemma critVel_def (m : ℝ) :
    critVel m = fun s ↦ -shootVel m (shootSlope m) (-s) :=
  critVel_eq_internal m

@[simp, grind =]
lemma critVel_apply (m s : ℝ) :
    critVel m s = -shootVel m (shootSlope m) (-s) := by
  rw [critVel_def]

lemma critSol_zero (m : ℝ) : critSol m 0 = m := by
  simp [critSol_apply]

lemma critVel_zero (m : ℝ) : critVel m 0 = -shootSlope m := by
  simp [critVel_apply]

lemma critVel_zero_neg {m : ℝ} (hm : m < -1) : critVel m 0 < 0 := by
  rw [critVel_zero]
  linarith [shootSlope_pos hm]

lemma hasDerivAt_critSol (m s : ℝ) :
    HasDerivAt (critSol m) (critVel m s) s := by
  rw [critSol_def, critVel_apply]
  simpa only [Function.comp_def, smul_neg, mul_neg, mul_one] using
    (hasDerivAt_shootSol m (shootSlope m) (-s)).comp s (hasDerivAt_neg s)

lemma hasDerivAt_critVel (m s : ℝ) :
    HasDerivAt (critVel m) (3 * critVel m s + monopoleRHS (critSol m s)) s := by
  have hcomp :
      HasDerivAt (fun u ↦ shootVel m (shootSlope m) (-u))
        (-(-3 * shootVel m (shootSlope m) (-s) +
          monopoleRHS (shootSol m (shootSlope m) (-s)))) s := by
    simpa only [Function.comp_def, smul_neg, mul_neg, mul_one] using
      (hasDerivAt_shootVel m (shootSlope m) (-s)).comp s (hasDerivAt_neg s)
  rw [critVel_def]
  refine hcomp.neg.congr_deriv ?_
  rw [critSol_apply]
  dsimp only
  ring

lemma continuous_critSol (m : ℝ) : Continuous (critSol m) := by
  rw [critSol_def]
  exact (continuous_shootSol_apply m (shootSlope m)).comp continuous_neg

lemma continuous_critVel (m : ℝ) : Continuous (critVel m) := by
  rw [critVel_def]
  exact ((continuous_shootVel_apply m (shootSlope m)).comp continuous_neg).neg

lemma critVel_neg {m : ℝ} (hm : m < -1) (s : ℝ) : critVel m s < 0 := by
  rcases le_or_gt s 0 with hs | hs
  · rcases eq_or_lt_of_le hs with rfl | hs0
    · exact critVel_zero_neg hm
    · rw [critVel_apply]
      linarith [((mem_betaZero_iff.mp (shootSlope_mem_betaZero hm)) (-s) (neg_pos.mpr hs0)).1]
  · by_contra hle
    obtain ⟨sstar, hsstar_pos, hf_Ico, hf_sstar⟩ := exists_first_zero_of_pos_of_exists_nonpos
      (show Continuous fun u ↦ -critVel m u from (continuous_critVel m).neg)
      (by linarith [critVel_zero_neg hm]) hs.le (by linarith [not_lt.mp hle])
    have hvel_Ico : ∀ u ∈ Ico 0 sstar, critVel m u < 0 := fun u hu ↦ by
      have hu_pos : 0 < -critVel m u := hf_Ico u hu
      linarith
    have hvel_sstar : critVel m sstar = 0 := by linarith
    have hsol_anti : StrictAntiOn (critSol m) (Icc 0 sstar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 sstar)
        (continuous_critSol m).continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_critSol m u).deriv]
      exact hvel_Ico u ⟨hu.1.le, hu.2⟩
    have hsol_lt : critSol m sstar < -1 := by
      have hlt := hsol_anti ⟨le_rfl, hsstar_pos.le⟩ ⟨hsstar_pos.le, le_rfl⟩ hsstar_pos
      rw [critSol_zero] at hlt
      exact hlt.trans hm
    have hd_neg : HasDerivAt (critVel m) (monopoleRHS (critSol m sstar)) sstar := by
      have hd := hasDerivAt_critVel m sstar
      rwa [hvel_sstar, mul_zero, zero_add] at hd
    obtain ⟨u, hult, hu⟩ := ((eventually_gt_left_of_hasDerivAt_neg hd_neg
      (monopoleRHS_lt_zero hsol_lt)).and (Ioo_mem_nhdsLT hsstar_pos)).exists
    rw [hvel_sstar] at hult
    exact absurd hult (not_lt.mpr (hvel_Ico u ⟨hu.1.le, hu.2⟩).le)

lemma strictAnti_critSol {m : ℝ} (hm : m < -1) : StrictAnti (critSol m) :=
  strictAnti_of_deriv_neg fun s ↦ (hasDerivAt_critSol m s).deriv ▸ critVel_neg hm s

lemma critSol_lt_neg_one {m : ℝ} (hm : m < -1) (s : ℝ) : critSol m s < -1 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [critSol_apply]
    exact shootSol_lt_neg_one_of_mem_betaZero hm (shootSlope_mem_betaZero hm) (neg_nonneg.mpr hs)
  · have hlt := strictAnti_critSol hm hs
    rw [critSol_zero] at hlt
    exact hlt.trans hm

lemma critVel_deriv_neg {m : ℝ} (hm : m < -1) (s : ℝ) :
    3 * critVel m s + monopoleRHS (critSol m s) < 0 := by
  linarith [critVel_neg hm s, monopoleRHS_lt_zero (critSol_lt_neg_one hm s)]

lemma strictAnti_critVel {m : ℝ} (hm : m < -1) : StrictAnti (critVel m) :=
  strictAnti_of_deriv_neg fun s ↦ (hasDerivAt_critVel m s).deriv ▸ critVel_deriv_neg hm s

lemma strictAntiOn_critVel_nonneg {m : ℝ} (hm : m < -1) :
    StrictAntiOn (critVel m) (Ici 0) :=
  (strictAnti_critVel hm).strictAntiOn (Ici 0)

lemma critVel_le_neg_shootSlope {m s : ℝ} (hm : m < -1) (hs : 0 ≤ s) :
    critVel m s ≤ -shootSlope m := by
  simpa [critVel_zero] using (strictAnti_critVel hm).antitone hs

lemma tendsto_critSol_atBot {m : ℝ} (hm : m < -1) :
    Tendsto (critSol m) atBot (𝓝 (-1)) := by
  rw [critSol_def]
  exact (tendsto_shootSol_atTop_of_mem_betaZero hm (shootSlope_mem_betaZero hm)).comp
    tendsto_neg_atBot_atTop

lemma tendsto_critSol_atTop {m : ℝ} (hm : m < -1) :
    Tendsto (critSol m) atTop atBot := by
  have hle : ∀ s ≥ (0 : ℝ), critSol m s ≤ m - shootSlope m * s := fun s hs ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_critSol m u) ((continuous_critVel m).intervalIntegrable 0 s)
    have hint : ∫ u in (0 : ℝ)..s, critVel m u ≤ ∫ _ in (0 : ℝ)..s, (-shootSlope m : ℝ) :=
      intervalIntegral.integral_mono_on hs ((continuous_critVel m).intervalIntegrable 0 s)
        (continuous_const.intervalIntegrable 0 s) fun u hu ↦ critVel_le_neg_shootSlope hm hu.1
    have hconst : ∫ _ in (0 : ℝ)..s, (-shootSlope m : ℝ) = -shootSlope m * s := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [critSol_zero] at hftc
    linarith
  have hbot : Tendsto (fun s : ℝ ↦ m - shootSlope m * s) atTop atBot := by
    rw [tendsto_atBot]
    intro B
    filter_upwards [eventually_ge_atTop ((m - B) / shootSlope m)] with s hs
    have hmul := (div_le_iff₀' (shootSlope_pos hm)).mp hs
    linarith
  exact tendsto_atBot_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hle) hbot

/-- For every $m < -1$, the critical trajectory `critSol m` solves the modified two-point
boundary value problem. -/
theorem isModifiedBVP_critSol {m : ℝ} (hm : m < -1) : IsModifiedBVP (critSol m) :=
  ⟨critVel m, hasDerivAt_critSol m, hasDerivAt_critVel m,
    tendsto_critSol_atBot hm, tendsto_critSol_atTop hm⟩

private lemma isModifiedBVP_le_neg_one {V V' : ℝ → ℝ}
    (hV : ∀ s : ℝ, HasDerivAt V (V' s) s)
    (hV' : ∀ s : ℝ, HasDerivAt V' (3 * V' s + monopoleRHS (V s)) s)
    (hbot : Tendsto V atBot (𝓝 (-1))) (htop : Tendsto V atTop atBot) :
    ∀ s : ℝ, V s ≤ -1 := by
  have hcont_V : Continuous V := continuous_iff_continuousAt.mpr fun s ↦ (hV s).continuousAt
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀⟩ := hnot
  let ε : ℝ := (V s₀ + 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hbot_lt : ∀ᶠ s in atBot, V s < -1 + ε := hbot (Iio_mem_nhds (by linarith))
  have htop_lt : ∀ᶠ s in atTop, V s < -1 + ε := htop.eventually (eventually_lt_atBot (-1 + ε))
  obtain ⟨A, hA⟩ := eventually_atBot.mp hbot_lt
  obtain ⟨B, hB⟩ := eventually_atTop.mp htop_lt
  let a : ℝ := min A s₀
  let b : ℝ := max B s₀
  have hab : a ≤ b := (min_le_right A s₀).trans (le_max_right B s₀)
  obtain ⟨sstar, _, hsstar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont_V.continuousOn
  have hs₀_mem : s₀ ∈ Icc a b := ⟨min_le_right A s₀, le_max_right B s₀⟩
  have hle0 : V s₀ ≤ V sstar := hsstar_max hs₀_mem
  have hmax_all : ∀ s : ℝ, V s ≤ V sstar := fun s ↦ by
    by_cases hs : s ∈ Icc a b
    · exact hsstar_max hs
    · have hs_lt : V s < -1 + ε := by
        rcases not_and_or.mp hs with hla | hgb
        · exact hA s ((not_le.mp hla).le.trans (min_le_left A s₀))
        · exact hB s ((le_max_left B s₀).trans (not_le.mp hgb).le)
      have hlt_s0 : V s < V s₀ := by dsimp [ε] at hs_lt; linarith
      exact hlt_s0.le.trans hle0
  have hmax_local : IsLocalMax V sstar := Filter.Eventually.of_forall hmax_all
  have hV'star : V' sstar = 0 := hmax_local.hasDerivAt_eq_zero (hV sstar)
  have hd_pos : HasDerivAt V' (monopoleRHS (V sstar)) sstar := by
    have hd := hV' sstar
    rwa [hV'star, mul_zero, zero_add] at hd
  obtain ⟨U, hU_open, hsstar_U, hU_sub⟩ := mem_nhdsWithin.mp
    (eventually_gt_right_of_hasDerivAt_pos hd_pos (monopoleRHS_pos (hs₀.trans_le hle0)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hsstar_U)
  have hs₁_gt : sstar < sstar + δ / 2 := by linarith
  have hmono : StrictMonoOn V (Icc sstar (sstar + δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc sstar (sstar + δ / 2))
      hcont_V.continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hV u).deriv]
    have hu_ball : u ∈ Metric.ball sstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
      linarith [hu.2]
    have hgt := hU_sub ⟨hball hu_ball, hu.1⟩
    rwa [hV'star] at hgt
  linarith [hmono ⟨le_rfl, hs₁_gt.le⟩ ⟨hs₁_gt.le, le_rfl⟩ hs₁_gt, hmax_all (sstar + δ / 2)]

/-- Any solution $V$ of `IsModifiedBVP` satisfies $V(s) < -1$ and $V'(s) < 0$ for all
$s \in \mathbb{R}$, and hence is strictly decreasing on $\mathbb{R}$. -/
theorem isModifiedBVP_strictAnti_lt_neg_one {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    (∀ s : ℝ, V s < -1) ∧ (∀ s : ℝ, deriv V s < 0) ∧ StrictAnti V := by
  obtain ⟨V', hV, hV', hbot, htop⟩ := h
  have hderiv_eq : ∀ s : ℝ, deriv V s = V' s := fun s ↦ (hV s).deriv
  have hcont_V : Continuous V := continuous_iff_continuousAt.mpr fun s ↦ (hV s).continuousAt
  have hle_neg_one : ∀ s : ℝ, V s ≤ -1 := isModifiedBVP_le_neg_one hV hV' hbot htop
  have hlt_neg_one : ∀ s : ℝ, V s < -1 := fun s ↦ lt_of_le_of_ne (hle_neg_one s) fun hEq ↦ by
    have hmax_s : IsLocalMax V s := Filter.Eventually.of_forall fun u ↦ hEq ▸ hle_neg_one u
    have hV's : V' s = 0 := hmax_s.hasDerivAt_eq_zero (hV s)
    let W : ℝ → ℝ := fun u ↦ V (u + s)
    let W' : ℝ → ℝ := fun u ↦ V' (u + s)
    have hW : ∀ u : ℝ, HasDerivAt W (W' u) u := fun u ↦ by
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
        (hV (u + s)).comp u ((hasDerivAt_id u).add_const s)
    have hW' : ∀ u : ℝ, HasDerivAt W' (3 * W' u + monopoleRHS (W u)) u := fun u ↦ by
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
        (hV' (u + s)).comp u ((hasDerivAt_id u).add_const s)
    have hshoot := eq_shootSol_neg_of_forward hW hW'
    have hconst : ∀ u : ℝ, V u = -1 := fun u ↦ by
      have hu := (hshoot (-(u - s))).1
      have hW0 : W 0 = -1 := by simp [W, hEq]
      have hW'0 : -W' 0 = 0 := by simp [W', hV's]
      rw [hW0, hW'0, (shootSol_eq_neg_one_const _).1] at hu
      have harg : -(-(u - s)) + s = u := by ring
      simpa [W, harg] using hu
    obtain ⟨u, hu⟩ := (htop.eventually (eventually_lt_atBot (-2))).exists
    rw [hconst u] at hu
    linarith
  have hV'_neg : ∀ s : ℝ, V' s < 0 := by
    let g : ℝ → ℝ := fun s ↦ Real.exp (-3 * s) * V' s
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.exp (-3 * s) * monopoleRHS (V s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (-3 * u)) (Real.exp (-3 * s) * (-3)) s :=
        ((hasDerivAt_id s).const_mul (-3)).exp.congr_deriv (by simp only [id_eq]; ring)
      exact (hexp.mul (hV' s)).congr_deriv (by ring)
    have hg_anti : StrictAnti g := strictAnti_of_deriv_neg fun s ↦
      (hg_deriv s).deriv ▸ mul_neg_of_pos_of_neg (Real.exp_pos _)
        (monopoleRHS_lt_zero (hlt_neg_one s))
    intro s₀
    by_contra hge
    have hg0 : 0 ≤ g s₀ := mul_nonneg (Real.exp_pos _).le (not_lt.mp hge)
    have hV_mono : StrictMonoOn V (Iic s₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic s₀) hcont_V.continuousOn fun s hs ↦ ?_
      rw [interior_Iic] at hs
      rw [hderiv_eq s]
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hg0.trans_lt (hg_anti hs))
    have hlt_prev : V (s₀ - 1) < V s₀ :=
      hV_mono (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl) (by linarith)
    have hneg_one_le : -1 ≤ V (s₀ - 1) := by
      refine le_of_tendsto hbot ?_
      filter_upwards [eventually_le_atBot (s₀ - 1)] with s hs
      exact hV_mono.monotoneOn (mem_Iic.mpr (hs.trans (by linarith)))
        (mem_Iic.mpr (by linarith)) hs
    linarith [hlt_neg_one s₀]
  have hderiv_neg : ∀ s : ℝ, deriv V s < 0 := fun s ↦ (hderiv_eq s).symm ▸ hV'_neg s
  exact ⟨hlt_neg_one, hderiv_neg, strictAnti_of_deriv_neg hderiv_neg⟩

lemma isModifiedBVP_lt_neg_one {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) : V s < -1 :=
  (isModifiedBVP_strictAnti_lt_neg_one h).1 s

lemma isModifiedBVP_deriv_neg {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) : deriv V s < 0 :=
  (isModifiedBVP_strictAnti_lt_neg_one h).2.1 s

lemma isModifiedBVP_strictAnti {V : ℝ → ℝ} (h : IsModifiedBVP V) : StrictAnti V :=
  (isModifiedBVP_strictAnti_lt_neg_one h).2.2

/-- Every solution $V$ of `IsModifiedBVP` has slope $-\mathrm{shootSlope}\ (V(0))$ at $0$ and
agrees identically with $\mathrm{critSol}\ (V(0))$. -/
lemma isModifiedBVP_eq_critSol_zero {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    deriv V 0 = -shootSlope (V 0) ∧ ∀ s : ℝ, V s = critSol (V 0) s := by
  obtain ⟨V', hV, hV', hbot, htop⟩ := h
  have hprops := isModifiedBVP_strictAnti_lt_neg_one ⟨V', hV, hV', hbot, htop⟩
  have hm : V 0 < -1 := hprops.1 0
  have hV'_neg : ∀ s : ℝ, V' s < 0 := fun s ↦ (hV s).deriv ▸ hprops.2.1 s
  have hshoot := eq_shootSol_neg_of_forward hV hV'
  have hmem : -V' 0 ∈ betaZero (V 0) := by
    rw [mem_betaZero_iff]
    intro t _
    exact ⟨by rw [← (hshoot t).2]; linarith [hV'_neg (-t)],
      by rw [← (hshoot t).1]; exact (hprops.1 (-t)).le⟩
  have hslope : -V' 0 = shootSlope (V 0) := eq_shootSlope_of_mem_betaZero hm hmem
  refine ⟨by rw [(hV 0).deriv]; linarith, fun s ↦ ?_⟩
  have hs := (hshoot (-s)).1
  rw [neg_neg, hslope] at hs
  simpa [critSol_apply] using hs

end Papers.arxiv_1003_1441
