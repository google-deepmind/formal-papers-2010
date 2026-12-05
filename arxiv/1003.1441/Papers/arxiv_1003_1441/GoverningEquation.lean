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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Second-Order Equation and Global Shooting Flow

This module sets up the variable transformations and global initial-value problem from Sections 2–4
of Chen and Pei (*Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian
gauge theory*, `arXiv:1003.1441v1`):

1. The strictly increasing $C^1$ bijection $G \mapsto G - e^G$ from $(-\infty, 0)$ onto
   $(-\infty, -1)$ (`vOfG`), together with its inverse $Q$ (`qOfV`), derivative formula `(3.10)`,
   and boundary/quadratic bounds near $V = -1$ and $V = -\infty$.
2. The extended nonlinearity $R : \mathbb{R} \to \mathbb{R}$ (`monopoleRHS`, eq. `(3.11)`), proved
   to be $C^1$, strictly increasing, bounded below by $-2$, globally $4$-Lipschitz, and satisfying
   the comparison inequality $4(V + 1) < R(V)$ for $V < -1$.
3. The globally Lipschitz reversed-time first-order system `reversedField` for $V'' + 3V' = R(V)$
   `(4.3)`, its unique global solution `shootSol` and `shootVel` via
   `TauCeti.Analysis.ODE.GlobalSolution`, joint continuity in $(t, m, n)$, and integral
   representations `(4.4)` and corrected `(4.5)`.
4. Canonical predicates `IsModifiedBVP` for `(3.12)`, `IsLogEq` for `(3.5)`, `IsSqEq` for `(3.2)`,
   and `IsMonopoleBVP` for `(2.12)`.

## Main declarations

- `Papers.«arxiv-1003.1441».vOfG`, `Papers.«arxiv-1003.1441».qOfV`: the forward and inverse maps
  $V(G) = G - e^G$ and $Q(V)$.
- `Papers.«arxiv-1003.1441».monopoleRHS`: the extended right-hand side $R(V)$ in `(3.11)`.
- `Papers.«arxiv-1003.1441».reversedField`, `Papers.«arxiv-1003.1441».shootSol`,
  `Papers.«arxiv-1003.1441».shootVel`: the global solution of the shooting IVP `(4.3)`.
- `Papers.«arxiv-1003.1441».shootVel_eq_integral`, `Papers.«arxiv-1003.1441».shootSol_eq_integral`:
  integral representations `(4.4)` and corrected `(4.5)`.
- `Papers.«arxiv-1003.1441».IsSqEq`, `Papers.«arxiv-1003.1441».IsLogEq`,
  `Papers.«arxiv-1003.1441».IsModifiedBVP`, `Papers.«arxiv-1003.1441».monopoleScale`,
  `Papers.«arxiv-1003.1441».IsMonopoleBVP`: canonical BVP predicates for `(3.2)`, `(3.5)`, `(3.12)`,
  and `(2.12)`.

## Source correspondence

- `main.tex:330-338` (`(2.12)`): `monopoleScale`, `IsMonopoleBVP`.
- `main.tex:373-467` (`(3.2)`–`(3.12)`): `IsSqEq`, `IsLogEq`, `vOfG`, `qOfV`, `monopoleRHS`,
  `IsModifiedBVP`.
- `main.tex:491-543` (`(4.3)`–`(4.5)`): `reversedField`, `shootSol`, `shootVel`,
  `shootVel_eq_integral`, `shootSol_eq_integral`.

## Formalization notes

- In `(4.5)` (`main.tex:541`), the printed formula omits the factor $1/3$ in the linear-in-$n$ term
  $n(1 - e^{-3t})$; `shootSol_eq_integral` states and proves the corrected identity with $(n / 3)$.
-/

public section

namespace Papers.arxiv_1003_1441

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 1. The Transformation $V(G) = G - e^G$ and its Inverse $Q(V)$ -/

/-- Forward change of variable $V(G) = G - e^G$. -/
@[expose] noncomputable def vOfG (G : ℝ) : ℝ := G - Real.exp G

lemma vOfG_def : vOfG = fun G ↦ G - Real.exp G := rfl

@[simp, grind =]
lemma vOfG_apply (G : ℝ) : vOfG G = G - Real.exp G := rfl

lemma vOfG_zero : vOfG 0 = -1 := by simp [vOfG_apply]

lemma continuous_vOfG : Continuous vOfG := by
  rw [vOfG_def]
  fun_prop

lemma hasDerivAt_vOfG (G : ℝ) : HasDerivAt vOfG (1 - Real.exp G) G := by
  simpa [vOfG_def] using (hasDerivAt_id G).fun_sub (Real.hasDerivAt_exp G)

lemma strictMonoOn_vOfG : StrictMonoOn vOfG (Iic 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) continuous_vOfG.continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_vOfG x).deriv]
  linarith [Real.exp_lt_one_iff.mpr hx]

lemma vOfG_lt_neg_one {G : ℝ} (hG : G < 0) : vOfG G < -1 := by
  simpa [vOfG_zero] using strictMonoOn_vOfG hG.le le_rfl hG

lemma tendsto_vOfG_atBot : Tendsto vOfG atBot atBot := by
  have hle : ∀ G ≤ (0 : ℝ), vOfG G ≤ G := fun G _ ↦ by
    rw [vOfG_apply]
    linarith [Real.exp_pos G]
  exact tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono hle) tendsto_id

lemma exists_vOfG_eq {V : ℝ} (hV : V < -1) : ∃ G < (0 : ℝ), vOfG G = V := by
  obtain ⟨M, hM0, hMV⟩ : ∃ M < (0 : ℝ), vOfG M < V := by
    have hev := (tendsto_vOfG_atBot.eventually (eventually_lt_atBot V)).and
      (eventually_lt_atBot 0)
    obtain ⟨M, h1, h2⟩ := hev.exists
    exact ⟨M, h2, h1⟩
  have hmem : V ∈ Icc (vOfG M) (vOfG 0) := ⟨hMV.le, by simpa using hV.le⟩
  obtain ⟨G, hGmem, hGeq⟩ := intermediate_value_Icc hM0.le continuous_vOfG.continuousOn hmem
  have hG0 : G < 0 := lt_of_le_of_ne hGmem.2 fun h0 ↦ by
    rw [h0, vOfG_zero] at hGeq
    linarith
  exact ⟨G, hG0, hGeq⟩

/-- Inverse transformation $Q(V)$ on $(-\infty, -1)$ satisfying $Q(V) - e^{Q(V)} = V$,
extended by $0$ for $V \ge -1$. -/
noncomputable def qOfV (V : ℝ) : ℝ :=
  if h : V < -1 then Classical.choose (exists_vOfG_eq h) else 0

lemma qOfV_apply_of_ge {V : ℝ} (hV : -1 ≤ V) : qOfV V = 0 := by
  simp [qOfV, not_lt.mpr hV]

@[simp]
lemma qOfV_neg_one : qOfV (-1) = 0 :=
  qOfV_apply_of_ge le_rfl

lemma qOfV_lt_zero {V : ℝ} (hV : V < -1) : qOfV V < 0 := by
  have hq : qOfV V = Classical.choose (exists_vOfG_eq hV) := by
    unfold qOfV
    split_ifs
    rfl
  rw [hq]
  exact (Classical.choose_spec (exists_vOfG_eq hV)).1

lemma vOfG_qOfV {V : ℝ} (hV : V < -1) : vOfG (qOfV V) = V := by
  have hq : qOfV V = Classical.choose (exists_vOfG_eq hV) := by
    unfold qOfV
    split_ifs
    rfl
  rw [hq]
  exact (Classical.choose_spec (exists_vOfG_eq hV)).2

lemma qOfV_sub_exp {V : ℝ} (hV : V < -1) : qOfV V - Real.exp (qOfV V) = V := by
  simpa [vOfG_apply] using vOfG_qOfV hV

lemma qOfV_vOfG {G : ℝ} (hG : G < 0) : qOfV (vOfG G) = G := by
  have hV : vOfG G < -1 := vOfG_lt_neg_one hG
  exact strictMonoOn_vOfG.injOn (qOfV_lt_zero hV).le hG.le (vOfG_qOfV hV)

lemma strictMonoOn_qOfV : StrictMonoOn qOfV (Iio (-1)) := by
  intro a ha b hb hab
  by_contra hba
  have hle : qOfV b ≤ qOfV a := not_lt.mp hba
  rcases hle.eq_or_lt with heq | hlt
  · have := congrArg vOfG heq
    rw [vOfG_qOfV hb, vOfG_qOfV ha] at this
    linarith
  · have hltV := strictMonoOn_vOfG (qOfV_lt_zero hb).le (qOfV_lt_zero ha).le hlt
    rw [vOfG_qOfV hb, vOfG_qOfV ha] at hltV
    linarith

lemma lt_qOfV_of_lt_neg_one {V : ℝ} (hV : V < -1) : V < qOfV V := by
  have h := qOfV_sub_exp hV
  linarith [Real.exp_pos (qOfV V)]

lemma qOfV_lt_add_one {V : ℝ} (hV : V < -1) : qOfV V < V + 1 := by
  have h := qOfV_sub_exp hV
  have hexp : Real.exp (qOfV V) < 1 := Real.exp_lt_one_iff.mpr (qOfV_lt_zero hV)
  linarith

lemma tendsto_qOfV_atBot : Tendsto qOfV atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ (tendsto_id.atBot_add (tendsto_const_nhds (x := (1 : ℝ))))
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with V hV
  exact (qOfV_lt_add_one hV).le

lemma tendsto_qOfV_neg_one_left : Tendsto qOfV (𝓝[<] (-1)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hvδ : vOfG (-δ) < -1 := vOfG_lt_neg_one (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hvδ, self_mem_nhdsWithin] with V hVmem hVlt
  have hq_gt : -δ < qOfV V := by
    rw [← qOfV_vOfG (show -δ < 0 by linarith)]
    exact strictMonoOn_qOfV hvδ hVlt hVmem.1
  have hq_lt : qOfV V < 0 := qOfV_lt_zero hVlt
  rw [Real.dist_eq, sub_zero, abs_of_neg hq_lt]
  linarith [min_le_left (ε / 2) (1 / 2)]

lemma continuousAt_qOfV {V : ℝ} (hV : V < -1) : ContinuousAt qOfV V := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hq0 : qOfV V < 0 := qOfV_lt_zero hV
  let ε' : ℝ := min (ε / 2) (-qOfV V / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by linarith)
  have hlt1 : qOfV V - ε' < qOfV V := by linarith
  have hlt2 : qOfV V < qOfV V + ε' := by linarith
  have hle_right : ε' ≤ -qOfV V / 2 := min_le_right _ _
  have hneg2 : qOfV V + ε' < 0 := by linarith
  have ha : vOfG (qOfV V - ε') < V := by
    have h := strictMonoOn_vOfG (mem_Iic.mpr (by linarith)) hq0.le hlt1
    rwa [vOfG_qOfV hV] at h
  have hb : V < vOfG (qOfV V + ε') := by
    have h := strictMonoOn_vOfG hq0.le hneg2.le hlt2
    rwa [vOfG_qOfV hV] at h
  have hIoo : Ioo (vOfG (qOfV V - ε')) (vOfG (qOfV V + ε')) ∈ 𝓝 V :=
    Ioo_mem_nhds ha hb
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hIoo
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hymem := hball hy
  have hy_lt : y < -1 := lt_trans hymem.2 (vOfG_lt_neg_one hneg2)
  have hy1 : qOfV V - ε' < qOfV y := by
    rw [← qOfV_vOfG (show qOfV V - ε' < 0 by linarith)]
    exact strictMonoOn_qOfV (vOfG_lt_neg_one (by linarith)) hy_lt hymem.1
  have hy2 : qOfV y < qOfV V + ε' := by
    rw [← qOfV_vOfG hneg2]
    exact strictMonoOn_qOfV hy_lt (vOfG_lt_neg_one hneg2) hymem.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left (ε / 2) (-qOfV V / 2)]

lemma continuous_qOfV : Continuous qOfV := by
  rw [continuous_iff_continuousAt]
  intro V
  rcases lt_trichotomy V (-1) with hlt | rfl | hgt
  · exact continuousAt_qOfV hlt
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_qOfV_neg_one_left ε hε
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    by_cases hy1 : y < -1
    · simpa [qOfV_neg_one] using hlt hy1 hy
    · rw [qOfV_apply_of_ge (not_lt.mp hy1), qOfV_neg_one, dist_self]
      exact hε
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦
        (qOfV_apply_of_ge (le_of_lt hy)).symm)

lemma continuousOn_qOfV : ContinuousOn qOfV (Iio (-1)) :=
  continuous_qOfV.continuousOn

lemma hasDerivAt_qOfV {V : ℝ} (hV : V < -1) :
    HasDerivAt qOfV (1 / (1 - Real.exp (qOfV V))) V := by
  have hne : 1 - Real.exp (qOfV V) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (qOfV_lt_zero hV))).ne'
  rw [one_div]
  refine (hasDerivAt_vOfG (qOfV V)).of_local_left_inverse (continuousAt_qOfV hV) hne ?_
  filter_upwards [Iio_mem_nhds hV] with y hy
  exact vOfG_qOfV hy

lemma exp_sub_one_sub_bounds {G : ℝ} (hG1 : -1 ≤ G) (hG0 : G ≤ 0) :
    Real.exp (-1) / 2 * G ^ 2 ≤ Real.exp G - 1 - G ∧
      Real.exp G - 1 - G ≤ 1 / 2 * G ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x - 1 - x - Real.exp (-1) / 2 * x ^ 2
  let g : ℝ → ℝ := fun x ↦ 1 / 2 * x ^ 2 - (Real.exp x - 1 - x)
  have hf' : ∀ x : ℝ, HasDerivAt f (Real.exp x - 1 - Real.exp (-1) * x) x := fun x ↦ by
    have h := ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x 1)).fun_sub (hasDerivAt_id x)
    have h2 := ((hasDerivAt_pow 2 x).const_mul (Real.exp (-1) / 2))
    exact (h.fun_sub h2).congr_deriv (by ring)
  have hg' : ∀ x : ℝ, HasDerivAt g (x - (Real.exp x - 1)) x := fun x ↦ by
    have h1 := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    have h2 := ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x 1)).fun_sub (hasDerivAt_id x)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hf'' : ∀ x ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (fun t ↦ Real.exp t - 1 - Real.exp (-1) * t)
        (Real.exp x - Real.exp (-1)) x := fun x _ ↦ by
    have h1 := (Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x 1)
    have h2 := ((hasDerivAt_id x).const_mul (Real.exp (-1)))
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hf'_nonpos : ∀ x ∈ Icc (-1 : ℝ) 0, Real.exp x - 1 - Real.exp (-1) * x ≤ 0 := by
    intro x hx
    have hmono : MonotoneOn (fun t ↦ Real.exp t - 1 - Real.exp (-1) * t) (Icc (-1) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 0) (by fun_prop)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hf'' t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hf'' t (Ioo_subset_Icc_self ht)).deriv]
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr ht.1.le)
    have h0 := hmono hx ⟨by norm_num, le_rfl⟩ hx.2
    simpa using h0
  have hg'_nonpos : ∀ x ∈ Icc (-1 : ℝ) 0, x - (Real.exp x - 1) ≤ 0 := fun x _ ↦ by
    linarith [Real.add_one_le_exp x]
  have hf_anti : AntitoneOn f (Icc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) (by fun_prop)
      (fun t _ ↦ (hf' t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hf' t).deriv]
    exact hf'_nonpos t (Ioo_subset_Icc_self ht)
  have hg_anti : AntitoneOn g (Icc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) (by fun_prop)
      (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg' t).deriv]
    exact hg'_nonpos t (Ioo_subset_Icc_self ht)
  have hf_ge : 0 ≤ f G := by
    simpa [f] using hf_anti ⟨hG1, hG0⟩ ⟨by norm_num, le_rfl⟩ hG0
  have hg_ge : 0 ≤ g G := by
    simpa [g] using hg_anti ⟨hG1, hG0⟩ ⟨by norm_num, le_rfl⟩ hG0
  dsimp only [f, g] at hf_ge hg_ge
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Extended Nonlinearity $R(V)$ (`(3.11)`) -/

/-- The extended right-hand side $R(V)$ in `(3.11)`:
$-2(1 - e^{Q(V)})^2$ for $V < -1$, and $4(V + 1)$ for $V \ge -1$. -/
noncomputable def monopoleRHS (V : ℝ) : ℝ :=
  if V < -1 then -2 * (1 - Real.exp (qOfV V)) ^ 2 else 4 * (V + 1)

private lemma monopoleRHS_eq_internal (V : ℝ) :
    monopoleRHS V = if V < -1 then -2 * (1 - Real.exp (qOfV V)) ^ 2 else 4 * (V + 1) :=
  rfl

lemma monopoleRHS_def :
    monopoleRHS = fun V ↦ if V < -1 then -2 * (1 - Real.exp (qOfV V)) ^ 2 else 4 * (V + 1) :=
  funext monopoleRHS_eq_internal

lemma monopoleRHS_of_lt {V : ℝ} (hV : V < -1) :
    monopoleRHS V = -2 * (1 - Real.exp (qOfV V)) ^ 2 := by
  rw [monopoleRHS_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hV h

lemma monopoleRHS_of_ge {V : ℝ} (hV : -1 ≤ V) :
    monopoleRHS V = 4 * (V + 1) := by
  rw [monopoleRHS_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hV)

@[simp]
lemma monopoleRHS_neg_one : monopoleRHS (-1) = 0 := by
  simp [monopoleRHS_of_ge le_rfl]

lemma monopoleRHS_lt_zero {V : ℝ} (hV : V < -1) : monopoleRHS V < 0 := by
  rw [monopoleRHS_of_lt hV]
  have hlt : Real.exp (qOfV V) < 1 := Real.exp_lt_one_iff.mpr (qOfV_lt_zero hV)
  have hsq : 0 < (1 - Real.exp (qOfV V)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
  linarith

lemma monopoleRHS_pos {V : ℝ} (hV : -1 < V) : 0 < monopoleRHS V := by
  rw [monopoleRHS_of_ge hV.le]
  linarith

lemma neg_two_lt_monopoleRHS (V : ℝ) : -2 < monopoleRHS V := by
  by_cases hV : V < -1
  · rw [monopoleRHS_of_lt hV]
    have h0 : 0 < Real.exp (qOfV V) := Real.exp_pos _
    have h1 : Real.exp (qOfV V) < 1 := Real.exp_lt_one_iff.mpr (qOfV_lt_zero hV)
    have hsq : (1 - Real.exp (qOfV V)) ^ 2 < 1 := by
      nlinarith
    linarith
  · rw [monopoleRHS_of_ge (not_lt.mp hV)]
    linarith [not_lt.mp hV]

lemma continuous_monopoleRHS : Continuous monopoleRHS := by
  rw [continuous_iff_continuousAt]
  intro V
  rcases lt_trichotomy V (-1) with hlt | rfl | hgt
  · have hcont : Continuous fun x ↦ -2 * (1 - Real.exp (qOfV x)) ^ 2 := by
      have hq := continuous_qOfV
      fun_prop
    exact hcont.continuousAt.congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦
      (monopoleRHS_of_lt hx).symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hc : Continuous fun x : ℝ ↦ -2 * (1 - Real.exp (qOfV x)) ^ 2 := by
      have hq := continuous_qOfV
      fun_prop
    have htend : Tendsto (fun x ↦ -2 * (1 - Real.exp (qOfV x)) ^ 2) (𝓝[<] (-1)) (𝓝 0) := by
      have hval : (-2 : ℝ) * (1 - Real.exp (qOfV (-1))) ^ 2 = 0 := by simp [qOfV_neg_one]
      have ht := (hc.continuousAt (x := -1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (-1)))
      rwa [hval] at ht
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    refine ⟨min δ₁ (ε / 4), lt_min hδ₁ (by positivity), fun {y} hy ↦ ?_⟩
    by_cases hy1 : y < -1
    · have hy' : dist y (-1) < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
      simpa [monopoleRHS_of_lt hy1, monopoleRHS_neg_one] using h1 hy1 hy'
    · have hyge : -1 ≤ y := not_lt.mp hy1
      have hy' : dist y (-1) < ε / 4 := lt_of_lt_of_le hy (min_le_right _ _)
      rw [monopoleRHS_of_ge hyge, monopoleRHS_neg_one, Real.dist_eq, sub_zero,
        abs_of_nonneg (by linarith)]
      rw [Real.dist_eq, abs_lt] at hy'
      linarith [hy'.2]
  · exact ((continuous_const.mul (continuous_id.add continuous_const)).continuousAt).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦
        (monopoleRHS_of_ge hx.le).symm)

lemma hasDerivAt_monopoleRHS_of_lt {V : ℝ} (hV : V < -1) :
    HasDerivAt monopoleRHS (4 * Real.exp (qOfV V)) V := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (qOfV x))
      (Real.exp (qOfV V) * (1 / (1 - Real.exp (qOfV V)))) V :=
    (hasDerivAt_qOfV hV).exp
  have h1 : HasDerivAt (fun x ↦ 1 - Real.exp (qOfV x))
      (0 - Real.exp (qOfV V) * (1 / (1 - Real.exp (qOfV V)))) V :=
    (hasDerivAt_const V 1).fun_sub hexp
  have h2 : HasDerivAt (fun x ↦ -2 * (1 - Real.exp (qOfV x)) ^ 2) (4 * Real.exp (qOfV V)) V := by
    have hmul := ((h1.pow 2).const_mul (-2 : ℝ))
    have hne : 1 - Real.exp (qOfV V) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (qOfV_lt_zero hV))).ne'
    refine hmul.congr_deriv ?_
    field_simp [hne]
    ring
  exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hV) fun x hx ↦
    monopoleRHS_of_lt hx)

lemma hasDerivAt_monopoleRHS (V : ℝ) :
    HasDerivAt monopoleRHS (if V < -1 then 4 * Real.exp (qOfV V) else 4) V := by
  rcases lt_trichotomy V (-1) with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact hasDerivAt_monopoleRHS_of_lt hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont : Continuous fun t : ℝ ↦ 4 - 4 * Real.exp (qOfV (-1 + t)) :=
      continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_qOfV.comp (continuous_const.add continuous_id))))
    have h0 : (4 : ℝ) - 4 * Real.exp (qOfV (-1 + 0)) = 0 := by simp [qOfV_neg_one]
    have htend : Tendsto (fun t : ℝ ↦ 4 - 4 * Real.exp (qOfV (-1 + t))) (𝓝 0) (𝓝 0) := by
      have h := (hcont.continuousAt (x := 0)).tendsto
      rwa [h0] at h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend ε hε)
    refine ⟨δ, hδ, fun {t} ht0 htdist ↦ ?_⟩
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hmvt := exists_hasDerivAt_eq_slope monopoleRHS (fun x ↦ 4 * Real.exp (qOfV x))
        (show (-1 : ℝ) + t < -1 by linarith) continuous_monopoleRHS.continuousOn
        fun x hx ↦ hasDerivAt_monopoleRHS_of_lt hx.2
      obtain ⟨ξ, hξmem, hξeq⟩ := hmvt
      have hq_le : qOfV (-1 + t) ≤ qOfV ξ :=
        strictMonoOn_qOfV.monotoneOn (mem_Iio.mpr (by linarith)) hξmem.2 hξmem.1.le
      have hexp_le : Real.exp (qOfV (-1 + t)) ≤ Real.exp (qOfV ξ) := Real.exp_le_exp.mpr hq_le
      have hexp_lt : Real.exp (qOfV ξ) < 1 := Real.exp_lt_one_iff.mpr (qOfV_lt_zero hξmem.2)
      have hslope : slope monopoleRHS (-1) (-1 + t) = 4 * Real.exp (qOfV ξ) := by
        rw [slope_comm, slope_def_field]
        exact hξeq.symm
      have hdiff : dist (t⁻¹ • (monopoleRHS (-1 + t) - monopoleRHS (-1))) 4 =
          4 - 4 * Real.exp (qOfV ξ) := by
        have hsl : t⁻¹ • (monopoleRHS (-1 + t) - monopoleRHS (-1)) =
            slope monopoleRHS (-1) (-1 + t) := by
          simp [slope, smul_eq_mul]
        rw [hsl, hslope, Real.dist_eq, abs_of_neg (by linarith)]
        ring
      have hsmall : |4 - 4 * Real.exp (qOfV (-1 + t))| < ε := by
        simpa [Real.dist_eq] using hball htdist
      have hpos_val : 0 ≤ 4 - 4 * Real.exp (qOfV (-1 + t)) := by
        have := Real.exp_lt_one_iff.mpr (qOfV_lt_zero (show -1 + t < -1 by linarith))
        linarith
      rw [hdiff]
      rw [abs_of_nonneg hpos_val] at hsmall
      linarith
    · exact absurd rfl ht0
    · have hval : t⁻¹ • (monopoleRHS (-1 + t) - monopoleRHS (-1)) = 4 := by
        rw [monopoleRHS_of_ge (by linarith), monopoleRHS_neg_one, smul_eq_mul]
        field_simp [ht0]
        ring
      rw [hval, dist_self]
      exact hε
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    have hlin : HasDerivAt (fun x : ℝ ↦ 4 * (x + 1)) 4 V := by
      have hadd : HasDerivAt (fun x : ℝ ↦ x + 1) (1 + 0) V :=
        (hasDerivAt_id V).fun_add (hasDerivAt_const V 1)
      simpa using hadd.const_mul 4
    exact hlin.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦
      monopoleRHS_of_ge hx.le)

lemma monopoleRHS_deriv_bounds (V : ℝ) :
    0 < (if V < -1 then 4 * Real.exp (qOfV V) else 4) ∧
      (if V < -1 then 4 * Real.exp (qOfV V) else 4) ≤ 4 := by
  split_ifs with hV
  · constructor
    · positivity
    · have hexp : Real.exp (qOfV V) < 1 := Real.exp_lt_one_iff.mpr (qOfV_lt_zero hV)
      linarith
  · norm_num

lemma strictMono_monopoleRHS : StrictMono monopoleRHS := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_monopoleRHS x).deriv]
  exact (monopoleRHS_deriv_bounds x).1

lemma lipschitzWith_monopoleRHS : LipschitzWith 4 monopoleRHS := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_monopoleRHS x).differentiableAt)
    fun x ↦ ?_
  rw [(hasDerivAt_monopoleRHS x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have hb := monopoleRHS_deriv_bounds x
  rw [abs_of_pos hb.1]
  simpa using hb.2

private lemma hasDerivAt_psi (g : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -2 * (1 - Real.exp x) ^ 2 - 4 * (x - Real.exp x + 1))
      (-4 * (1 - Real.exp g) ^ 2) g := by
  have he1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp x) (0 - Real.exp g) g :=
    (hasDerivAt_const g 1).fun_sub (Real.hasDerivAt_exp g)
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 * (1 - Real.exp x) ^ 2)
      (4 * (1 - Real.exp g) * Real.exp g) g :=
    ((he1.pow 2).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have he2 : HasDerivAt (fun x : ℝ ↦ x - Real.exp x + 1) (1 - Real.exp g + 0) g :=
    ((hasDerivAt_id g).fun_sub (Real.hasDerivAt_exp g)).fun_add (hasDerivAt_const g 1)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * (x - Real.exp x + 1)) (4 * (1 - Real.exp g)) g :=
    (he2.const_mul 4).congr_deriv (by ring)
  exact (h1.fun_sub h2).congr_deriv (by ring)

lemma four_mul_add_one_lt_monopoleRHS {V : ℝ} (hV : V < -1) :
    4 * (V + 1) < monopoleRHS V := by
  rw [monopoleRHS_of_lt hV]
  let G : ℝ := qOfV V
  have hG : G < 0 := qOfV_lt_zero hV
  have hGq : qOfV V = G := rfl
  have hVeq : V = G - Real.exp G := (qOfV_sub_exp hV).symm
  rw [hGq, hVeq]
  let ψ : ℝ → ℝ := fun g ↦ -2 * (1 - Real.exp g) ^ 2 - 4 * (g - Real.exp g + 1)
  have hanti : StrictAntiOn ψ (Iic 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic 0) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [(hasDerivAt_psi x).deriv]
    have hexp : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    nlinarith [sq_pos_of_pos (sub_pos.mpr hexp)]
  have hpos : 0 < ψ G := by
    have h0 : ψ 0 = 0 := by simp [ψ]
    linarith [hanti hG.le le_rfl hG]
  dsimp only [ψ] at hpos
  linarith [hpos]

lemma monopoleRHS_sub_four_mul_le {V : ℝ} (hV : V < -1) :
    0 < monopoleRHS V - 4 * (V + 1) ∧
      monopoleRHS V - 4 * (V + 1) ≤ 4 * (-qOfV V) ^ 3 := by
  refine ⟨sub_pos.mpr (four_mul_add_one_lt_monopoleRHS hV), ?_⟩
  rw [monopoleRHS_of_lt hV]
  set G : ℝ := qOfV V
  have hG0 : G < 0 := qOfV_lt_zero hV
  have hVeq : V = G - Real.exp G := (qOfV_sub_exp hV).symm
  rw [hVeq]
  let ψ : ℝ → ℝ := fun g ↦ -2 * (1 - Real.exp g) ^ 2 - 4 * (g - Real.exp g + 1)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hbound : ∀ g ∈ Icc G 0, ‖-4 * (1 - Real.exp g) ^ 2‖ ≤ 4 * (-G) ^ 2 := by
    intro g hg
    have hg0 : g ≤ 0 := hg.2
    have h01 : 0 ≤ 1 - Real.exp g := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hg0)
    have hle1 : 1 - Real.exp g ≤ -g := by linarith [Real.add_one_le_exp g]
    have hleG : -g ≤ -G := by linarith [hg.1]
    rw [Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg (1 - Real.exp g)])]
    nlinarith [sq_nonneg (1 - Real.exp g), sq_nonneg (-G)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun g _ ↦ (hasDerivAt_psi g).hasDerivWithinAt) hbound (convex_Icc G 0)
    ⟨hG0.le, le_rfl⟩ ⟨le_rfl, hG0.le⟩
  change ‖ψ G - ψ 0‖ ≤ 4 * (-G) ^ 2 * ‖G - 0‖ at hmvt
  rw [hψ0, sub_zero, Real.norm_eq_abs, show ‖G - 0‖ = -G by
    rw [sub_zero, Real.norm_eq_abs, abs_of_neg hG0]] at hmvt
  calc
    -2 * (1 - Real.exp G) ^ 2 - 4 * (G - Real.exp G + 1) = ψ G := rfl
    _ ≤ |ψ G| := le_abs_self _
    _ ≤ 4 * (-G) ^ 2 * (-G) := hmvt
    _ = 4 * (-G) ^ 3 := by ring

/-! ### 3. Reversed-Time ODE Flow and Integral Equations `(4.3)`–`(4.5)` -/

/-- Autonomous vector field `(v, p) ↦ (p, -3 p + R(v))` for the reversed-time ODE
`V'' + 3 V' = R(V)` `(4.3)`. -/
@[expose] noncomputable def reversedField (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -3 * z.2 + monopoleRHS z.1)

lemma reversedField_def :
    reversedField = fun z ↦ (z.2, -3 * z.2 + monopoleRHS z.1) := rfl

@[simp, grind =]
lemma reversedField_apply (z : ℝ × ℝ) :
    reversedField z = (z.2, -3 * z.2 + monopoleRHS z.1) := rfl

lemma lipschitzWith_reversedField : LipschitzWith 7 reversedField := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |a.2 - b.2| ≤ 7 * max |a.1 - b.1| |a.2 - b.2| := by
    have := le_max_right |a.1 - b.1| |a.2 - b.2|
    linarith [abs_nonneg (a.2 - b.2)]
  have hlip : |monopoleRHS a.1 - monopoleRHS b.1| ≤ 4 * |a.1 - b.1| := by
    simpa [Real.dist_eq] using lipschitzWith_monopoleRHS.dist_le_mul a.1 b.1
  have h2 : |(-3 * a.2 + monopoleRHS a.1) - (-3 * b.2 + monopoleRHS b.1)| ≤
      7 * max |a.1 - b.1| |a.2 - b.2| := by
    calc
      |(-3 * a.2 + monopoleRHS a.1) - (-3 * b.2 + monopoleRHS b.1)|
          = |(monopoleRHS a.1 - monopoleRHS b.1) - 3 * (a.2 - b.2)| := by ring_nf
      _ ≤ |monopoleRHS a.1 - monopoleRHS b.1| + 3 * |a.2 - b.2| := by
        simpa [abs_mul] using abs_sub (monopoleRHS a.1 - monopoleRHS b.1) (3 * (a.2 - b.2))
      _ ≤ 4 * |a.1 - b.1| + 3 * |a.2 - b.2| := by linarith
      _ ≤ 4 * max |a.1 - b.1| |a.2 - b.2| + 3 * max |a.1 - b.1| |a.2 - b.2| := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = 7 * max |a.1 - b.1| |a.2 - b.2| := by ring
  simpa using max_le h1 h2

/-- Phase-space trajectory `(V(t; m, n), V_t(t; m, n))` of `(4.3)`. -/
@[expose] noncomputable def shootState (m n t : ℝ) : ℝ × ℝ :=
  ODE.globalSolution reversedField lipschitzWith_reversedField (m, n) t

/-- Position component $V(t; m, n)$ of the shooting IVP `(4.3)`. -/
@[expose] noncomputable def shootSol (m n t : ℝ) : ℝ :=
  (shootState m n t).1

/-- Velocity component $V_t(t; m, n)$ of the shooting IVP `(4.3)`. -/
@[expose] noncomputable def shootVel (m n t : ℝ) : ℝ :=
  (shootState m n t).2

lemma shootState_def (m n t : ℝ) :
    shootState m n t = ODE.globalSolution reversedField lipschitzWith_reversedField (m, n) t :=
  rfl

lemma shootSol_def (m n t : ℝ) : shootSol m n t = (shootState m n t).1 := rfl
lemma shootVel_def (m n t : ℝ) : shootVel m n t = (shootState m n t).2 := rfl

@[simp]
lemma shootState_zero (m n : ℝ) : shootState m n 0 = (m, n) :=
  ODE.globalSolution_zero reversedField lipschitzWith_reversedField (m, n)

@[simp]
lemma shootSol_zero (m n : ℝ) : shootSol m n 0 = m := by
  simp [shootSol_def]

@[simp]
lemma shootVel_zero (m n : ℝ) : shootVel m n 0 = n := by
  simp [shootVel_def]

lemma hasDerivAt_shootState (m n t : ℝ) :
    HasDerivAt (shootState m n) (reversedField (shootState m n t)) t :=
  ODE.hasDerivAt_globalSolution reversedField lipschitzWith_reversedField (m, n) t

lemma hasDerivAt_shootSol (m n t : ℝ) :
    HasDerivAt (shootSol m n) (shootVel m n t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h := (Asymptotics.isLittleO_iff.mp (hasDerivAt_shootState m n t).isLittleO) hc
  filter_upwards [h] with x hx
  have hfst : ‖shootSol m n x - shootSol m n t - (x - t) * shootVel m n t‖ ≤
      ‖shootState m n x - shootState m n t - (x - t) • reversedField (shootState m n t)‖ := by
    simpa [shootSol_def, shootVel_def, smul_eq_mul] using
      norm_fst_le (shootState m n x - shootState m n t - (x - t) • reversedField (shootState m n t))
  exact hfst.trans hx

lemma hasDerivAt_shootVel (m n t : ℝ) :
    HasDerivAt (shootVel m n) (-3 * shootVel m n t + monopoleRHS (shootSol m n t)) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h := (Asymptotics.isLittleO_iff.mp (hasDerivAt_shootState m n t).isLittleO) hc
  filter_upwards [h] with x hx
  have hsnd : ‖shootVel m n x - shootVel m n t -
        (x - t) * (-3 * shootVel m n t + monopoleRHS (shootSol m n t))‖ ≤
      ‖shootState m n x - shootState m n t - (x - t) • reversedField (shootState m n t)‖ := by
    simpa [shootSol_def, shootVel_def, smul_eq_mul] using
      norm_snd_le (shootState m n x - shootState m n t - (x - t) • reversedField (shootState m n t))
  exact hsnd.trans hx

lemma continuous_shootSol_apply (m n : ℝ) : Continuous (shootSol m n) :=
  continuous_fst.comp (ODE.continuous_globalSolution_apply _ _ _)

lemma continuous_shootVel_apply (m n : ℝ) : Continuous (shootVel m n) :=
  continuous_snd.comp (ODE.continuous_globalSolution_apply _ _ _)

lemma continuous_shootState :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ shootState p.2.1 p.2.2 p.1) :=
  (ODE.continuous_globalSolution reversedField lipschitzWith_reversedField)

lemma continuous_shootSol :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ shootSol p.2.1 p.2.2 p.1) :=
  continuous_fst.comp continuous_shootState

lemma continuous_shootVel :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ shootVel p.2.1 p.2.2 p.1) :=
  continuous_snd.comp continuous_shootState

lemma shootState_add (m n t s : ℝ) :
    shootState m n (t + s) = shootState (shootSol m n t) (shootVel m n t) s := by
  simpa [shootState_def, shootSol_def, shootVel_def] using
    ODE.globalSolution_add reversedField lipschitzWith_reversedField (m, n) t s

lemma shootSol_add (m n t s : ℝ) :
    shootSol m n (t + s) = shootSol (shootSol m n t) (shootVel m n t) s :=
  congrArg Prod.fst (shootState_add m n t s)

lemma shootVel_add (m n t s : ℝ) :
    shootVel m n (t + s) = shootVel (shootSol m n t) (shootVel m n t) s :=
  congrArg Prod.snd (shootState_add m n t s)

lemma eq_shootSol_of_ode {V V' : ℝ → ℝ}
    (hV : ∀ t : ℝ, HasDerivAt V (V' t) t)
    (hV' : ∀ t : ℝ, HasDerivAt V' (-3 * V' t + monopoleRHS (V t)) t) :
    ∀ t : ℝ, V t = shootSol (V 0) (V' 0) t ∧ V' t = shootVel (V 0) (V' 0) t := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s ↦ (V s, V' s)) (reversedField (V t, V' t)) t :=
    fun t ↦ (hV t).prodMk (hV' t)
  have heq := ODE.eq_globalSolution reversedField lipschitzWith_reversedField hγ
  intro t
  have ht := congrFun heq t
  exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩

lemma eq_shootSol_neg_of_forward {V V' : ℝ → ℝ}
    (hV : ∀ s : ℝ, HasDerivAt V (V' s) s)
    (hV' : ∀ s : ℝ, HasDerivAt V' (3 * V' s + monopoleRHS (V s)) s) :
    ∀ t : ℝ, V (-t) = shootSol (V 0) (-V' 0) t ∧ -V' (-t) = shootVel (V 0) (-V' 0) t := by
  have hW : ∀ t : ℝ, HasDerivAt (fun u ↦ V (-u)) (-V' (-t)) t := fun t ↦ by
    simpa only [Function.comp_def, smul_neg, mul_neg, mul_one] using
      (hV (-t)).comp t (hasDerivAt_neg t)
  have hW' : ∀ t : ℝ, HasDerivAt (fun u ↦ -V' (-u))
      (-3 * (-V' (-t)) + monopoleRHS (V (-t))) t := fun t ↦ by
    have hcomp : HasDerivAt (fun u ↦ V' (-u)) (-(3 * V' (-t) + monopoleRHS (V (-t)))) t := by
      simpa only [Function.comp_def, smul_neg, mul_neg, mul_one] using
        (hV' (-t)).comp t (hasDerivAt_neg t)
    refine hcomp.neg.congr_deriv ?_
    ring
  simpa using eq_shootSol_of_ode hW hW'

lemma shootSol_eq_neg_one_const (t : ℝ) :
    shootSol (-1) 0 t = -1 ∧ shootVel (-1) 0 t = 0 := by
  have h := eq_shootSol_of_ode (V := fun _ : ℝ ↦ (-1 : ℝ)) (V' := fun _ : ℝ ↦ (0 : ℝ))
    (fun t ↦ hasDerivAt_const t (-1))
    (fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)) t
  exact ⟨h.1.symm, h.2.symm⟩

lemma exp_three_mul_shootVel_eq (m n t : ℝ) :
    Real.exp (3 * t) * shootVel m n t =
      n + ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (3 * s) * shootVel m n s
  have hf : ∀ s : ℝ,
      HasDerivAt f (monopoleRHS (shootSol m n s) * Real.exp (3 * s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (3 * u)) (Real.exp (3 * s) * 3) s :=
      ((hasDerivAt_id s).const_mul 3).exp.congr_deriv (by simp only [id_eq]; ring)
    refine (hexp.mul (hasDerivAt_shootVel m n s)).congr_deriv ?_
    ring
  have hcont : Continuous fun s ↦ monopoleRHS (shootSol m n s) * Real.exp (3 * s) :=
    (continuous_monopoleRHS.comp (continuous_shootSol_apply m n)).mul (by fun_prop)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf s)
    (hcont.intervalIntegrable 0 t)
  simpa [f] using eq_add_of_sub_eq' hint.symm

/-- Integral identity `(4.4)` for $V_t(t; m, n)$. -/
theorem shootVel_eq_integral (m n t : ℝ) :
    shootVel m n t =
      (n + ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s)) *
        Real.exp (-3 * t) := by
  have h := exp_three_mul_shootVel_eq m n t
  calc
    shootVel m n t = (Real.exp (3 * t) * shootVel m n t) * Real.exp (-3 * t) := by
      rw [mul_comm (Real.exp (3 * t)), mul_assoc, ← Real.exp_add]
      simp
    _ = (n + ∫ s in (0 : ℝ)..t, monopoleRHS (shootSol m n s) * Real.exp (3 * s)) *
        Real.exp (-3 * t) := by rw [h]

/-- Corrected integral identity `(4.5)` for $V(t; m, n)$ (supplying the factor $1/3$ omitted
from the linear-in-$n$ term). -/
theorem shootSol_eq_integral (m n t : ℝ) :
    shootSol m n t =
      m + (n / 3) * (1 - Real.exp (-3 * t)) +
        ∫ s₁ in (0 : ℝ)..t, Real.exp (-3 * s₁) *
          ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) := by
  have h1 : IntervalIntegrable (fun s₁ ↦ n * Real.exp (-3 * s₁)) volume 0 t := by
    have hc : Continuous fun s₁ : ℝ ↦ n * Real.exp (-3 * s₁) := by fun_prop
    exact hc.intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s₁ ↦
      Real.exp (-3 * s₁) *
        ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂))
      volume 0 t := by
    have hc_inner : Continuous fun s₂ : ℝ ↦
        monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) :=
      (continuous_monopoleRHS.comp (continuous_shootSol_apply m n)).mul (by fun_prop)
    have hc_int : Continuous fun s₁ : ℝ ↦
        ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hc_inner.intervalIntegrable a b) 0
    exact ((by fun_prop : Continuous fun s₁ : ℝ ↦ Real.exp (-3 * s₁)).mul hc_int).intervalIntegrable
      0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_shootSol m n s)
    ((continuous_shootVel_apply m n).intervalIntegrable 0 t)
  have hvel : ∫ s in (0 : ℝ)..t, shootVel m n s =
      (∫ s₁ in (0 : ℝ)..t, n * Real.exp (-3 * s₁)) +
        ∫ s₁ in (0 : ℝ)..t, Real.exp (-3 * s₁) *
          ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) := by
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [shootVel_eq_integral m n s]
    ring
  have hlin : ∫ s₁ in (0 : ℝ)..t, n * Real.exp (-3 * s₁) = (n / 3) * (1 - Real.exp (-3 * t)) := by
    have hprim : ∀ s : ℝ,
        HasDerivAt (fun u ↦ (n / 3) * (1 - Real.exp (-3 * u))) (n * Real.exp (-3 * s)) s := by
      intro s
      have hexp : HasDerivAt (fun u ↦ Real.exp (-3 * u)) (Real.exp (-3 * s) * (-3)) s :=
        ((hasDerivAt_id s).const_mul (-3)).exp.congr_deriv (by simp only [id_eq]; ring)
      have hsub :
          HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-3 * u)) (-(Real.exp (-3 * s) * (-3))) s :=
        ((hasDerivAt_const s 1).fun_sub hexp).congr_deriv (by ring)
      refine (hsub.const_mul (n / 3)).congr_deriv ?_
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s) h1
  rw [shootSol_zero] at hftc
  linarith [hftc, hvel, hlin]

/-! ### 4. Canonical BVP Predicates `(2.12)` and `(3.12)` -/

/-- Rescaling factor $a = \left(\frac{2 g^2}{3} H_0\right)^{1/3}$ relating $\tau = a r$ and $r$
in `(2.12)`. -/
@[expose] noncomputable def monopoleScale (g H₀ : ℝ) : ℝ :=
  ((2 * g ^ 2 / 3) * H₀) ^ ((1 : ℝ) / 3)

lemma monopoleScale_def (g H₀ : ℝ) :
    monopoleScale g H₀ = ((2 * g ^ 2 / 3) * H₀) ^ ((1 : ℝ) / 3) := rfl

lemma monopoleScale_pos {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    0 < monopoleScale g H₀ := by
  rw [monopoleScale_def]
  exact Real.rpow_pos_of_pos (by positivity) _

lemma monopoleScale_pow_three {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    monopoleScale g H₀ ^ 3 = (2 * g ^ 2 / 3) * H₀ := by
  rw [monopoleScale_def]
  have hnn : 0 ≤ (2 * g ^ 2 / 3) * H₀ := by positivity
  calc
    (((2 * g ^ 2 / 3) * H₀) ^ ((1 : ℝ) / 3)) ^ 3
        = ((2 * g ^ 2 / 3) * H₀) ^ ((1 : ℝ) / 3 * (3 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    _ = (2 * g ^ 2 / 3) * H₀ := by norm_num

/-- Predicate stating that $(K, U)$ solves the two-point boundary value problem `(2.12)` on
$r \in (0, \infty)$ for coupling $g > 0$ and Higgs scale $H_0 > 0$ (with $\tau = a r$ and
$a = \mathrm{monopoleScale}\ g\ H_0$). -/
@[expose] def IsMonopoleBVP (g H₀ : ℝ) (K U : ℝ → ℝ) : Prop :=
  ∃ K' U' : ℝ → ℝ,
    (∀ r > (0 : ℝ), HasDerivAt K (K' r) r ∧ HasDerivAt U (U' r) r) ∧
    (∀ r > (0 : ℝ),
      K r * U r = -((1 - K r ^ 2) / (monopoleScale g H₀ ^ 3 * r ^ 2)) * K' r ∧
      U' r = (1 - K r ^ 2) ^ 2 / (monopoleScale g H₀ ^ 3 * r ^ 4)) ∧
    Tendsto K (𝓝[>] 0) (𝓝 1) ∧
    Tendsto K atTop (𝓝 0) ∧
    Tendsto U (𝓝[>] 0) (𝓝 0) ∧
    Tendsto U atTop (𝓝 1)

lemma isMonopoleBVP_iff {g H₀ : ℝ} {K U : ℝ → ℝ} :
    IsMonopoleBVP g H₀ K U ↔
      ∃ K' U' : ℝ → ℝ,
        (∀ r > (0 : ℝ), HasDerivAt K (K' r) r ∧ HasDerivAt U (U' r) r) ∧
        (∀ r > (0 : ℝ),
          K r * U r = -((1 - K r ^ 2) / (monopoleScale g H₀ ^ 3 * r ^ 2)) * K' r ∧
          U' r = (1 - K r ^ 2) ^ 2 / (monopoleScale g H₀ ^ 3 * r ^ 4)) ∧
        Tendsto K (𝓝[>] 0) (𝓝 1) ∧
        Tendsto K atTop (𝓝 0) ∧
        Tendsto U (𝓝[>] 0) (𝓝 0) ∧
        Tendsto U atTop (𝓝 1) :=
  Iff.rfl

/-- Predicate stating that $V : \mathbb{R} \to \mathbb{R}$ solves the modified two-point boundary
value problem `(3.12)`: $V'' - 3 V' = R(V)$ on $\mathbb{R}$ with $V(-\infty) = -1$ and
$V(+\infty) = -\infty$. -/
@[expose] def IsModifiedBVP (V : ℝ → ℝ) : Prop :=
  ∃ V' : ℝ → ℝ,
    (∀ s : ℝ, HasDerivAt V (V' s) s) ∧
    (∀ s : ℝ, HasDerivAt V' (3 * V' s + monopoleRHS (V s)) s) ∧
    Tendsto V atBot (𝓝 (-1)) ∧
    Tendsto V atTop atBot

lemma isModifiedBVP_iff {V : ℝ → ℝ} :
    IsModifiedBVP V ↔
      ∃ V' : ℝ → ℝ,
        (∀ s : ℝ, HasDerivAt V (V' s) s) ∧
        (∀ s : ℝ, HasDerivAt V' (3 * V' s + monopoleRHS (V s)) s) ∧
        Tendsto V atBot (𝓝 (-1)) ∧
        Tendsto V atTop atBot :=
  Iff.rfl

/-- Predicate stating that $f : \mathbb{R} \to (0, 1)$ solves the squared-profile equation `(3.2)`
with boundary conditions `(3.3)`: $f(-\infty) = 1$ and $f(\infty) = 0$. -/
@[expose] def IsSqEq (f : ℝ → ℝ) : Prop :=
  ∃ f' : ℝ → ℝ,
    (∀ s : ℝ, 0 < f s ∧ f s < 1) ∧
    (∀ s : ℝ, HasDerivAt f (f' s) s) ∧
    (∀ s : ℝ, HasDerivAt f' ((3 + f' s / (f s * (1 - f s))) * f' s - 2 * f s * (1 - f s)) s) ∧
    Tendsto f atBot (𝓝 1) ∧
    Tendsto f atTop (𝓝 0)

lemma isSqEq_iff {f : ℝ → ℝ} :
    IsSqEq f ↔
      ∃ f' : ℝ → ℝ,
        (∀ s : ℝ, 0 < f s ∧ f s < 1) ∧
        (∀ s : ℝ, HasDerivAt f (f' s) s) ∧
        (∀ s : ℝ,
          HasDerivAt f' ((3 + f' s / (f s * (1 - f s))) * f' s - 2 * f s * (1 - f s)) s) ∧
        Tendsto f atBot (𝓝 1) ∧
        Tendsto f atTop (𝓝 0) :=
  Iff.rfl

/-- Predicate stating that $G : \mathbb{R} \to (-\infty, 0)$ solves the log-profile equation `(3.5)`
with boundary conditions `(3.6)`: $G(-\infty) = 0$ and $G(\infty) = -\infty$. -/
@[expose] def IsLogEq (G : ℝ → ℝ) : Prop :=
  ∃ G' : ℝ → ℝ,
    (∀ s : ℝ, G s < 0) ∧
    (∀ s : ℝ, HasDerivAt G (G' s) s) ∧
    (∀ s : ℝ, HasDerivAt G'
      ((3 + G' s / (1 - Real.exp (G s))) * G' s - G' s ^ 2 - 2 * (1 - Real.exp (G s))) s) ∧
    Tendsto G atBot (𝓝 0) ∧
    Tendsto G atTop atBot

lemma isLogEq_iff {G : ℝ → ℝ} :
    IsLogEq G ↔
      ∃ G' : ℝ → ℝ,
        (∀ s : ℝ, G s < 0) ∧
        (∀ s : ℝ, HasDerivAt G (G' s) s) ∧
        (∀ s : ℝ, HasDerivAt G'
          ((3 + G' s / (1 - Real.exp (G s))) * G' s - G' s ^ 2 - 2 * (1 - Real.exp (G s))) s) ∧
        Tendsto G atBot (𝓝 0) ∧
        Tendsto G atTop atBot :=
  Iff.rfl

end Papers.arxiv_1003_1441
