module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Yves Le Boudec, "The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points",
arXiv:1009.5021v4 (updated 2022-06-27; post-publication version of Networks and
Heterogeneous Media 8(2), 2014, pp. 529-540, http://dx.doi.org/10.3934/nhm.2013.8.529),
https://arxiv.org/abs/1009.5021. Original paper copyright (c) 2010 Jean-Yves Le Boudec,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1009_5021.CrowdODE

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Regular-Graph Stationary Points and Critical Threshold of the Crowd Dynamics ODE

Characterizes the stationary points of `crowdFlow` via the drift equation `crowdDrift G s y = 0`
and carries out the explicit regular-graph stationary point and critical threshold analysis
(Eq. (26)) for Section 5 of Jean-Yves Le Boudec's paper *The Stationary Behaviour of Fluid Limits
of Reversible Processes is Concentrated on Stationary Points* (`arXiv:1009.5021v4`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-1009.5021».isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero`,
  `Papers.«arxiv-1009.5021».mem_stationarySet_crowdFlow_iff`: stationary points of `crowdFlow`
  coincide with zeros of `crowdDrift`.
- `Papers.«arxiv-1009.5021».uniformSimplex`,
  `Papers.«arxiv-1009.5021».isStationaryPoint_crowdFlow_uniformSimplex`,
  `Papers.«arxiv-1009.5021».eq_of_forall_eq_sum_mul_routingMatrix`,
  `Papers.«arxiv-1009.5021».exists_const_mul_exp_of_isStationaryPoint_regular`: uniform
  distribution on `Simplex V`, discrete harmonic principle on connected `d`-regular graphs, and
  constancy of `y_i exp(-s y_i)` at stationary points.
- `Papers.«arxiv-1009.5021».crowdPhi`, `Papers.«arxiv-1009.5021».crowdCriticalS`,
  `Papers.«arxiv-1009.5021».mul_exp_neg_eq_iff_of_one_lt`,
  `Papers.«arxiv-1009.5021».eq_uniformSimplex_of_isStationaryPoint_lt_crowdCriticalS`,
  `Papers.«arxiv-1009.5021».stationarySet_crowdFlow_eq_singleton_of_lt_crowdCriticalS`,
  `Papers.«arxiv-1009.5021».exists_ne_uniformSimplex_isStationaryPoint_of_gt_crowdCriticalS`,
  `Papers.«arxiv-1009.5021».crowdCriticalS_three_bounds`: Lambert-`W` conjugate root `φ`,
  critical threshold `s^*` (Eq. (26)), uniqueness below `s^*`, non-uniform equilibria above `s^*`,
  and `2.74 < crowdCriticalS 3 < 2.75`.

## Source correspondence

Corresponds to `ex.tex` (Section 5, lines 67--73 and 125--131,
Eq. (26)): `isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero`, `uniformSimplex`, `crowdPhi`,
`crowdCriticalS`, `eq_uniformSimplex_of_isStationaryPoint_lt_crowdCriticalS`,
`exists_ne_uniformSimplex_isStationaryPoint_of_gt_crowdCriticalS`, `crowdCriticalS_three_bounds`.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter Set TopologicalSpace
open scoped Topology

/-! ### 1. Stationary point characterization of `crowdFlow` -/

section StationaryCharacterization

variable {V : Type*} [Fintype V]

/-- Stationary points of the crowd dynamics semi-flow `crowdFlow hG hs` are precisely the zeros of
the limiting drift vector field `crowdDrift G s`. -/
theorem isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {s : ℝ} (hs : 0 ≤ s) (y : Simplex V) :
    Dynamics.Semigroup.IsStationaryPoint (crowdFlow hG hs) y ↔ crowdDrift G s y.1 = 0 := by
  constructor
  · intro hy
    have h1 := hasDerivWithinAt_crowdFlow_val hG hs y le_rfl
    rw [crowdFlow_zero] at h1
    have h2 : HasDerivWithinAt (fun r ↦ (crowdFlow hG hs r y).1) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) y.1).congr
        (fun r hr ↦ congrArg Subtype.val (Dynamics.Semigroup.isStationaryPoint_iff.mp hy hr))
        (congrArg Subtype.val (crowdFlow_zero hG hs y))
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
    rw [← h1.derivWithin hu, h2.derivWithin hu]
  · intro hdrift
    rw [Dynamics.Semigroup.isStationaryPoint_iff]
    intro t ht
    exact (eq_crowdFlow_of_hasDerivWithinAt hG hs (y := fun _ ↦ y) continuousOn_const
      (fun r _ ↦ by rw [hdrift]; exact hasDerivWithinAt_const r (Ici r) y.1)
      ⟨ht, le_rfl⟩).symm

/-- Membership in `stationarySet (crowdFlow hG hs)` is equivalent to `crowdDrift G s y.1 = 0`. -/
theorem mem_stationarySet_crowdFlow_iff [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (y : Simplex V) :
    y ∈ Dynamics.Semigroup.stationarySet (crowdFlow hG hs) ↔ crowdDrift G s y.1 = 0 := by
  rw [Dynamics.Semigroup.mem_stationarySet_iff,
    isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero]

end StationaryCharacterization

/-! ### 2. Uniform distribution on `Simplex V` and regular-graph harmonic principle -/

section RegularGraphHarmonic

/-- The uniform probability distribution `(1 / |V|, ..., 1 / |V|)` on a nonempty finite vertex
set `V`. -/
noncomputable def uniformSimplex (V : Type*) [Fintype V] [Nonempty V] : Simplex V :=
  ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩

/-- Ambient coordinate vector of `uniformSimplex V`. -/
theorem uniformSimplex_val (V : Type*) [Fintype V] [Nonempty V] :
    (uniformSimplex V).1 = fun _ ↦ (Fintype.card V : ℝ)⁻¹ := by rfl

@[simp]
theorem uniformSimplex_apply (V : Type*) [Fintype V] [Nonempty V] (i : V) :
    (uniformSimplex V).1 i = (Fintype.card V : ℝ)⁻¹ := by rfl

/-- A connected `d`-regular graph on at least two vertices has positive degree `0 < d`. -/
theorem degree_pos_of_connected_regular {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) : 0 < d := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG.preconnected i j
  cases w with
  | nil => exact (hij rfl).elim
  | cons hadj _ => rw [← hreg i]; exact hadj.degree_pos_left

variable {V : Type*} [Fintype V]

/-- Any point of `Simplex V` with constant coordinates equals `uniformSimplex V`. -/
theorem eq_uniformSimplex_of_const [Nonempty V] {y : Simplex V}
    (hconst : ∀ i j : V, y.1 i = y.1 j) : y = uniformSimplex V := by
  ext i
  rw [uniformSimplex_apply]
  have hsum : ∑ j : V, y.1 j = (Fintype.card V : ℝ) * y.1 i := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ y.1 i) fun j _ ↦ hconst j i]; simp
  exact eq_inv_of_mul_eq_one_right (by linarith [y.2.2])

/-- On a `d`-regular graph, the random-walk routing matrix `routingMatrix G` is symmetric. -/
theorem routingMatrix_symm_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (i j : V) :
    routingMatrix G i j = routingMatrix G j i := by
  have hncard (v : V) : (G.neighborSet v).ncard = d := (G.ncard_neighborSet v).trans (hreg v)
  classical
  rw [routingMatrix_apply, routingMatrix_apply]
  simp_rw [← SimpleGraph.ncard_neighborSet, hncard]
  by_cases hadj : G.Adj i j
  · simp [hadj, hadj.symm]
  · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
    simp [hadj, hadj']

/-- Column sums of `routingMatrix G` equal `1` on any connected `d`-regular graph on at least two
vertices. -/
theorem sum_routingMatrix_col_of_isRegularOfDegree [Nontrivial V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (i : V) :
    ∑ j : V, routingMatrix G j i = 1 := by
  simp_rw [routingMatrix_symm_of_isRegularOfDegree hreg]; exact sum_routingMatrix_row hG i

/-- The drift vector field vanishes at `uniformSimplex V` on any connected `d`-regular graph. -/
theorem crowdDrift_uniformSimplex_eq_zero [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (s : ℝ) :
    crowdDrift G s (uniformSimplex V).1 = 0 := by
  ext i
  rw [Pi.zero_apply, crowdDrift_apply]
  have hcongr :
      ∑ j : V, (uniformSimplex V).1 j * Real.exp (-s * (uniformSimplex V).1 j) *
          routingMatrix G j i =
        ∑ j : V, (uniformSimplex V).1 i * Real.exp (-s * (uniformSimplex V).1 i) *
          routingMatrix G j i :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [uniformSimplex_apply]
  rw [hcongr, ← Finset.mul_sum, sum_routingMatrix_col_of_isRegularOfDegree hG hreg i, mul_one,
    neg_add_cancel]

/-- `uniformSimplex V` is a stationary point of `crowdFlow hG hs` on any connected `d`-regular
graph for every `s ≥ 0`. -/
theorem isStationaryPoint_crowdFlow_uniformSimplex [Nontrivial V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) {s : ℝ}
    (hs : 0 ≤ s) :
    Dynamics.Semigroup.IsStationaryPoint (crowdFlow hG hs) (uniformSimplex V) :=
  (isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero hG hs (uniformSimplex V)).mpr
    (crowdDrift_uniformSimplex_eq_zero hG hreg s)

/-- Discrete harmonic maximum principle on a connected `d`-regular graph: any `z : V → ℝ`
satisfying `z i = ∑ j, z j * routingMatrix G j i` for all `i : V` is constant across `V`. -/
theorem eq_of_forall_eq_sum_mul_routingMatrix [Nontrivial V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) {z : V → ℝ}
    (hz : ∀ i : V, z i = ∑ j : V, z j * routingMatrix G j i) (i j : V) :
    z i = z j := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have hstep : ∀ {u v : V}, z u = z i₀ → G.Adj u v → z v = z i₀ := by
    intro u v hu hadj
    have hdiff : ∑ k : V, (z u - z k) * routingMatrix G k u = 0 := by
      have h1 : ∑ k : V, z u * routingMatrix G k u = z u := by
        rw [← Finset.mul_sum, sum_routingMatrix_col_of_isRegularOfDegree hG hreg u, mul_one]
      have h2 : ∑ k : V, (z u - z k) * routingMatrix G k u =
          ∑ k : V, z u * routingMatrix G k u - ∑ k : V, z k * routingMatrix G k u := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h2, h1, ← hz u, sub_self]
    have hnn : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ (z u - z k) * routingMatrix G k u :=
      fun k _ ↦ mul_nonneg (by linarith [hi₀ k (Finset.mem_univ k)]) (routingMatrix_nonneg G k u)
    have hv_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff v (Finset.mem_univ v)
    have hpos : 0 < routingMatrix G v u := by
      classical
      rw [routingMatrix_apply, ite_eq_left_iff.mpr fun h ↦ (h hadj.symm).elim]
      exact inv_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG v))
    linarith [(mul_eq_zero.mp hv_zero).resolve_right hpos.ne']
  have hwalk : ∀ {u v : V} (_w : G.Walk u v), z u = z i₀ → z v = z i₀ := by
    intro u v w; induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hstep hu hadj)
  have hall (k : V) : z k = z i₀ := let ⟨w⟩ := hG.preconnected i₀ k; hwalk w rfl
  rw [hall i, hall j]

/-- At any stationary point `y` of `crowdFlow hG hs` on a connected `d`-regular graph, the
effective departure flux `y_i exp(-s y_i)` takes a common value across all vertices `i, j : V`. -/
theorem exists_const_mul_exp_of_isStationaryPoint_regular [Nontrivial V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) {s : ℝ}
    (hs : 0 ≤ s) {y : Simplex V}
    (hy : Dynamics.Semigroup.IsStationaryPoint (crowdFlow hG hs) y) (i j : V) :
    y.1 i * Real.exp (-s * y.1 i) = y.1 j * Real.exp (-s * y.1 j) := by
  have hdrift := (isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero hG hs y).mp hy
  refine eq_of_forall_eq_sum_mul_routingMatrix hG hreg
    (z := fun k ↦ y.1 k * Real.exp (-s * y.1 k)) (fun k ↦ ?_) i j
  have hk : crowdDrift G s y.1 k = 0 := congrFun hdrift k
  rw [crowdDrift_apply] at hk
  linarith

end RegularGraphHarmonic

/-! ### 3. Lambert-`W` conjugate root `crowdPhi` and critical threshold `crowdCriticalS` -/

section CrowdPhiAndCriticalS

private lemma hasDerivAt_mul_exp_neg (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - u) * Real.exp (-u)) u := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id' u).neg.exp
  exact ((hasDerivAt_id' u).fun_mul hexp).congr_deriv (by ring)

private lemma continuous_mul_exp_neg : Continuous fun u : ℝ ↦ u * Real.exp (-u) :=
  continuous_id'.mul (Real.continuous_exp.comp continuous_neg)

private lemma strictMonoOn_mul_exp_neg_Icc :
    StrictMonoOn (fun u : ℝ ↦ u * Real.exp (-u)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_mul_exp_neg.continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_mul_exp_neg u).deriv]
  exact mul_pos (by linarith [hu.2]) (Real.exp_pos _)

private lemma strictAntiOn_mul_exp_neg_Ici :
    StrictAntiOn (fun u : ℝ ↦ u * Real.exp (-u)) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) continuous_mul_exp_neg.continuousOn
    fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_mul_exp_neg u).deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Ioi.mp hu]) (Real.exp_pos _)

/-- Global upper bound `u exp(-u) ≤ exp(-1)` for all `u : ℝ`. -/
theorem mul_exp_neg_le_exp_neg_one (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, show u - 1 + -u = (-1 : ℝ) by ring] at h2

/-- Strict global maximum of `u ↦ u exp(-u)` away from `u = 1`. -/
theorem mul_exp_neg_lt_exp_neg_one_of_ne_one {u : ℝ} (hu : u ≠ 1) :
    u * Real.exp (-u) < Real.exp (-1) := by
  have h1 : u < Real.exp (u - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hu)]
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-u))
  rwa [← Real.exp_add, show u - 1 + -u = (-1 : ℝ) by ring] at h2

/-- Equality `u exp(-u) = exp(-1)` holds if and only if `u = 1`. -/
theorem mul_exp_neg_eq_exp_neg_one_iff {u : ℝ} : u * Real.exp (-u) = Real.exp (-1) ↔ u = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (mul_exp_neg_lt_exp_neg_one_of_ne_one hne).ne h,
    by rintro rfl; simp⟩

/-- Conjugate root function `φ(x) = -W_0(-x exp(-x))` via the principal Lambert `W` branch
`Real.lambertW`. -/
noncomputable def crowdPhi (x : ℝ) : ℝ := -Real.lambertW (-x * Real.exp (-x))

/-- Unapplied definitional unfolding of `crowdPhi`. -/
theorem crowdPhi_def : crowdPhi = fun x : ℝ ↦ -Real.lambertW (-x * Real.exp (-x)) := by rfl

/-- Pointwise formula for `crowdPhi`. -/
theorem crowdPhi_apply (x : ℝ) : crowdPhi x = -Real.lambertW (-x * Real.exp (-x)) := by rfl

@[simp] theorem crowdPhi_zero : crowdPhi 0 = 0 := by simp [crowdPhi]

@[simp] theorem crowdPhi_one : crowdPhi 1 = 1 := by simp [crowdPhi]

/-- `crowdPhi x ≤ 1` for every `x : ℝ`. -/
theorem crowdPhi_le_one (x : ℝ) : crowdPhi x ≤ 1 := by
  have hx : -Real.exp (-1) ≤ -x * Real.exp (-x) := by linarith [mul_exp_neg_le_exp_neg_one x]
  dsimp only [crowdPhi]; linarith [Real.lambertW_ge_neg_one hx]

/-- Conjugate root functional equation `φ(x) exp(-φ(x)) = x exp(-x)` for all `x : ℝ`. -/
theorem crowdPhi_mul_exp_neg (x : ℝ) :
    crowdPhi x * Real.exp (-crowdPhi x) = x * Real.exp (-x) := by
  have hx : -Real.exp (-1) ≤ -x * Real.exp (-x) := by linarith [mul_exp_neg_le_exp_neg_one x]
  have hW := Real.lambertW_mul_exp hx
  dsimp only [crowdPhi]; rw [neg_neg, neg_mul]; linarith

/-- On `(-∞, 1]`, `crowdPhi` coincides with the identity `crowdPhi x = x`. -/
theorem crowdPhi_eq_self_of_le_one {x : ℝ} (hx : x ≤ 1) : crowdPhi x = x := by
  dsimp only [crowdPhi]; linarith [Real.lambertW_mul_exp_self (w := -x) (by linarith)]

/-- Continuity of `crowdPhi` on all of `ℝ`. -/
theorem continuous_crowdPhi : Continuous crowdPhi := by
  rw [crowdPhi_def]
  refine Continuous.neg (Real.continuousOn_lambertW.comp_continuous
    (f := fun x : ℝ ↦ -x * Real.exp (-x))
    (continuous_neg.mul (Real.continuous_exp.comp continuous_neg)) fun x ↦ ?_)
  rw [mem_Ici]; linarith [mul_exp_neg_le_exp_neg_one x]

/-- For every `α > 1`, `0 < crowdPhi α`. -/
theorem crowdPhi_pos {α : ℝ} (hα : 1 < α) : 0 < crowdPhi α := by
  have hx_lt : -α * Real.exp (-α) < 0 := by
    linarith [mul_pos (zero_lt_one.trans hα) (Real.exp_pos (-α))]
  have hx_ge : -Real.exp (-1) ≤ -α * Real.exp (-α) := by linarith [mul_exp_neg_le_exp_neg_one α]
  have h0_mem : (0 : ℝ) ∈ Ici (-Real.exp (-1)) := by rw [mem_Ici]; linarith [Real.exp_pos (-1)]
  have hW_lt : Real.lambertW (-α * Real.exp (-α)) < 0 := by
    rw [← Real.lambertW_zero]; exact Real.lambertW_strictMonoOn hx_ge h0_mem hx_lt
  dsimp only [crowdPhi]; linarith

/-- For every `α > 1`, `crowdPhi α < 1`. -/
theorem crowdPhi_lt_one {α : ℝ} (hα : 1 < α) : crowdPhi α < 1 := by
  have hx_gt : -Real.exp (-1) < -α * Real.exp (-α) := by
    linarith [mul_exp_neg_lt_exp_neg_one_of_ne_one hα.ne']
  dsimp only [crowdPhi]; linarith [Real.lambertW_neg_one_lt hx_gt]

/-- `crowdPhi` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_crowdPhi : StrictAntiOn crowdPhi (Ici 1) := by
  intro α hα β hβ hαβ
  have hdec := strictAntiOn_mul_exp_neg_Ici hα hβ hαβ
  have hxα : -Real.exp (-1) ≤ -α * Real.exp (-α) := by linarith [mul_exp_neg_le_exp_neg_one α]
  have hxβ : -Real.exp (-1) ≤ -β * Real.exp (-β) := by linarith [mul_exp_neg_le_exp_neg_one β]
  dsimp only [crowdPhi]; linarith [Real.lambertW_strictMonoOn hxα hxβ (by linarith)]

/-- Two-root classification: for `α > 1` and any `u : ℝ`, `u exp(-u) = α exp(-α)` if and only if
`u = α` or `u = crowdPhi α`. -/
theorem mul_exp_neg_eq_iff_of_one_lt {α u : ℝ} (hα : 1 < α) :
    u * Real.exp (-u) = α * Real.exp (-α) ↔ u = α ∨ u = crowdPhi α := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases le_or_gt 1 u with hu1 | hu1
    · exact Or.inl (strictAntiOn_mul_exp_neg_Ici.injOn hu1 hα.le heq)
    · refine Or.inr ?_
      rw [← crowdPhi_eq_self_of_le_one hu1.le]; dsimp only [crowdPhi]; congr 2; linarith
  · rintro (rfl | rfl)
    · rfl
    · exact crowdPhi_mul_exp_neg α

/-- Critical sensitivity threshold
`s^* = min_{1 ≤ K ≤ I - 1} inf_{α > 1} ((I - K) α + K φ(α))`
for `2 ≤ I`, totalized as `0` for `I < 2`. -/
noncomputable def crowdCriticalS (I : ℕ) : ℝ :=
  if hI : 2 ≤ I then
    (Finset.Icc 1 (I - 1)).inf'
      (Finset.nonempty_Icc.mpr (by omega))
      fun K : ℕ ↦ sInf ((fun α : ℝ ↦ ((I - K : ℕ) : ℝ) * α + (K : ℝ) * crowdPhi α) '' Ioi 1)
  else 0

/-- Explicit formula for `crowdCriticalS I` when `2 ≤ I`. -/
theorem crowdCriticalS_of_two_le {I : ℕ} (hI : 2 ≤ I) :
    crowdCriticalS I =
      (Finset.Icc 1 (I - 1)).inf'
        (Finset.nonempty_Icc.mpr (by omega))
        fun K : ℕ ↦ sInf ((fun α : ℝ ↦ ((I - K : ℕ) : ℝ) * α + (K : ℝ) * crowdPhi α) ''
          Ioi 1) := by
  dsimp only [crowdCriticalS]; split_ifs; rfl

private lemma bddBelow_crowdCriticalS_branch (I K : ℕ) (hIK : 1 ≤ I - K) :
    BddBelow ((fun α : ℝ ↦ ((I - K : ℕ) : ℝ) * α + (K : ℝ) * crowdPhi α) '' Ioi 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have hIK_real : (1 : ℝ) ≤ ((I - K : ℕ) : ℝ) := by exact_mod_cast hIK
  have hphi_nn : 0 ≤ (K : ℝ) * crowdPhi α :=
    mul_nonneg (Nat.cast_nonneg K) (crowdPhi_pos (mem_Ioi.mp hα)).le
  nlinarith [mem_Ioi.mp hα]

/-- Lower bound `1 ≤ crowdCriticalS I` whenever `2 ≤ I`. -/
theorem one_le_crowdCriticalS {I : ℕ} (hI : 2 ≤ I) : 1 ≤ crowdCriticalS I := by
  rw [crowdCriticalS_of_two_le hI, Finset.le_inf'_iff]
  intro K hK
  rw [Finset.mem_Icc] at hK
  refine le_csInf ((nonempty_Ioi (a := (1 : ℝ))).image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  have hIK : (1 : ℝ) ≤ ((I - K : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ I - K by omega)
  have hphi_nn : 0 ≤ (K : ℝ) * crowdPhi α :=
    mul_nonneg (Nat.cast_nonneg K) (crowdPhi_pos (mem_Ioi.mp hα)).le
  nlinarith [mem_Ioi.mp hα]

/-- Upper bound `crowdCriticalS I ≤ (I - K) α + K φ(α)` for every `1 ≤ K ≤ I - 1` and `α > 1`. -/
theorem crowdCriticalS_le_of_mem_Icc {I K : ℕ} (hI : 2 ≤ I) (hK1 : 1 ≤ K) (hK2 : K ≤ I - 1)
    {α : ℝ} (hα : 1 < α) :
    crowdCriticalS I ≤ ((I - K : ℕ) : ℝ) * α + (K : ℝ) * crowdPhi α := by
  rw [crowdCriticalS_of_two_le hI]
  have hK_mem : K ∈ Finset.Icc 1 (I - 1) := Finset.mem_Icc.mpr ⟨hK1, hK2⟩
  refine (Finset.inf'_le _ hK_mem).trans ?_
  exact csInf_le (bddBelow_crowdCriticalS_branch I K (by omega)) ⟨α, hα, rfl⟩

end CrowdPhiAndCriticalS

/-! ### 4. Uniqueness below `crowdCriticalS`, non-uniform stationary points above, and `I = 3` -/

section RegularGraphThreshold

variable {V : Type*} [Fintype V]

/-- Below the critical threshold `crowdCriticalS (Fintype.card V)`, the uniform distribution
`uniformSimplex V` is the unique stationary point of `crowdFlow hG hs` on any connected
`d`-regular graph. -/
theorem eq_uniformSimplex_of_isStationaryPoint_lt_crowdCriticalS [Nontrivial V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {s : ℝ} (hs : 0 ≤ s)
    (hs_lt : s < crowdCriticalS (Fintype.card V)) {y : Simplex V}
    (hy : Dynamics.Semigroup.IsStationaryPoint (crowdFlow hG hs) y) :
    y = uniformSimplex V := by
  have hI : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hflux := exists_const_mul_exp_of_isStationaryPoint_regular hG hreg hs hy
  rcases hs.eq_or_lt with rfl | hs_pos
  · refine eq_uniformSimplex_of_const fun i j ↦ ?_
    simpa using hflux i j
  · let x : V → ℝ := fun i ↦ s * y.1 i
    have hx_nn (i : V) : 0 ≤ x i := mul_nonneg hs_pos.le (y.2.1 i)
    have hx_sum : ∑ i : V, x i = s := by
      dsimp only [x]
      rw [← Finset.mul_sum, y.2.2, mul_one]
    have hx_flux (i j : V) : x i * Real.exp (-x i) = x j * Real.exp (-x j) := by
      dsimp only [x]
      have h := congrArg (s * ·) (hflux i j)
      simpa only [neg_mul, mul_assoc] using h
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    set v : ℝ := x i₀ * Real.exp (-x i₀)
    have hv_eq (i : V) : x i * Real.exp (-x i) = v := hx_flux i i₀
    have hv_nn : 0 ≤ v := mul_nonneg (hx_nn i₀) (Real.exp_pos _).le
    have hv_le : v ≤ Real.exp (-1) := mul_exp_neg_le_exp_neg_one (x i₀)
    rcases hv_nn.eq_or_lt with hv0 | hv_pos
    · exfalso
      have hx0 (i : V) : x i = 0 :=
        (mul_eq_zero.mp ((hv_eq i).trans hv0.symm)).resolve_right (Real.exp_ne_zero _)
      have hsum0 : ∑ i : V, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hx0 i
      linarith
    · rcases hv_le.eq_or_lt with hv_top | hv_lt
      · refine eq_uniformSimplex_of_const fun i j ↦ ?_
        have hi1 : x i = 1 := mul_exp_neg_eq_exp_neg_one_iff.mp ((hv_eq i).trans hv_top)
        have hj1 : x j = 1 := mul_exp_neg_eq_exp_neg_one_iff.mp ((hv_eq j).trans hv_top)
        exact mul_left_cancel₀ hs_pos.ne' (hi1.trans hj1.symm)
      · have htend : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 v hv_pos)
        let M : ℝ := max 1 M₀
        have hM1 : 1 ≤ M := le_max_left 1 M₀
        have hMv : M * Real.exp (-M) < v := hM₀ M (le_max_right 1 M₀)
        obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' hM1
          continuous_mul_exp_neg.continuousOn
          ⟨hMv.le, show v ≤ 1 * Real.exp (-1) by linarith [hv_lt]⟩
        dsimp only at hα_eq
        have hα1 : 1 < α := lt_of_le_of_ne hα_mem.1 fun h1 ↦ by
          rw [← h1, one_mul] at hα_eq; exact hv_lt.ne hα_eq.symm
        have hx_two (i : V) : x i = α ∨ x i = crowdPhi α :=
          (mul_exp_neg_eq_iff_of_one_lt hα1).mp ((hv_eq i).trans hα_eq.symm)
        classical
        let S : Finset V := Finset.univ.filter fun i : V ↦ x i = crowdPhi α
        let K : ℕ := S.card
        have hK_le : K ≤ Fintype.card V := Finset.card_filter_le _ _
        by_cases hK0 : K = 0
        · have hS_empty : S = ∅ := Finset.card_eq_zero.mp hK0
          have hx_all (i : V) : x i = α := (hx_two i).resolve_right fun hi ↦ by
            have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            exact Finset.notMem_empty i (hS_empty ▸ hmem)
          exact eq_uniformSimplex_of_const fun i j ↦
            mul_left_cancel₀ hs_pos.ne' ((hx_all i).trans (hx_all j).symm)
        · by_cases hKI : K = Fintype.card V
          · have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S hKI
            have hx_all (i : V) : x i = crowdPhi α := by
              have hmem : i ∈ S := hS_univ ▸ Finset.mem_univ i
              exact (Finset.mem_filter.mp hmem).2
            exact eq_uniformSimplex_of_const fun i j ↦
              mul_left_cancel₀ hs_pos.ne' ((hx_all i).trans (hx_all j).symm)
          · exfalso
            have hsum_S : ∑ i ∈ S, x i = (K : ℝ) * crowdPhi α := by
              rw [Finset.sum_congr rfl (g := fun _ ↦ crowdPhi α)
                fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
            have hsum_Sc : ∑ i ∈ Sᶜ, x i = ((Fintype.card V - K : ℕ) : ℝ) * α := by
              rw [Finset.sum_congr rfl (g := fun _ ↦ α) fun i hi ↦
                (hx_two i).resolve_right fun hphi ↦
                  Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hphi⟩)]
              rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul]
            have hge := crowdCriticalS_le_of_mem_Icc (K := K) hI (by omega) (by omega) hα1
            linarith [hx_sum, Finset.sum_add_sum_compl S x, hsum_S, hsum_Sc, hge]

/-- For `0 ≤ s < crowdCriticalS (Fintype.card V)` on a connected `d`-regular graph, the
stationary set of `crowdFlow hG hs` is the singleton `{uniformSimplex V}`. -/
theorem stationarySet_crowdFlow_eq_singleton_of_lt_crowdCriticalS [Nontrivial V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {s : ℝ} (hs : 0 ≤ s)
    (hs_lt : s < crowdCriticalS (Fintype.card V)) :
    Dynamics.Semigroup.stationarySet (crowdFlow hG hs) = {uniformSimplex V} := by
  ext y
  rw [Dynamics.Semigroup.mem_stationarySet_iff, mem_singleton_iff]
  exact ⟨eq_uniformSimplex_of_isStationaryPoint_lt_crowdCriticalS hG hreg hs hs_lt,
    fun hy ↦ hy ▸ isStationaryPoint_crowdFlow_uniformSimplex hG hreg hs⟩

/-- Above the critical threshold `crowdCriticalS (Fintype.card V)`, there exists a non-uniform
stationary point of `crowdFlow hG hs` on any connected `d`-regular graph. -/
theorem exists_ne_uniformSimplex_isStationaryPoint_of_gt_crowdCriticalS [Nontrivial V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {s : ℝ} (hs : 0 ≤ s)
    (hs_gt : crowdCriticalS (Fintype.card V) < s) :
    ∃ y : Simplex V, y ≠ uniformSimplex V ∧
      Dynamics.Semigroup.IsStationaryPoint (crowdFlow hG hs) y := by
  classical
  have hI : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one ((one_le_crowdCriticalS hI).trans hs_gt.le)
  rw [crowdCriticalS_of_two_le hI, Finset.inf'_lt_iff] at hs_gt
  obtain ⟨K, hK_mem, hK_lt⟩ := hs_gt
  rw [Finset.mem_Icc] at hK_mem
  let g : ℝ → ℝ := fun α ↦ ((Fintype.card V - K : ℕ) : ℝ) * α + (K : ℝ) * crowdPhi α
  obtain ⟨_, ⟨α₀, hα₀_mem, rfl⟩, hg_α₀⟩ :=
    (csInf_lt_iff (bddBelow_crowdCriticalS_branch (Fintype.card V) K (by omega))
      ((nonempty_Ioi (a := (1 : ℝ))).image g)).mp hK_lt
  have hα₀_gt : 1 < α₀ := mem_Ioi.mp hα₀_mem
  let α₁ : ℝ := max (s + 1) α₀
  have hg_α₁ : s < g α₁ := by
    have hIK : (1 : ℝ) ≤ ((Fintype.card V - K : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card V - K by omega)
    have hphi_nn : 0 ≤ (K : ℝ) * crowdPhi α₁ :=
      mul_nonneg (Nat.cast_nonneg K) (crowdPhi_pos (hα₀_gt.trans_le (le_max_right _ _))).le
    dsimp only [g]; nlinarith [le_max_left (s + 1) α₀]
  have hg_cont : Continuous g :=
    (continuous_const.mul continuous_id).add (continuous_const.mul continuous_crowdPhi)
  obtain ⟨α, hα_mem, hα_eq⟩ :=
    intermediate_value_Icc (le_max_right (s + 1) α₀) hg_cont.continuousOn ⟨hg_α₀.le, hg_α₁.le⟩
  have hα_gt : 1 < α := hα₀_gt.trans_le hα_mem.1
  obtain ⟨S, -, hS_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := K) (by simp; omega)
  let y_vec : V → ℝ := fun i ↦ if i ∈ S then crowdPhi α / s else α / s
  have hy_nn (i : V) : 0 ≤ y_vec i := by
    dsimp only [y_vec]; split_ifs
    · exact div_nonneg (crowdPhi_pos hα_gt).le hs_pos.le
    · exact div_nonneg (zero_lt_one.trans hα_gt).le hs_pos.le
  have hy_sum : ∑ i : V, y_vec i = 1 := by
    have hS_sum : ∑ i ∈ S, y_vec i = (K : ℝ) * (crowdPhi α / s) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ crowdPhi α / s) fun i hi ↦ by simp [y_vec, hi]]
      simp [hS_card]
    have hSc_sum : ∑ i ∈ Sᶜ, y_vec i = ((Fintype.card V - K : ℕ) : ℝ) * (α / s) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ α / s)
        fun i hi ↦ by simp [y_vec, Finset.mem_compl.mp hi]]
      simp [Finset.card_compl, hS_card]
    have htot : (K : ℝ) * (crowdPhi α / s) + ((Fintype.card V - K : ℕ) : ℝ) * (α / s) =
        g α / s := by dsimp only [g]; ring
    rw [← Finset.sum_add_sum_compl S y_vec, hS_sum, hSc_sum, htot, hα_eq, div_self hs_pos.ne']
  let y : Simplex V := ⟨y_vec, hy_nn, hy_sum⟩
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨i₁, hi₁⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₂, hi₂⟩ : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
    intro heq
    have h1 := congrArg (fun z : Simplex V ↦ z.1 i₁) heq
    have h2 := congrArg (fun z : Simplex V ↦ z.1 i₂) heq
    simp only [uniformSimplex_apply, y, y_vec, hi₁, Finset.mem_compl.mp hi₂, ↓reduceIte] at h1 h2
    linarith [div_lt_div_of_pos_right ((crowdPhi_lt_one hα_gt).trans hα_gt) hs_pos]
  · rw [isStationaryPoint_crowdFlow_iff_crowdDrift_eq_zero]
    ext i
    rw [Pi.zero_apply, crowdDrift_apply]
    have hflux (j : V) : y.1 j * Real.exp (-s * y.1 j) = α * Real.exp (-α) / s := by
      dsimp only [y, y_vec]
      split_ifs with hj
      · have hmul : -s * (crowdPhi α / s) = -crowdPhi α := by field_simp [hs_pos.ne']
        rw [hmul, div_mul_eq_mul_div, crowdPhi_mul_exp_neg]
      · have hmul : -s * (α / s) = -α := by field_simp [hs_pos.ne']
        rw [hmul, div_mul_eq_mul_div]
    simp_rw [hflux]
    rw [← Finset.mul_sum, sum_routingMatrix_col_of_isRegularOfDegree hG hreg i, mul_one,
      neg_add_cancel]

private lemma log_sub_critical_aux_nonneg {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ Real.log t - (2741 / 1000 : ℝ) * (t - 1) / (t + 2) := by
  let c : ℝ := 2741 / 1000
  let q : ℝ → ℝ := fun u ↦ Real.log u - c * (u - 1) / (u + 2)
  have hq_deriv (u : ℝ) (hu : 0 < u) :
      HasDerivAt q ((u ^ 2 - (4223 / 1000 : ℝ) * u + 4) / (u * (u + 2) ^ 2)) u := by
    have hrewrite : ∀ᶠ w in 𝓝 u, q w = Real.log w - c + (3 * c) * (w + 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hu] with w hw
      have hw2 : w + 2 ≠ 0 := by linarith [mem_Ioi.mp hw]
      dsimp only [q, c]; field_simp [hw2]; ring
    have hinv : HasDerivAt (fun w ↦ (w + 2)⁻¹) (-1 / (u + 2) ^ 2) u :=
      ((hasDerivAt_id' u).add_const (2 : ℝ)).fun_inv (by linarith : u + 2 ≠ 0)
    have hd : HasDerivAt (fun w ↦ Real.log w - c + (3 * c) * (w + 2)⁻¹)
        (u⁻¹ + (3 * c) * (-1 / (u + 2) ^ 2)) u :=
      ((Real.hasDerivAt_log hu.ne').sub_const c).fun_add (hinv.const_mul (3 * c))
    refine (hd.congr_of_eventuallyEq hrewrite).congr_deriv ?_
    have hu2 : u + 2 ≠ 0 := by linarith
    dsimp only [c]; field_simp [hu.ne', hu2]; ring
  have hq_cont : ContinuousOn q (Ici (1 : ℝ)) :=
    (Real.continuousOn_log.mono fun _ hu ↦ (zero_lt_one.trans_le hu).ne').sub
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.add continuousOn_const) fun _ hu ↦ by linarith [mem_Ici.mp hu])
  have hmid : ∀ u ∈ Icc (278 / 100 : ℝ) (280 / 100), 0 < q u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hlog_lb : 2 - Real.exp 1 / u ≤ Real.log u := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) hu_pos)
      rw [Real.log_div (Real.exp_pos 1).ne' hu_pos.ne', Real.log_exp] at h1
      linarith
    have hquad : 0 < (2 * u - Real.exp 1) * (u + 2) - c * u * (u - 1) := by
      dsimp only [c]; nlinarith [hu.1, hu.2, Real.exp_one_lt_d9]
    have hrat : c * (u - 1) / (u + 2) < 2 - Real.exp 1 / u := by
      rw [div_lt_iff₀ (by linarith [hu.1] : 0 < u + 2)]
      have h2 : (2 - Real.exp 1 / u) * (u + 2) = ((2 * u - Real.exp 1) * (u + 2)) / u := by
        field_simp [hu_pos.ne']
      rw [h2, lt_div_iff₀ hu_pos]; linarith
    dsimp only [q]; linarith
  rcases le_or_gt t (278 / 100 : ℝ) with ht1 | ht1
  · obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (s := Icc (1 : ℝ) (278 / 100))
        ⟨1, left_mem_Icc.mpr (by norm_num)⟩ (hq_cont.mono Icc_subset_Ici_self)
    suffices h0 : 0 ≤ q t₀ from h0.trans (ht₀_min ⟨ht, ht1⟩)
    rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_gt
    · simp [q]
    · rcases eq_or_lt_of_le ht₀_mem.2 with rfl | ht₀_lt
      · exact (hmid (278 / 100) ⟨le_rfl, by norm_num⟩).le
      · exfalso
        have hder0 : deriv q t₀ = 0 :=
          (ht₀_min.isLocalMin (Icc_mem_nhds ht₀_gt ht₀_lt)).deriv_eq_zero
        have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt
        rw [(hq_deriv t₀ ht₀_pos).deriv] at hder0
        have hnum0 : t₀ ^ 2 - (4223 / 1000 : ℝ) * t₀ + 4 = 0 :=
          (div_eq_zero_iff.mp hder0).resolve_right (by positivity)
        have ht₀_lt_two : t₀ < 2 := by
          by_contra hge; push Not at hge
          nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < t₀ - 144 / 100)
            (by linarith : t₀ - 2783 / 1000 < 0)]
        have hmono : StrictMonoOn q (Icc 1 t₀) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 1 t₀)
            (hq_cont.mono Icc_subset_Ici_self) fun u hu ↦ ?_
          rw [interior_Icc] at hu
          have hu_pos : 0 < u := zero_lt_one.trans hu.1
          rw [(hq_deriv u hu_pos).deriv]
          refine div_pos ?_ (by positivity)
          have hfac : u ^ 2 - (4223 / 1000 : ℝ) * u + 4 =
              (u - t₀) * (u + t₀ - 4223 / 1000) := by linarith [hnum0]
          rw [hfac]
          exact mul_pos_of_neg_of_neg (by linarith [hu.2]) (by linarith [hu.2, ht₀_lt_two])
        have hlt_q : q 1 < q t₀ :=
          hmono (left_mem_Icc.mpr ht₀_gt.le) (right_mem_Icc.mpr ht₀_gt.le) ht₀_gt
        have hle_q : q t₀ ≤ q 1 := ht₀_min ⟨le_rfl, by norm_num⟩
        linarith
  · rcases le_or_gt t (280 / 100 : ℝ) with ht2 | ht2
    · exact (hmid t ⟨ht1.le, ht2⟩).le
    · have hmono : StrictMonoOn q (Ici (280 / 100 : ℝ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _)
          (hq_cont.mono (Ici_subset_Ici.mpr (by norm_num))) fun u hu ↦ ?_
        rw [interior_Ici] at hu
        have hu_gt : (280 / 100 : ℝ) < u := mem_Ioi.mp hu
        have hu_pos : 0 < u := by linarith
        rw [(hq_deriv u hu_pos).deriv]
        refine div_pos ?_ (by positivity)
        nlinarith [mul_pos (by linarith : 0 < u - 143 / 100) (by linarith : 0 < u - 2793 / 1000)]
      exact (hmid (280 / 100) ⟨by norm_num, le_rfl⟩).le.trans
        (hmono.monotoneOn self_mem_Ici ht2.le ht2.le)

/-- Numerical bounds on the `I = 3` regular-graph critical threshold:
`2.74 < crowdCriticalS 3 < 2.75` (matching `s^* ≈ 2.7456`). -/
theorem crowdCriticalS_three_bounds :
    (274 : ℝ) / 100 < crowdCriticalS 3 ∧ crowdCriticalS 3 < (275 : ℝ) / 100 := by
  constructor
  · have hlb : (2741 / 1000 : ℝ) ≤ crowdCriticalS 3 := by
      rw [crowdCriticalS_of_two_le (by omega), Finset.le_inf'_iff]
      intro K hK
      rw [Finset.mem_Icc] at hK
      refine le_csInf ((nonempty_Ioi (a := (1 : ℝ))).image _) ?_
      rintro _ ⟨α, hα, rfl⟩
      have hα1 : 1 < α := mem_Ioi.mp hα
      let y : ℝ := crowdPhi α
      have hy_pos : 0 < y := crowdPhi_pos hα1
      have hy_lt : y < 1 := crowdPhi_lt_one hα1
      let t : ℝ := α / y
      have ht_gt : 1 < t := (one_lt_div hy_pos).mpr (hy_lt.trans hα1)
      have hexp_eq : Real.exp (α - y) = t := by
        have hmul : y * Real.exp (-y) = α * Real.exp (-α) := crowdPhi_mul_exp_neg α
        rw [sub_eq_add_neg, Real.exp_add]
        have h1 : Real.exp α * Real.exp (-y) * y = α := by
          calc Real.exp α * Real.exp (-y) * y
              = Real.exp α * (y * Real.exp (-y)) := by ring
            _ = α * (Real.exp α * Real.exp (-α)) := by rw [hmul]; ring
            _ = α := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        exact eq_div_of_mul_eq hy_pos.ne' h1
      have hy_eq : (t - 1) * y = Real.log t := by
        have hsub : α - y = Real.log t := by rw [← hexp_eq, Real.log_exp]
        have hty : t * y = α := div_mul_cancel₀ α hy_pos.ne'
        linarith
      have hsum2 : (2741 / 1000 : ℝ) ≤ α + 2 * y := by
        have hq := log_sub_critical_aux_nonneg ht_gt.le
        have ht2_pos : 0 < t + 2 := by linarith
        have hle_log : (2741 / 1000 : ℝ) * (t - 1) ≤ (t + 2) * Real.log t := by
          have h1 : (2741 / 1000 : ℝ) * (t - 1) / (t + 2) ≤ Real.log t := by linarith
          linarith [(div_le_iff₀ ht2_pos).mp h1]
        have hty : t * y = α := div_mul_cancel₀ α hy_pos.ne'
        have hid : (t + 2) * Real.log t = (t - 1) * (α + 2 * y) := by rw [← hy_eq]; nlinarith
        nlinarith [sub_pos.mpr ht_gt]
      rcases (show K = 1 ∨ K = 2 by omega) with rfl | rfl <;> norm_num
      · dsimp only [y] at hsum2 hy_lt; linarith
      · exact hsum2
    linarith
  · have hle := crowdCriticalS_le_of_mem_Icc (I := 3) (K := 2) (by omega) (by omega) (by omega)
      (α := 8 / 5) (by norm_num)
    have hphi_lt : crowdPhi (8 / 5) < 23 / 40 := by
      by_contra hge; push Not at hge
      have hle_exp : (23 / 40 : ℝ) * Real.exp (-(23 / 40)) ≤
          (8 / 5 : ℝ) * Real.exp (-(8 / 5)) := by
        rw [← crowdPhi_mul_exp_neg (8 / 5)]
        exact strictMonoOn_mul_exp_neg_Icc.monotoneOn ⟨by norm_num, by norm_num⟩
          ⟨(crowdPhi_pos (by norm_num)).le, (crowdPhi_lt_one (by norm_num)).le⟩ hge
      have hmul := mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos (8 / 5)).le
      simp only [mul_assoc, ← Real.exp_add] at hmul
      rw [neg_add_cancel, Real.exp_zero, mul_one,
        show -(23 / 40 : ℝ) + 8 / 5 = 1 + 1 / 40 by norm_num, Real.exp_add] at hmul
      nlinarith [Real.exp_one_gt_d9, Real.add_one_le_exp (1 / 40 : ℝ), Real.exp_pos (1 : ℝ)]
    norm_num at hle
    linarith

end RegularGraphThreshold

end Papers.arxiv_1009_5021
