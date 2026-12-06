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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_1009_5021.Defs

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Crowd Dynamics Model: Simplex, Finite Configurations, Graph Routing, and Departure Factors

Formalizes the state spaces, city-graph routing chain, and per-station product-form factors of the
crowd dynamics model in Section 5 of Jean-Yves Le Boudec's paper *The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points* (`arXiv:1009.5021v4`):
- The finite-population configuration space `CrowdConfig V N`, the compact Polish probability
  simplex `Simplex V`, the rescaling map `scaleConfig V N : CrowdConfig V N → Simplex V`, feasible
  occupancy grids `crowdSupport V N`, and asymptotic grid density `exists_tendsto_crowdSupport`.
- The connected city graph `G : SimpleGraph V`, Markov routing matrix `routingMatrix G` (Eq. (12)),
  degree stationary distribution `routingStatDist G` (Eq. (15)), and routing detailed balance
  `routingStatDist_mul_routingMatrix_comm`.
- The state-dependent per-person departure rate `crowdDepRate c k = (1 - c)^{k - 1}` (Eq. (13)),
  the single-station product-form factor `crowdStatFactor` (with the denominator product
  $\prod_{m=1}^{n_i} \mu^N(m)$), and the unnormalized configuration weight `crowdStatWeight`.

## Main declarations

- `Papers.arxiv_1009_5021.Simplex`, `Papers.arxiv_1009_5021.CrowdConfig`,
  `Papers.arxiv_1009_5021.scaleConfig`, `Papers.arxiv_1009_5021.crowdSupport`,
  `Papers.arxiv_1009_5021.exists_tendsto_crowdSupport`.
- `Papers.arxiv_1009_5021.routingMatrix`, `Papers.arxiv_1009_5021.routingStatDist`,
  `Papers.arxiv_1009_5021.routingStatDist_mul_routingMatrix_comm`,
  `Papers.arxiv_1009_5021.routingStatDist_vecMul_routingMatrix`.
- `Papers.arxiv_1009_5021.crowdDepRate`, `Papers.arxiv_1009_5021.crowdStatFactor`,
  `Papers.arxiv_1009_5021.crowdStatFactor_succ_mul`, `Papers.arxiv_1009_5021.crowdStatWeight`.

## Source correspondence

Corresponds to `ex.tex` (Section 5):
- Eq. (12) and Eq. (15) (lines 5--30): `routingMatrix`, `routingStatDist`,
  `routingStatDist_mul_routingMatrix_comm`, `routingStatDist_vecMul_routingMatrix`.
- Occupancy rescaling $Y^N = X^N / N$ (Eq. (17)) and simplex $\Delta_I$ (lines 42--64): `Simplex`,
  `CrowdConfig`, `scaleConfig`, `crowdSupport`, `exists_tendsto_crowdSupport`.
- Departure rate $\mu^N(k) = (1 - c)^{k - 1}$ (Eq. (13)) and unnormalized product-form weights
  (Eq. (14), lines 16--25): `crowdDepRate`, `crowdStatFactor`, `crowdStatWeight`.

## Formalization notes

See `Papers/arxiv_1009_5021/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1009_5021/Errata.lean`: `crowdStatFactor` places $\prod_{m=1}^{n_i} \mu^N(m)$ in the
denominator (matching the v4 title-page Erratum footnote at `main.tex:598-601`) so that birth-death
detailed balance `crowdStatFactor_succ_mul` holds.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter TopologicalSpace
open scoped Matrix NNReal Topology

/-! ### 1. Probability simplex, finite-population configurations, and scaling -/

section SimplexAndConfigs

variable (V : Type*) [Fintype V]

/-- The finite-dimensional probability simplex
$\Delta_V = \{ y : V \to \mathbb{R} \mid (\forall i,\, 0 \le y_i) \land \sum_i y_i = 1 \}$,
equipped with the subspace sup-norm metric and Borel $\sigma$-algebra from `V → ℝ`. -/
abbrev Simplex : Type _ :=
  { y : V → ℝ // (∀ i : V, 0 ≤ y i) ∧ ∑ i : V, y i = 1 }

/-- `Simplex V` is a closed subset of `V → ℝ`. -/
theorem isClosed_simplex : IsClosed { y : V → ℝ | (∀ i : V, 0 ≤ y i) ∧ ∑ i : V, y i = 1 } := by
  have h1 : IsClosed { y : V → ℝ | ∀ i : V, 0 ≤ y i } := by
    rw [show { y : V → ℝ | ∀ i : V, 0 ≤ y i } = ⋂ i : V, { y : V → ℝ | 0 ≤ y i } by
      ext y; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed { y : V → ℝ | ∑ i : V, y i = 1 } :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  exact h1.inter h2

/-- Every point of `Simplex V` has coordinates bounded above by `1`. -/
theorem simplex_le_one (y : Simplex V) (i : V) : y.1 i ≤ 1 := by
  have hsum := y.2.2
  have hle : y.1 i ≤ ∑ j : V, y.1 j :=
    Finset.single_le_sum (fun j _ ↦ y.2.1 j) (Finset.mem_univ i)
  linarith

/-- Compactness of the finite-dimensional probability simplex `Simplex V`. -/
scoped instance instCompactSpaceSimplex : CompactSpace (Simplex V) := by
  have hc : IsCompact { y : V → ℝ | (∀ i : V, 0 ≤ y i) ∧ ∑ i : V, y i = 1 } := by
    have hsub : { y : V → ℝ | (∀ i : V, 0 ≤ y i) ∧ ∑ i : V, y i = 1 } ⊆
        Metric.closedBall (0 : V → ℝ) 1 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (hy.1 i)]
      have hle : y i ≤ ∑ j : V, y j :=
        Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
      linarith [hy.2]
    exact (isCompact_closedBall (0 : V → ℝ) 1).of_isClosed_subset (isClosed_simplex V) hsub
  exact isCompact_iff_compactSpace.mp hc

/-- Polish space structure on the closed simplex `Simplex V`. -/
scoped instance instPolishSpaceSimplex : PolishSpace (Simplex V) :=
  (isClosed_simplex V).polishSpace

/-- Finite-population state space
$\{ n : V \to \mathbb{N} \mid \sum_{i \in V} n_i = N \}$ for $N$ individuals on `V`. -/
abbrev CrowdConfig (N : ℕ+) : Type _ :=
  { n : V → ℕ // ∑ i : V, n i = (N : ℕ) }

/-- Injection of finite-population configurations into bounded tuples `V → Fin (N + 1)`. -/
def crowdConfigEquivFin (N : ℕ+) :
    CrowdConfig V N ↪ (V → Fin (N + 1)) where
  toFun n i := ⟨n.1 i, Nat.lt_succ_of_le (by
    have hle : n.1 i ≤ ∑ j : V, n.1 j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega)⟩
  inj' n₁ n₂ h := Subtype.ext <| funext fun i ↦ by
    have := congrArg (fun f : V → Fin (N + 1) ↦ (f i).1) h
    exact this

/-- Finite enumeration of `CrowdConfig V N` induced by `crowdConfigEquivFin`. -/
noncomputable scoped instance instFintypeCrowdConfig [DecidableEq V] (N : ℕ+) :
    Fintype (CrowdConfig V N) :=
  Fintype.ofInjective (crowdConfigEquivFin V N) (crowdConfigEquivFin V N).injective

/-- Nonemptiness of `CrowdConfig V N` whenever `V` is nonempty. -/
scoped instance instNonemptyCrowdConfig [Nonempty V] (N : ℕ+) : Nonempty (CrowdConfig V N) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨⟨fun i ↦ if i = v₀ then (N : ℕ) else 0, by simp⟩⟩

/-- Scaling map $n \mapsto n / N$ sending a finite-population state $n$ to $\Delta_V$. -/
@[expose] noncomputable def scaleConfig (N : ℕ+) (n : CrowdConfig V N) : Simplex V :=
  ⟨fun i ↦ (n.1 i : ℝ) / (N : ℝ),
    fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    by
      rw [← Finset.sum_div]
      have hsum : (∑ i : V, (n.1 i : ℝ)) = (N : ℝ) := by exact_mod_cast n.2
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [hsum, div_self hN]⟩

@[simp]
theorem scaleConfig_apply (N : ℕ+) (n : CrowdConfig V N) (i : V) :
    (scaleConfig V N n).1 i = (n.1 i : ℝ) / (N : ℝ) := rfl

/-- `scaleConfig V N` is injective. -/
theorem scaleConfig_injective (N : ℕ+) : Function.Injective (scaleConfig V N) := by
  intro n₁ n₂ h
  ext i
  have hi := congrArg (fun y : Simplex V ↦ y.1 i) h
  simp only [scaleConfig_apply] at hi
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have heq : (n₁.1 i : ℝ) = (n₂.1 i : ℝ) := (div_left_inj₀ hN).mp hi
  exact Nat.cast_injective heq

/-- Feasible grid $\Delta_V^N \subseteq \Delta_V$ of occupancy measures for population $N$. -/
@[expose] noncomputable def crowdSupport (N : ℕ+) : Set (Simplex V) :=
  Set.range (scaleConfig V N)

/-- Unfolding identity for `crowdSupport`. -/
theorem crowdSupport_def (N : ℕ+) :
    crowdSupport V N = Set.range (scaleConfig V N) := rfl

@[simp]
theorem mem_crowdSupport_iff {N : ℕ+} {y : Simplex V} :
    y ∈ crowdSupport V N ↔ ∃ n : CrowdConfig V N, scaleConfig V N n = y :=
  Iff.rfl

/-- Asymptotic density of the feasible grid $\Delta_V^N$ in $\Delta_V$: every $y_0 \in \Delta_V$
is the limit of a sequence $z_N \in \Delta_V^N$. -/
theorem exists_tendsto_crowdSupport [Nonempty V] (y₀ : Simplex V) :
    ∃ z : ℕ+ → Simplex V, (∀ N : ℕ+, z N ∈ crowdSupport V N) ∧ Tendsto z atTop (𝓝 y₀) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let rest : Finset V := Finset.univ.erase v₀
  let count (N : ℕ+) (i : V) : ℕ :=
    if i = v₀ then (N : ℕ) - ∑ j ∈ rest, ⌊(N : ℝ) * y₀.1 j⌋₊ else ⌊(N : ℝ) * y₀.1 i⌋₊
  have hsum_le (N : ℕ+) : ∑ j ∈ rest, ⌊(N : ℝ) * y₀.1 j⌋₊ ≤ (N : ℕ) := by
    have hr : (∑ j ∈ rest, (⌊(N : ℝ) * y₀.1 j⌋₊ : ℝ)) ≤ (N : ℝ) := by
      calc ∑ j ∈ rest, (⌊(N : ℝ) * y₀.1 j⌋₊ : ℝ)
          ≤ ∑ j ∈ rest, (N : ℝ) * y₀.1 j :=
            Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (y₀.2.1 j))
        _ = (N : ℝ) * ∑ j ∈ rest, y₀.1 j := (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ) * ∑ j : V, y₀.1 j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v₀ Finset.univ)
                fun i _ _ ↦ y₀.2.1 i)
              (Nat.cast_nonneg _)
        _ = (N : ℝ) := by rw [y₀.2.2, mul_one]
    exact_mod_cast hr
  let cfg (N : ℕ+) : CrowdConfig V N :=
    ⟨count N, by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      have h0 : count N v₀ = (N : ℕ) - ∑ j ∈ rest, ⌊(N : ℝ) * y₀.1 j⌋₊ := by simp [count]
      have hrest : ∑ j ∈ rest, count N j = ∑ j ∈ rest, ⌊(N : ℝ) * y₀.1 j⌋₊ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [count, Finset.ne_of_mem_erase hj]
      rw [h0, hrest, Nat.sub_add_cancel (hsum_le N)]⟩
  refine ⟨fun N ↦ scaleConfig V N (cfg N), fun N ↦ ⟨cfg N, rfl⟩, ?_⟩
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro i
  have hrest_tend : ∀ j ∈ rest,
      Tendsto (fun N : ℕ+ ↦ (scaleConfig V N (cfg N)).1 j) atTop (𝓝 (y₀.1 j)) := by
    intro j hj
    have hj_ne : j ≠ v₀ := Finset.ne_of_mem_erase hj
    have heq : (fun N : ℕ+ ↦ (scaleConfig V N (cfg N)).1 j) =
        fun N : ℕ+ ↦ (⌊(N : ℝ) * y₀.1 j⌋₊ : ℝ) / (N : ℝ) := by
      ext N
      simp only [scaleConfig_apply, cfg, count, hj_ne, ↓reduceIte]
    rw [heq]
    have hlow : Tendsto (fun N : ℕ+ ↦ (N : ℝ) * y₀.1 j / (N : ℝ) - 1 / (N : ℝ))
        atTop (𝓝 (y₀.1 j)) := by
      have h1 : Tendsto (fun N : ℕ+ ↦ (N : ℝ) * y₀.1 j / (N : ℝ)) atTop (𝓝 (y₀.1 j)) := by
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
        field_simp [hN]
      have h2 : Tendsto (fun N : ℕ+ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
      simpa using h1.sub h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro N
      dsimp only
      have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
      have hlt := Nat.lt_floor_add_one ((N : ℝ) * y₀.1 j)
      rw [← sub_div, div_le_div_iff_of_pos_right hN]
      linarith
    · intro N
      dsimp only
      have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
      rw [div_le_iff₀ hN]
      exact (Nat.floor_le (mul_nonneg hN.le (y₀.2.1 j))).trans_eq (mul_comm _ _)
  by_cases hi : i = v₀
  · rw [hi]
    have hsum_eq : ∀ N : ℕ+, (scaleConfig V N (cfg N)).1 v₀ =
        1 - ∑ j ∈ rest, (scaleConfig V N (cfg N)).1 j := by
      intro N
      have htot := (scaleConfig V N (cfg N)).2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at htot
      linarith
    simp_rw [hsum_eq]
    have hy₀_eq : y₀.1 v₀ = 1 - ∑ j ∈ rest, y₀.1 j := by
      have htot := y₀.2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at htot
      linarith
    rw [hy₀_eq]
    exact tendsto_const_nhds.sub (tendsto_finsetSum rest fun j hj ↦ hrest_tend j hj)
  · exact hrest_tend i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

end SimplexAndConfigs

/-! ### 2. City graph routing matrix `Q` and stationary law `θ` -/

section RoutingGraph

variable {V : Type*} [Fintype V]

/-- Every vertex of a connected graph on at least two vertices has strictly positive degree. -/
theorem degree_pos_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i : V) : 0 < G.degree i := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨w⟩ := hG.preconnected i j
  cases w with
  | nil => exact (hj rfl).elim
  | @cons _ u _ hadj _ =>
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset i u).mpr hadj⟩

/-- Sum of degrees over a connected graph on at least two vertices is strictly positive. -/
theorem sum_degree_pos_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : 0 < ∑ j : V, (G.degree j : ℝ) := by
  obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
  exact Finset.sum_pos' (fun j _ ↦ Nat.cast_nonneg _)
    ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (degree_pos_of_connected hG v₀)⟩

/-- Markov routing matrix `Q_{i, j} = 1 / d(i)` for adjacent vertices and `0` otherwise. -/
noncomputable def routingMatrix (G : SimpleGraph V) (i j : V) : ℝ :=
  by classical exact if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0

/-- Explicit formula for `routingMatrix G i j` given decidable adjacency. -/
theorem routingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    routingMatrix G i j = if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0 := by
  classical
  dsimp only [routingMatrix]
  split_ifs with h
  · simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 3
    ext u
    simp
  · rfl

/-- Entries of `routingMatrix G` are nonnegative. -/
theorem routingMatrix_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ routingMatrix G i j := by
  classical
  dsimp only [routingMatrix]
  split_ifs <;> positivity

/-- Entries of `routingMatrix G` are bounded above by `1`. -/
theorem routingMatrix_le_one (G : SimpleGraph V) (i j : V) : routingMatrix G i j ≤ 1 := by
  classical
  dsimp only [routingMatrix]
  split_ifs with h
  · have hdeg : 1 ≤ G.degree i :=
      Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr h⟩
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hdeg)
  · exact zero_le_one

/-- Diagonal entries of `routingMatrix G` vanish because simple graphs are irreflexive. -/
theorem routingMatrix_diag (G : SimpleGraph V) (i : V) : routingMatrix G i i = 0 := by
  classical
  simp [routingMatrix]

/-- Row sums of `routingMatrix G` equal `1` on any connected graph with at least two vertices. -/
theorem sum_routingMatrix_row [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    ∑ j : V, routingMatrix G i j = 1 := by
  classical
  have hsum : ∑ j : V, routingMatrix G i j =
      ∑ _j ∈ G.neighborFinset i, (G.degree i : ℝ)⁻¹ := by
    have hfilt : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
      ext j
      simp [G.mem_neighborFinset]
    calc ∑ j : V, routingMatrix G i j
        = ∑ j : V, (if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0) :=
            Finset.sum_congr rfl fun j _ ↦ routingMatrix_apply G i j
      _ = ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j), (G.degree i : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
      _ = ∑ _j ∈ G.neighborFinset i, (G.degree i : ℝ)⁻¹ := by rw [hfilt]
  rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hdeg : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (degree_pos_of_connected hG i).ne'
  exact mul_inv_cancel₀ hdeg

/-- Degree stationary distribution $\theta_i = d(i) / \sum_j d(j)$ of `routingMatrix G`. -/
noncomputable def routingStatDist (G : SimpleGraph V) (i : V) : ℝ :=
  by classical exact (G.degree i : ℝ) / ∑ j : V, (G.degree j : ℝ)

/-- Explicit formula for `routingStatDist G i` given decidable adjacency. -/
theorem routingStatDist_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    routingStatDist G i = (G.degree i : ℝ) / ∑ j : V, (G.degree j : ℝ) := by
  classical
  dsimp only [routingStatDist]
  simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  · congr 2
    ext u
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    ext u
    simp

/-- On a connected graph with at least two vertices, `routingStatDist G i` is strictly positive. -/
theorem routingStatDist_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    0 < routingStatDist G i := by
  classical
  dsimp only [routingStatDist]
  exact div_pos (Nat.cast_pos.mpr (degree_pos_of_connected hG i)) (sum_degree_pos_of_connected hG)

/-- Total mass of `routingStatDist G` equals `1` on any connected graph with at least two
vertices. -/
theorem sum_routingStatDist [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∑ i : V, routingStatDist G i = 1 := by
  classical
  have hpos := sum_degree_pos_of_connected hG
  have heq : (∑ i : V, routingStatDist G i) =
      (∑ i : V, (G.degree i : ℝ)) / ∑ j : V, (G.degree j : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  rw [heq, div_self hpos.ne']

/-- Detailed balance $\theta_i Q_{i, j} = \theta_j Q_{j, i}$ of the random-walk routing matrix. -/
theorem routingStatDist_mul_routingMatrix_comm [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (i j : V) :
    routingStatDist G i * routingMatrix G i j = routingStatDist G j * routingMatrix G j i := by
  classical
  by_cases hadj : G.Adj i j
  · have hadj' : G.Adj j i := hadj.symm
    have hdi : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (degree_pos_of_connected hG i).ne'
    have hdj : (G.degree j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (degree_pos_of_connected hG j).ne'
    have hri : routingMatrix G i j = (G.degree i : ℝ)⁻¹ := by
      rw [routingMatrix_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hadj).elim)]
    have hrj : routingMatrix G j i = (G.degree j : ℝ)⁻¹ := by
      rw [routingMatrix_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hadj').elim)]
    have hsi : routingStatDist G i = (G.degree i : ℝ) / ∑ k : V, (G.degree k : ℝ) := rfl
    have hsj : routingStatDist G j = (G.degree j : ℝ) / ∑ k : V, (G.degree k : ℝ) := rfl
    rw [hsi, hsj, hri, hrj]
    field_simp [hdi, hdj]
  · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
    have hri : routingMatrix G i j = 0 := by
      rw [routingMatrix_apply, ite_eq_right_iff.mpr (fun hy ↦ (hadj hy).elim)]
    have hrj : routingMatrix G j i = 0 := by
      rw [routingMatrix_apply, ite_eq_right_iff.mpr (fun hy ↦ (hadj' hy).elim)]
    rw [hri, hrj, mul_zero, mul_zero]

/-- Stationarity $\theta Q = \theta$ of `routingStatDist`. -/
theorem routingStatDist_vecMul_routingMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    routingStatDist G ᵥ* routingMatrix G = routingStatDist G := by
  ext j
  simp only [Matrix.vecMul, dotProduct]
  simp_rw [routingStatDist_mul_routingMatrix_comm hG _ j, ← Finset.mul_sum,
    sum_routingMatrix_row hG j, mul_one]

end RoutingGraph

/-! ### 3. Departure rate and unnormalized product-form stationary weights -/

section StatFactor

variable {V : Type*} [Fintype V]

/-- State-dependent per-person departure rate $\mu^N(k) = (1 - c)^{k - 1}$. -/
@[expose] def crowdDepRate (c : ℝ) (k : ℕ) : ℝ :=
  (1 - c) ^ (k - 1)

@[simp]
theorem crowdDepRate_apply (c : ℝ) (k : ℕ) : crowdDepRate c k = (1 - c) ^ (k - 1) := rfl

/-- When `c < 1`, the departure rate `crowdDepRate c k` is strictly positive. -/
theorem crowdDepRate_pos {c : ℝ} (hc : c < 1) (k : ℕ) : 0 < crowdDepRate c k :=
  pow_pos (sub_pos.mpr hc) _

/-- When `c ≤ 1`, the departure rate `crowdDepRate c k` is nonnegative. -/
theorem crowdDepRate_nonneg {c : ℝ} (hc : c ≤ 1) (k : ℕ) : 0 ≤ crowdDepRate c k :=
  pow_nonneg (sub_nonneg.mpr hc) _

/-- When `0 ≤ c ≤ 1`, the departure rate `crowdDepRate c k` is at most `1`. -/
theorem crowdDepRate_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    crowdDepRate c k ≤ 1 :=
  pow_le_one₀ (sub_nonneg.mpr hc1) (by linarith)

/-- Single-station product-form factor
$f_i^N(n) = \frac{\theta_i^n}{n! \prod_{m=1}^n \mu^N(m)}$. -/
noncomputable def crowdStatFactor (G : SimpleGraph V) (c : ℝ) (i : V) (n : ℕ) : ℝ :=
  routingStatDist G i ^ n / ((n.factorial : ℝ) * ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m)

/-- Unfolding formula for `crowdStatFactor`. -/
theorem crowdStatFactor_apply (G : SimpleGraph V) (c : ℝ) (i : V) (n : ℕ) :
    crowdStatFactor G c i n =
      routingStatDist G i ^ n / ((n.factorial : ℝ) * ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m) := by
  rfl

/-- Strict positivity of `crowdStatFactor` for `c < 1` on a connected nontrivial graph. -/
theorem crowdStatFactor_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (i : V) (n : ℕ) : 0 < crowdStatFactor G c i n := by
  have hnum : 0 < routingStatDist G i ^ n := pow_pos (routingStatDist_pos hG i) n
  have hprod : 0 < ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m :=
    Finset.prod_pos fun m _ ↦ crowdDepRate_pos hc m
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact div_pos hnum (mul_pos hfac hprod)

/-- Single-station birth-death recursion
$f_i^N(n + 1) (n + 1) \mu^N(n + 1) = f_i^N(n) \theta_i$ when $c < 1$. -/
theorem crowdStatFactor_succ_mul (G : SimpleGraph V) {c : ℝ} (hc : c < 1) (i : V) (n : ℕ) :
    crowdStatFactor G c i (n + 1) * ((n + 1 : ℝ) * crowdDepRate c (n + 1)) =
      crowdStatFactor G c i n * routingStatDist G i := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  have hprod_pos : 0 < ∏ m ∈ Finset.Icc 1 n, crowdDepRate c m :=
    Finset.prod_pos fun m _ ↦ crowdDepRate_pos hc m
  have hdep_pos : 0 < crowdDepRate c (n + 1) := crowdDepRate_pos hc (n + 1)
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  dsimp only [crowdStatFactor]
  rw [hIcc, Finset.prod_insert hnot, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp [hprod_pos.ne', hdep_pos.ne', hfac_pos.ne', hn1_pos.ne']

/-- Unnormalized product-form weight $\prod_{i \in V} f_i^N(n_i)$ on `CrowdConfig V N`. -/
noncomputable def crowdStatWeight (G : SimpleGraph V) (c : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) : ℝ :=
  ∏ i : V, crowdStatFactor G c i (n.1 i)

/-- Unfolding formula for `crowdStatWeight`. -/
theorem crowdStatWeight_apply (G : SimpleGraph V) (c : ℝ) (N : ℕ+) (n : CrowdConfig V N) :
    crowdStatWeight G c N n = ∏ i : V, crowdStatFactor G c i (n.1 i) := by
  rfl

/-- Strict positivity of `crowdStatWeight` for `c < 1` on a connected nontrivial graph. -/
theorem crowdStatWeight_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : ℝ} (hc : c < 1) (N : ℕ+) (n : CrowdConfig V N) :
    0 < crowdStatWeight G c N n :=
  Finset.prod_pos fun i _ ↦ crowdStatFactor_pos hG hc i (n.1 i)

end StatFactor

end Papers.arxiv_1009_5021
