module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Ocan Sankur, Warren Schudy,
   "Online Correlation Clustering", arXiv:1001.0920, https://arxiv.org/abs/1001.0920. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0920.DenseLemmas
public import Papers.arxiv_1001_0920.Greedy
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Performance Guarantees for `Dense` and `Overall` (`arXiv:1001.0920`, Sections 3.2–3.3)

This module completes the formalization of Section 3 of Mathieu–Sankur–Schudy (`arXiv:1001.0920`,
`main.tex:215-250`, `382-443`):

- `lemma_cost_F` (`lemma:cost_F`, `main.tex:382-408`): telescoping cost bound for the forest
  clustering `ℱ = ℱ_0`.
- `theorem_dense` (`theorem:dense`, `main.tex:215-225`, `412-443`): for every `n : ℕ` and every
  dense instance with `optProfit G ≥ (1 - α / 2) * n.choose 2`, `denseAlg α τ approx` achieves
  profit at least `(1 / 2 + η) * optProfit G`.
- `overallAlg` (`overallalgorithm`, `main.tex:242-250`): randomized online algorithm running
  `denseAlg α τ approx` with probability `p` and `greedyAlg` with probability `1 - p`.
- `corollary_overall_comp_ratio` (`corollary:overall_comp_ratio`, `main.tex:229-233`): competitive
  ratio `1 / 2 + (α * η / 2) / (1 + 2 * η * (1 - α / 2))` at `p = α / (2 + 2 * η * (2 - α))`.
- `corollary_overallalgorithm` (`corollary:overallalgorithm`, `main.tex:235-240`): concrete numeric
  instantiation `α = 10⁻¹²`, `τ = 1.0946`, `η = 0.0555`, `p = 4.5 × 10⁻¹³`, giving competitive
  ratio at least `1 / 2 + 2 × 10⁻¹⁴`.
-/

namespace Papers.arxiv_1001_0920

public section

/-! ### Helper: Telescoping Sum and Binomial Identity -/

/-- Reverse telescoping identity: `f 0 = f m + ∑ k ∈ Finset.range m, (f k - f (k + 1))`. -/
private theorem telescoping_range (f : ℕ → ℝ) (m : ℕ) :
    f 0 = f m + ∑ k ∈ Finset.range m, (f k - f (k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith

/-- Exact real formula for `n.choose 2` when `1 ≤ n`: `(n.choose 2 : ℝ) = n * (n - 1) / 2`. -/
private theorem choose_two_eq_real {n : ℕ} (hn : 1 ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hreal : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  rw [Nat.cast_sub hn, Nat.cast_one] at hreal
  linarith

/-! ### Lemma `lemma:cost_F` (`main.tex:382-408`) -/

/-- **Lemma `lemma:cost_F`** (`main.tex:382-408`):
For `0 < α < 1` and `1 < τ`, the cost of the forest clustering `ℱ = ℱ_0` on the prefix graph of
size `t_K` satisfies
`cost(ℱ) ≤ ((2√3 + 9/2)ε + ε / (1 - ε) + ε^4 / 2) * ((2τ - 1) / (τ - 1)) * t_K^2`. -/
public theorem lemma_cost_F {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 < τ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (hK : 0 < (updateTimes α τ approx G).length) :
    let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
    let htK : tK ≤ n :=
      (updateTimes_mem_large α τ approx G
        (List.getElem_mem (n := (updateTimes α τ approx G).length - 1) (by omega))).2.choose
    let ε := epsOfAlpha α
    (cost (prefixGraph G tK htK) (forestClustering α τ approx G hK 0 hK) : ℝ) ≤
      ((2 * Real.sqrt 3 + 9 / 2) * ε + ε / (1 - ε) + ε ^ 4 / 2) *
        ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by
  intro tK htK ε
  let G_tK := prefixGraph G tK htK
  have hε0 : 0 < ε := epsOfAlpha_pos hα0
  have hε1 : ε < 1 := epsOfAlpha_lt_one hα0 hα1
  have hε4 : ε ^ 4 = α := epsOfAlpha_pow_four hα0.le
  -- Telescope f k = cost(G_tK, ℱ_k) from k = 0 to k = K - 1.
  let f : ℕ → ℝ := fun k ↦
    if hk : k < (updateTimes α τ approx G).length then
      (cost G_tK (forestClustering α τ approx G hK k hk) : ℝ)
    else 0
  have hf0 : f 0 = (cost G_tK (forestClustering α τ approx G hK 0 hK) : ℝ) := by
    simp only [f, hK, ↓reduceDIte]
  have hfLast : f ((updateTimes α τ approx G).length - 1) =
      (cost G_tK (hatOptAt α τ approx G
        ((updateTimes α τ approx G).length - 1) (by omega)) : ℝ) := by
    have hlt : (updateTimes α τ approx G).length - 1 < (updateTimes α τ approx G).length := by omega
    simp only [f, hlt, ↓reduceDIte]
    rw [forestClustering_last]
  have htele := telescoping_range f ((updateTimes α τ approx G).length - 1)
  rw [hf0, hfLast] at htele
  -- Bound the base term cost(G_tK, \widehat{OPT}_{K-1}) ≤ (α + ε) * t_K ^ 2 / 2.
  have hbase_hat := cost_hatOptAt_le hα0 hα1 τ approx G ((updateTimes α τ approx G).length - 1)
    (by omega)
  dsimp only at hbase_hat
  have hlargeK := (updateTimes_mem_large α τ approx G
    (List.getElem_mem (n := (updateTimes α τ approx G).length - 1) (by omega))).2.choose_spec
  have hoptK := cost_le_alpha_sq_div_two_of_isLarge hα0.le approx _ hlargeK
  have hbase_le :
      (cost G_tK (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega)) : ℝ) ≤
      (ε / 2 + ε ^ 4 / 2) * (tK : ℝ) ^ 2 := by
    rw [optAt_eq] at hbase_hat
    have h1 : (cost G_tK
        (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega)) : ℝ) ≤
        α * (tK : ℝ) ^ 2 / 2 + ε * (tK : ℝ) ^ 2 / 2 := by linarith
    have h2 : α * (tK : ℝ) ^ 2 / 2 + ε * (tK : ℝ) ^ 2 / 2 =
        (ε / 2 + ε ^ 4 / 2) * (tK : ℝ) ^ 2 := by rw [← hε4]; ring
    exact h1.trans_eq h2
  -- Bound the telescoping sum via lemma_delta_cost and sum_updateTimes_le.
  set C_delta := (4 + 2 * Real.sqrt 3) * ε + ε / (1 - ε)
  have hC_nn : 0 ≤ C_delta := by
    have h1 : 0 ≤ 4 + 2 * Real.sqrt 3 := by positivity
    have h2 : 0 ≤ ε / (1 - ε) := div_nonneg hε0.le (by linarith)
    positivity
  have hstep : ∀ k (hk : k < (updateTimes α τ approx G).length - 1),
      f k - f (k + 1) ≤
        C_delta * ((updateTimes α τ approx G)[k + 1]'(by omega) : ℝ) * (tK : ℝ) := by
    intro k hk
    have hk0 : k < (updateTimes α τ approx G).length := by omega
    have hk1 : k + 1 < (updateTimes α τ approx G).length := by omega
    simp only [f, hk0, hk1, ↓reduceDIte]
    have hd := lemma_delta_cost hα0 hα1 τ approx G hK (i := k + 1) (by omega) hk1
    dsimp only at hd
    exact hd
  have hsum_step : ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1), (f k - f (k + 1)) ≤
      C_delta *
        (∑ i : Fin (updateTimes α τ approx G).length,
          ((updateTimes α τ approx G)[i.val] : ℝ)) * (tK : ℝ) := by
    have h1 : ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1), (f k - f (k + 1)) ≤
        ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1),
          C_delta *
            (if h : k + 1 < (updateTimes α τ approx G).length then
              ((updateTimes α τ approx G)[k + 1]'h : ℝ) else 0) * (tK : ℝ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < (updateTimes α τ approx G).length - 1 := Finset.mem_range.1 hk
      have hk1 : k + 1 < (updateTimes α τ approx G).length := by omega
      simp only [hk1, ↓reduceDIte]
      exact hstep k hk_lt
    have h2 : ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1),
          C_delta *
            (if h : k + 1 < (updateTimes α τ approx G).length then
              ((updateTimes α τ approx G)[k + 1]'h : ℝ) else 0) * (tK : ℝ) =
        C_delta * (∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1),
          if h : k + 1 < (updateTimes α τ approx G).length then
            ((updateTimes α τ approx G)[k + 1]'h : ℝ) else 0) * (tK : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have h3 : (∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1),
          if h : k + 1 < (updateTimes α τ approx G).length then
            ((updateTimes α τ approx G)[k + 1]'h : ℝ) else 0) ≤
        ∑ i : Fin (updateTimes α τ approx G).length, ((updateTimes α τ approx G)[i.val] : ℝ) := by
      let g : Fin (updateTimes α τ approx G).length → ℝ :=
        fun i ↦ ((updateTimes α τ approx G)[i.val] : ℝ)
      let S : Finset (Fin (updateTimes α τ approx G).length) :=
        Finset.univ.filter fun i ↦ 0 < i.val
      have heq_S : (∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1),
            if h : k + 1 < (updateTimes α τ approx G).length then
              ((updateTimes α τ approx G)[k + 1]'h : ℝ) else 0) = ∑ i ∈ S, g i := by
        refine Finset.sum_bij
          (fun k hk ↦ ⟨k + 1, by have := Finset.mem_range.1 hk; omega⟩) ?_ ?_ ?_ ?_
        · intro k _; simp [S]
        · intro k₁ _ k₂ _ hEq; simp only [Fin.ext_iff] at hEq; omega
        · intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨i.val - 1, Finset.mem_range.2 (by have := i.isLt; omega),
            Fin.ext (show i.val - 1 + 1 = i.val by omega)⟩
        · intro k hk
          have hk1 : k + 1 < (updateTimes α τ approx G).length := by
            have := Finset.mem_range.1 hk; omega
          simp only [hk1, ↓reduceDIte, g]
      rw [heq_S]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
        Nat.cast_nonneg _
    calc ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1), (f k - f (k + 1))
        ≤ C_delta * (∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1),
            if h : k + 1 < (updateTimes α τ approx G).length then
              ((updateTimes α τ approx G)[k + 1]'h : ℝ) else 0) * (tK : ℝ) := h1.trans_eq h2
      _ ≤ C_delta * (∑ i : Fin (updateTimes α τ approx G).length,
            ((updateTimes α τ approx G)[i.val] : ℝ)) * (tK : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC_nn) (Nat.cast_nonneg _)
  have hsum_t := sum_updateTimes_le hτ approx G hK
  dsimp only at hsum_t
  have htau_ge_one : (1 : ℝ) ≤ (2 * τ - 1) / (τ - 1) := by
    rw [one_le_div (by linarith : (0 : ℝ) < τ - 1)]
    linarith
  have hbase_scaled : (ε / 2 + ε ^ 4 / 2) * (tK : ℝ) ^ 2 ≤
      (ε / 2 + ε ^ 4 / 2) * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by
    calc (ε / 2 + ε ^ 4 / 2) * (tK : ℝ) ^ 2
        = (ε / 2 + ε ^ 4 / 2) * 1 * (tK : ℝ) ^ 2 := by ring
      _ ≤ (ε / 2 + ε ^ 4 / 2) * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by
          have : (ε / 2 + ε ^ 4 / 2) * 1 ≤ (ε / 2 + ε ^ 4 / 2) * ((2 * τ - 1) / (τ - 1)) :=
            mul_le_mul_of_nonneg_left htau_ge_one (by positivity)
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hstep_scaled :
      ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1), (f k - f (k + 1)) ≤
      C_delta * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.range ((updateTimes α τ approx G).length - 1), (f k - f (k + 1))
        ≤ C_delta * (∑ i : Fin (updateTimes α τ approx G).length,
            ((updateTimes α τ approx G)[i.val] : ℝ)) * (tK : ℝ) := hsum_step
      _ ≤ C_delta * (((2 * τ - 1) / (τ - 1)) * (tK : ℝ)) * (tK : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_t hC_nn) (Nat.cast_nonneg _)
      _ = C_delta * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by ring
  have hcomb : ((2 * Real.sqrt 3 + 9 / 2) * ε + ε / (1 - ε) + ε ^ 4 / 2) *
      ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 =
      (ε / 2 + ε ^ 4 / 2) * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 +
      C_delta * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by
    dsimp only [C_delta]; ring
  linarith

/-! ### Exact Zero-Cost Recovery when `t_K = n < 1 / ε` -/

/-- When `cost G C = 0`, any two distinct vertices share a cluster in `C` iff they are adjacent
in `G`. -/
private theorem part_eq_iff_adj_of_cost_zero {m : ℕ} {G : SimpleGraph (Fin m)} {C : Clustering m}
    (h0 : cost G C = 0) {u v : Fin m} (hne : u ≠ v) :
    C.part u = C.part v ↔ G.Adj u v := by
  classical
  rw [cost_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hndis : ¬ disagrees G C u v := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h0 (x := (u, v)) (mem_orderedPairs.2 hlt)
    · exact fun h ↦ h0 (x := (v, u)) (mem_orderedPairs.2 hgt) ((disagrees_comm G C u v).1 h)
  rw [disagrees_iff] at hndis
  tauto

/-- When `t_K = n < 1 / ε`, every `OPT'_k` has zero cost, equals `\widehat{OPT}_k`, and refines
monotonically across update times so `cost(Dense) = 0`. -/
private theorem cost_denseAlg_zero_of_lt_inv_eps {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (hK : 0 < (updateTimes α τ approx G).length)
    (htK_eq : (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega) = n)
    (hn_lt : (n : ℝ) < 1 / epsOfAlpha α) :
    cost G ((denseAlg α τ approx).run n G) = 0 := by
  set ε := epsOfAlpha α
  have hε0 : 0 < ε := epsOfAlpha_pos hα0
  have hε1 : ε < 1 := epsOfAlpha_lt_one hα0 hα1
  have hε4 : ε ^ 4 = α := epsOfAlpha_pow_four hα0.le
  -- Every update time t_k satisfies t_k ≤ n < 1 / ε, hence cost(OPT'_k) = 0 and \widehat{OPT}_k =
  -- OPT'_k.
  have htk_le_n : ∀ (k : ℕ) (hk : k < (updateTimes α τ approx G).length),
      (updateTimes α τ approx G)[k]'hk ≤ n := fun k hk ↦
    (updateTimes_mem_large α τ approx G (List.getElem_mem hk)).2.choose
  have htk_lt : ∀ (k : ℕ) (hk : k < (updateTimes α τ approx G).length),
      ((updateTimes α τ approx G)[k]'hk : ℝ) < 1 / ε := fun k hk ↦
    lt_of_le_of_lt (Nat.cast_le.2 (htk_le_n k hk)) hn_lt
  have hcost_opt_zero : ∀ (k : ℕ) (hk : k < (updateTimes α τ approx G).length),
      cost (prefixGraph G ((updateTimes α τ approx G)[k]'hk) (htk_le_n k hk))
        (optAt α τ approx G k hk) = 0 := by
    intro k hk
    have hlarge := (updateTimes_mem_large α τ approx G (List.getElem_mem hk)).2.choose_spec
    have hle := cost_le_alpha_sq_div_two_of_isLarge hα0.le approx _ hlarge
    rw [optAt_eq]
    have hsq_lt : ((updateTimes α τ approx G)[k]'hk : ℝ) ^ 2 < (1 / ε) ^ 2 :=
      pow_lt_pow_left₀ (htk_lt k hk) (Nat.cast_nonneg _) (by norm_num)
    have hlt1 : (cost (prefixGraph G ((updateTimes α τ approx G)[k]'hk) (htk_le_n k hk))
        (approx.run ((updateTimes α τ approx G)[k]'hk)
          (prefixGraph G ((updateTimes α τ approx G)[k]'hk) (htk_le_n k hk))) : ℝ) < 1 := by
      calc (cost _ _ : ℝ) ≤ α * ((updateTimes α τ approx G)[k]'hk : ℝ) ^ 2 / 2 := hle
        _ < α * (1 / ε) ^ 2 / 2 := by nlinarith
        _ = ε ^ 2 / 2 := by rw [← hε4]; field_simp [hε0.ne']
        _ < 1 := by nlinarith
    exact Nat.lt_one_iff.1 (by exact_mod_cast hlt1)
  have hhat_eq : ∀ (k : ℕ) (hk : k < (updateTimes α τ approx G).length),
      hatOptAt α τ approx G k hk = optAt α τ approx G k hk := fun k hk ↦
    hatOptAt_eq_optAt_of_lt_inv_eps hα0 hα1 τ approx G k hk (htk_lt k hk)
  -- For every k + 1 < K and vertex x < ts[k], its cluster at k is a subset of (hence
  -- half-contained in) its cluster at k + 1.
  have hpar_step : ∀ (k : ℕ) (hk1 : k + 1 < (updateTimes α τ approx G).length) (x : ℕ)
      (hx : x < (updateTimes α τ approx G)[k]'(Nat.lt_of_succ_lt hk1)),
      let hx1 : x < (updateTimes α τ approx G)[k + 1]'hk1 :=
        lt_trans hx (updateTimes_getElem_lt α τ approx G (Nat.lt_of_succ_lt hk1) hk1 (by omega))
      forestParent α τ approx G k
        (toNatSet ((hatOptAt α τ approx G k (Nat.lt_of_succ_lt hk1)).part ⟨x, hx⟩)) =
      some (k + 1, toNatSet ((hatOptAt α τ approx G (k + 1) hk1).part ⟨x, hx1⟩)) := by
    intro k hk1 x hx hx1
    set hk := Nat.lt_of_succ_lt hk1
    rw [forestParent_eq_some_iff]
    refine ⟨hk1, rfl, (toNatSet_mem_natParts _ _).2 ((hatOptAt _ _ _ _ _ _).part_mem.2
      (Finset.mem_univ _)), ?_⟩
    set A := toNatSet ((hatOptAt α τ approx G k hk).part ⟨x, hx⟩)
    set B := toNatSet ((hatOptAt α τ approx G (k + 1) hk1).part ⟨x, hx1⟩)
    have hsub : A ⊆ B := by
      intro y hy
      rw [mem_toNatSet] at hy
      rcases hy with ⟨u, hu, rfl⟩
      have hpart_k : (optAt α τ approx G k hk).part u = (optAt α τ approx G k hk).part ⟨x, hx⟩ := by
        rw [← hhat_eq k hk]
        exact ((hatOptAt α τ approx G k hk).mem_part_iff_part_eq_part
          (Finset.mem_univ u) (Finset.mem_univ ⟨x, hx⟩)).1 hu
      have hult1 : u.val < (updateTimes α τ approx G)[k + 1]'hk1 :=
        lt_trans u.isLt (updateTimes_getElem_lt α τ approx G hk hk1 (by omega))
      rw [mem_toNatSet]
      refine ⟨⟨u.val, hult1⟩, ?_, rfl⟩
      rw [(hatOptAt α τ approx G (k + 1) hk1).mem_part_iff_part_eq_part
        (Finset.mem_univ _) (Finset.mem_univ _), hhat_eq (k + 1) hk1]
      by_cases hux : u.val = x
      · congr 1; exact Fin.ext hux
      · have hne_k : u ≠ ⟨x, hx⟩ := fun h ↦ hux (congrArg Fin.val h)
        have hne_1 : (⟨u.val, hult1⟩ : Fin ((updateTimes α τ approx G)[k + 1]'hk1)) ≠ ⟨x, hx1⟩ :=
          fun h ↦ hux (congrArg Fin.val h)
        have hadj_k := (part_eq_iff_adj_of_cost_zero (hcost_opt_zero k hk) hne_k).1 hpart_k
        rw [prefixGraph_adj] at hadj_k
        have hadj_1 : (prefixGraph G ((updateTimes α τ approx G)[k + 1]'hk1)
            (htk_le_n (k + 1) hk1)).Adj ⟨u.val, hult1⟩ ⟨x, hx1⟩ := by
          rw [prefixGraph_adj]; exact hadj_k
        exact (part_eq_iff_adj_of_cost_zero (hcost_opt_zero (k + 1) hk1) hne_1).2 hadj_1
    have hne : A.Nonempty := ⟨x, (val_mem_toNatSet _ ⟨x, hx⟩).2
      ((hatOptAt α τ approx G k hk).mem_part_self.2 (Finset.mem_univ _))⟩
    rw [isHalfContained_iff, Finset.inter_eq_left.2 hsub]
    have hpos : 0 < A.card := Finset.card_pos.2 hne
    omega
  -- By reverse induction on k, every node's forestRoot reaches (K - 1, top cluster).
  have hroot_all : ∀ (d k : ℕ) (hk : k < (updateTimes α τ approx G).length),
      (updateTimes α τ approx G).length - 1 - k = d →
      ∀ (x : ℕ) (hx : x < (updateTimes α τ approx G)[k]'hk),
        let hxK :
            x < (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega) := by
            by_cases hEq : k = (updateTimes α τ approx G).length - 1
            · subst hEq; exact hx
            · exact lt_trans hx (updateTimes_getElem_lt α τ approx G hk (by omega) (by omega))
        forestRoot α τ approx G k (toNatSet ((hatOptAt α τ approx G k hk).part ⟨x, hx⟩)) =
          ((updateTimes α τ approx G).length - 1,
            toNatSet ((hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1)
              (by omega)).part ⟨x, hxK⟩)) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd x hx hxK
      have hk_eq : k = (updateTimes α τ approx G).length - 1 := by omega
      subst hk_eq
      exact forestRoot_top α τ approx G _
    | succ d' ih =>
      intro k hk hd x hx hxK
      have hk1 : k + 1 < (updateTimes α τ approx G).length := by omega
      have hx1 : x < (updateTimes α τ approx G)[k + 1]'hk1 :=
        lt_trans hx (updateTimes_getElem_lt α τ approx G hk hk1 (by omega))
      rw [forestRoot_eq_of_parent α τ approx G (hpar_step k hk1 x hx)]
      exact ih (k + 1) hk1 (by omega) x hx1
  -- Hence forestClustering 0 = hatOptAt (K - 1) = optAt (K - 1), which has cost 0!
  have hF_eq : forestClustering α τ approx G hK 0 hK =
      optAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega) := by
    rw [← hhat_eq ((updateTimes α τ approx G).length - 1) (by omega),
      ← forestClustering_last α τ approx G hK]
    apply Finpartition.ext; ext A
    have hpart_eq :
        ∀ u : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)),
          (forestClustering α τ approx G hK 0 hK).part u =
          (forestClustering α τ approx G hK ((updateTimes α τ approx G).length - 1)
            (by omega)).part u := by
      intro u
      ext v
      rw [(forestClustering α τ approx G hK 0 hK).mem_part_iff_part_eq_part
            (Finset.mem_univ v) (Finset.mem_univ u),
          (forestClustering α τ approx G hK ((updateTimes α τ approx G).length - 1)
            (by omega)).mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
          part_forestClustering_eq_iff, part_forestClustering_eq_iff]
      have htree_top :
          ∀ w : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)),
            treeRootOf α τ approx G hK 0 hK w =
              treeRootOf α τ approx G hK ((updateTimes α τ approx G).length - 1) (by omega) w := by
        intro w
        obtain ⟨hk, _, hlt, _⟩ := levelOf_spec hK w.isLt
        rw [treeRootOf_eq_of_level α τ approx G hK hK w hk hlt rfl,
          hroot_all ((updateTimes α τ approx G).length - 1 - levelOf (updateTimes α τ approx G) 0
            w.val) (levelOf (updateTimes α τ approx G) 0 w.val) hk rfl w.val hlt,
          treeRootOf_of_lt α τ approx G hK (by omega) w w.isLt, forestRoot_top]
      rw [htree_top v, htree_top u]
    constructor
    · intro hA
      obtain ⟨u, hu⟩ := (forestClustering α τ approx G hK 0 hK).nonempty_of_mem_parts hA
      rw [← (forestClustering α τ approx G hK 0 hK).part_eq_of_mem hA hu, hpart_eq]
      exact (forestClustering α τ approx G hK ((updateTimes α τ approx G).length - 1)
        (by omega)).part_mem.2 (Finset.mem_univ u)
    · intro hA
      obtain ⟨u, hu⟩ := (forestClustering α τ approx G hK
        ((updateTimes α τ approx G).length - 1) (by omega)).nonempty_of_mem_parts hA
      rw [← (forestClustering α τ approx G hK
        ((updateTimes α τ approx G).length - 1) (by omega)).part_eq_of_mem hA hu, ← hpart_eq]
      exact (forestClustering α τ approx G hK 0 hK).part_mem.2 (Finset.mem_univ u)
  have hbound := cost_denseAlg_le_forest α τ approx G hK
  dsimp only at hbound
  rw [hF_eq, hcost_opt_zero ((updateTimes α τ approx G).length - 1) (by omega), htK_eq] at hbound
  simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero] at hbound
  exact Nat.eq_zero_of_le_zero hbound

/-! ### Theorem `theorem:dense` (`main.tex:215-225`, `412-443`) -/

/-- **Theorem `theorem:dense`** (`main.tex:215-225`, `412-443`):
Let `α ∈ (0, 1)`, `τ > 1`, and `η ∈ (0, 1 / 2)` satisfy Equation (2.1) (`eqn:constants_condition`):
`η ≤ 3/2 - τ^2 - ((2√3 + 9/2)α^{1/4} + α^{1/4} / (1 - α^{1/4}) + α/2) * (2(2τ - 1) / (τ - 1))`.
Then for every `n : ℕ` and every graph `G : SimpleGraph (Fin n)` with
`optProfit G ≥ (1 - α / 2) * n.choose 2`, Algorithm `Dense_{α, τ}` achieves profit at least
`(1 / 2 + η) * optProfit G`. -/
public theorem theorem_dense {α τ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 < τ)
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hcond : η ≤ 3 / 2 - τ ^ 2 -
      ((2 * Real.sqrt 3 + 9 / 2) * epsOfAlpha α +
        epsOfAlpha α / (1 - epsOfAlpha α) + α / 2) * (2 * (2 * τ - 1) / (τ - 1)))
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (hopt : (1 - α / 2) * ((n.choose 2 : ℕ) : ℝ) ≤ (optProfit G : ℝ)) :
    (1 / 2 + η) * (optProfit G : ℝ) ≤ (profit G ((denseAlg α τ approx).run n G) : ℝ) := by
  -- Small graphs n ≤ 1 have optProfit = 0.
  by_cases hn2 : n < 2
  · have hch0 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt hn2
    have hopt0 : optProfit G = 0 := Nat.eq_zero_of_le_zero (hch0 ▸ optProfit_le_choose_two G)
    rw [hopt0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  have hn_ge2 : 2 ≤ n := not_lt.1 hn2
  have hn1 : 1 ≤ n := by omega
  set ε := epsOfAlpha α
  have hε0 : 0 < ε := epsOfAlpha_pos hα0
  have hε1 : ε < 1 := epsOfAlpha_lt_one hα0 hα1
  have hε4 : ε ^ 4 = α := epsOfAlpha_pow_four hα0.le
  -- Enough to prove cost(Dense) ≤ (1/2 - η) * n.choose 2.
  suffices hcost_le :
      (cost G ((denseAlg α τ approx).run n G) : ℝ) ≤
        (1 / 2 - η) * ((n.choose 2 : ℕ) : ℝ) by
    have hadd : (cost G ((denseAlg α τ approx).run n G) : ℝ) +
        (profit G ((denseAlg α τ approx).run n G) : ℝ) = ((n.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast cost_add_profit G ((denseAlg α τ approx).run n G)
    have hopt_le : (optProfit G : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast optProfit_le_choose_two G
    nlinarith only [hcost_le, hadd, hopt_le, hη0]
  have hlarge : isLarge α approx G := isLarge_of_optProfit_ge hα0 hα1 approx G hopt
  have hK : 0 < (updateTimes α τ approx G).length := updateTimes_length_pos α τ approx G hn1
  let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
  have htK : tK ≤ n :=
    (updateTimes_mem_large α τ approx G
      (List.getElem_mem (n := (updateTimes α τ approx G).length - 1) (by omega))).2.choose
  have hlt_tau : (n : ℝ) < τ * (tK : ℝ) := lt_tau_mul_lastUpdateTime hτ approx G hn1 hlarge
  have hdense_le_nat := cost_denseAlg_le_forest α τ approx G hK
  dsimp only at hdense_le_nat
  have hF_le := lemma_cost_F hα0 hα1 hτ approx G hK
  dsimp only at hF_le
  set O_eps := (2 * Real.sqrt 3 + 9 / 2) * ε + ε / (1 - ε) + α / 2
  have hF_le' : (cost (prefixGraph G tK htK) (forestClustering α τ approx G hK 0 hK) : ℝ) ≤
      O_eps * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 := by
    change _ ≤ ((2 * Real.sqrt 3 + 9 / 2) * ε + ε / (1 - ε) + ε ^ 4 / 2) *
        ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 at hF_le
    simpa only [O_eps, hε4] using hF_le
  have hdense_le : (cost G ((denseAlg α τ approx).run n G) : ℝ) ≤
      O_eps * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 +
      (((n - tK).choose 2 : ℕ) : ℝ) + (tK : ℝ) * ((n - tK : ℕ) : ℝ) := by
    have hcast : (cost G ((denseAlg α τ approx).run n G) : ℝ) ≤
        (cost (prefixGraph G tK htK) (forestClustering α τ approx G hK 0 hK) : ℝ) +
        (((n - tK).choose 2 : ℕ) : ℝ) + (tK : ℝ) * ((n - tK : ℕ) : ℝ) := by
      exact_mod_cast hdense_le_nat
    linarith only [hcast, hF_le']
  -- Condition (2.1) in rearranged form: O_eps * ((2τ - 1)/(τ - 1)) + (τ^2 - 1)/2 ≤ (1/2 - η)/2.
  have hcond_half :
      O_eps * ((2 * τ - 1) / (τ - 1)) + (τ ^ 2 - 1) / 2 ≤ (1 / 2 - η) / 2 := by
    have hrew : O_eps * (2 * (2 * τ - 1) / (τ - 1)) = 2 * (O_eps * ((2 * τ - 1) / (τ - 1))) := by
      ring
    linarith only [hcond, hrew]
  rcases Nat.eq_or_lt_of_le htK with htK_eq | htK_lt
  · -- Subcase A: t_K = n.
    by_cases hn_small : (n : ℝ) < 1 / ε
    · -- Subcase A1: n < 1 / ε — exact zero-cost recovery!
      have h0 := cost_denseAlg_zero_of_lt_inv_eps hα0 hα1 approx G hK htK_eq hn_small
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (by linarith only [hη1]) (Nat.cast_nonneg _)
    · -- Subcase A2: n ≥ 1 / ε — use (τ^2 - 1) * n ≥ 1/2 - η to absorb the -n/2 in n.choose 2.
      have hn_ge_inv : 1 / ε ≤ (n : ℝ) := not_lt.1 hn_small
      have hcost_n : (cost G ((denseAlg α τ approx).run n G) : ℝ) ≤
          O_eps * ((2 * τ - 1) / (τ - 1)) * (n : ℝ) ^ 2 := by
        rw [htK_eq] at hdense_le
        simpa using hdense_le
      have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hO_ge : (13 / 2) * ε ≤ O_eps := by
        have h1 : 0 ≤ ε / (1 - ε) := div_nonneg hε0.le (by linarith only [hε1])
        dsimp only [O_eps]; nlinarith only [hsqrt3_ge1, hε0, h1, hα0]
      have htau_sub_gt : 26 * ε < τ - 1 := by
        have htau_sq : 1 < τ ^ 2 := by nlinarith only [hτ]
        have h1 : O_eps * (2 * (2 * τ - 1) / (τ - 1)) < 1 / 2 := by
          linarith only [hcond, hη0, htau_sq]
        have h2 : O_eps * (2 * (2 * τ - 1)) < (1 / 2) * (τ - 1) := by
          have hmul := mul_lt_mul_of_pos_right h1 (by linarith only [hτ] : (0 : ℝ) < τ - 1)
          rwa [mul_div_assoc', div_mul_cancel₀ _ (by linarith only [hτ] : τ - 1 ≠ 0)] at hmul
        have h3 : (13 / 2) * ε * 2 < O_eps * (2 * (2 * τ - 1)) := by
          nlinarith only [hO_ge, hε0, hτ]
        linarith only [h2, h3]
      have htau_sq_gt : 52 * ε < τ ^ 2 - 1 := by nlinarith only [hτ, htau_sub_gt, hε0]
      have hprod_ge : 1 / 2 - η ≤ (τ ^ 2 - 1) * (n : ℝ) := by
        have hmul : 52 * ε * (1 / ε) ≤ (τ ^ 2 - 1) * (n : ℝ) :=
          mul_le_mul htau_sq_gt.le hn_ge_inv (by positivity) (by nlinarith only [htau_sq_gt, hε0])
        have h52 : 52 * ε * (1 / ε) = 52 := by field_simp [hε0.ne']
        linarith only [hmul, h52, hη0]
      have hch_eq := choose_two_eq_real hn1
      have hstep1 : O_eps * ((2 * τ - 1) / (τ - 1)) * (n : ℝ) ^ 2 ≤
          ((1 / 2 - η) / 2 - (τ ^ 2 - 1) / 2) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hcond_half]) (sq_nonneg _)
      have hstep2 : ((1 / 2 - η) / 2 - (τ ^ 2 - 1) / 2) * (n : ℝ) ^ 2 ≤
          (1 / 2 - η) * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith only [hprod_ge, hnn]
      rw [hch_eq]
      exact hcost_n.trans (hstep1.trans hstep2)
  · -- Subcase B: t_K ≤ n - 1, so t_K ^ 2 / 2 ≤ n.choose 2 (paper's main case, main.tex:430-438).
    have hdiff_le : ((n - tK : ℕ) : ℝ) ≤ (τ - 1) * (tK : ℝ) := by
      rw [Nat.cast_sub htK]; linarith only [hlt_tau]
    have hch_diff : (((n - tK).choose 2 : ℕ) : ℝ) ≤ (τ - 1) ^ 2 * (tK : ℝ) ^ 2 / 2 := by
      have h1 := choose_two_le_sq_div_two (n - tK)
      have h2 : ((n - tK : ℕ) : ℝ) ^ 2 ≤ ((τ - 1) * (tK : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiff_le 2
      have h3 : ((τ - 1) * (tK : ℝ)) ^ 2 = (τ - 1) ^ 2 * (tK : ℝ) ^ 2 := by ring
      linarith only [h1, h2, h3]
    have hcross : (tK : ℝ) * ((n - tK : ℕ) : ℝ) ≤ (τ - 1) * (tK : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg tK)
      nlinarith only [h1]
    have htK_sq_le_ch : (tK : ℝ) ^ 2 / 2 ≤ ((n.choose 2 : ℕ) : ℝ) := by
      rw [choose_two_eq_real hn1]
      have hle_pred : (tK : ℝ) ≤ (n : ℝ) - 1 := by
        have : tK ≤ n - 1 := by omega
        have hcast : (tK : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub hn1, Nat.cast_one] at hcast
      have hle_n : (tK : ℝ) ≤ (n : ℝ) := by exact_mod_cast htK
      have htK_nn : (0 : ℝ) ≤ (tK : ℝ) := Nat.cast_nonneg tK
      nlinarith only [hle_pred, hle_n, htK_nn]
    have hsum_coeff :
        O_eps * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 +
        (τ - 1) ^ 2 * (tK : ℝ) ^ 2 / 2 + (τ - 1) * (tK : ℝ) ^ 2 =
        (O_eps * ((2 * τ - 1) / (τ - 1)) + (τ ^ 2 - 1) / 2) * (tK : ℝ) ^ 2 := by ring
    calc (cost G ((denseAlg α τ approx).run n G) : ℝ)
        ≤ O_eps * ((2 * τ - 1) / (τ - 1)) * (tK : ℝ) ^ 2 +
          (τ - 1) ^ 2 * (tK : ℝ) ^ 2 / 2 + (τ - 1) * (tK : ℝ) ^ 2 := by
            linarith only [hdense_le, hch_diff, hcross]
      _ = (O_eps * ((2 * τ - 1) / (τ - 1)) + (τ ^ 2 - 1) / 2) * (tK : ℝ) ^ 2 := hsum_coeff
      _ ≤ ((1 / 2 - η) / 2) * (tK : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcond_half (sq_nonneg _)
      _ = (1 / 2 - η) * ((tK : ℝ) ^ 2 / 2) := by ring
      _ ≤ (1 / 2 - η) * ((n.choose 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left htK_sq_le_ch (by linarith only [hη1])

/-! ### Algorithm `overallalgorithm` and Corollaries (`main.tex:229-250`) -/

/-- **Algorithm `overallalgorithm`** (`main.tex:242-250`):
With probability `p`, run `Dense_{α, τ}`; with probability `1 - p`, run `Greedy`. -/
public noncomputable def overallAlg (p α τ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (approx : ApproxOpt α) : RandOnlineAlg where
  Coins := Bool
  dist := PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith : 0 ≤ 1 - p), add_sub_cancel, ENNReal.ofReal_one])
  alg := fun b ↦ if b then denseAlg α τ approx else greedyAlg

/-- Closed-form expected profit of `overallAlg`:
`p * profit(Dense) + (1 - p) * profit(Greedy)`. -/
public theorem expectedProfit_overallAlg (p α τ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) :
    expectedProfit (overallAlg p α τ hp0 hp1 approx) G =
      p * (profit G ((denseAlg α τ approx).run n G) : ℝ) +
      (1 - p) * (profit G (greedyAlg.run n G) : ℝ) := by
  rw [expectedProfit_eq_tsum]
  unfold overallAlg
  dsimp only
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- General competitive-ratio bound for `overallAlg p α τ` for any mixing probability `p ∈ [0, 1]`:
it achieves competitive ratio `min (1 / 2 + p * η) ((1 - p) / (2 - α))`. -/
public theorem overallAlg_comp_ratio_of_prob {p α τ η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 < τ) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hcond : η ≤ 3 / 2 - τ ^ 2 -
      ((2 * Real.sqrt 3 + 9 / 2) * epsOfAlpha α +
        epsOfAlpha α / (1 - epsOfAlpha α) + α / 2) * (2 * (2 * τ - 1) / (τ - 1)))
    (approx : ApproxOpt α) :
    IsCompetitiveMax (overallAlg p α τ hp0 hp1 approx)
      (min (1 / 2 + p * η) ((1 - p) / (2 - α))) := by
  rw [isCompetitiveMax_iff]
  intro n G
  rw [expectedProfit_overallAlg]
  by_cases hdense : (1 - α / 2) * ((n.choose 2 : ℕ) : ℝ) ≤ (optProfit G : ℝ)
  · -- Dense instance: use theorem_dense and thm_greedy_max_bound_lower.
    have hd := theorem_dense hα0 hα1 hτ hη0 hη1 hcond approx G hdense
    have hg := (isDetCompetitiveMax_iff greedyAlg (1 / 2)).1 thm_greedy_max_bound_lower n G
    have hcomb : (1 / 2 + p * η) * (optProfit G : ℝ) ≤
        p * (profit G ((denseAlg α τ approx).run n G) : ℝ) +
        (1 - p) * (profit G (greedyAlg.run n G) : ℝ) := by
      have hp_d := mul_le_mul_of_nonneg_left hd hp0
      have hp_g := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1 - p)
      linarith
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hcomb
  · -- Sparse/moderate instance: Greedy alone achieves ≥ (1 / 2) * E > (1 / (2 - α)) * optProfit.
    have hlt : (optProfit G : ℝ) < (1 - α / 2) * ((n.choose 2 : ℕ) : ℝ) := not_le.1 hdense
    have hg_half := profit_greedy_ge_half_edges G (greedyAlg.run n G)
      (isGreedyClustering_greedyAlg n G)
    have hpos_2ma : (0 : ℝ) < 2 - α := by linarith
    have hg_opt : (1 / (2 - α)) * (optProfit G : ℝ) ≤ (profit G (greedyAlg.run n G) : ℝ) := by
      have hmul : (optProfit G : ℝ) ≤ (2 - α) * (profit G (greedyAlg.run n G) : ℝ) := by
        nlinarith only [hlt, hg_half, hpos_2ma]
      rw [one_div_mul_eq_div, div_le_iff₀ hpos_2ma]
      linarith
    have hd_nn : (0 : ℝ) ≤ p * (profit G ((denseAlg α τ approx).run n G) : ℝ) :=
      mul_nonneg hp0 (Nat.cast_nonneg _)
    have hcomb : ((1 - p) / (2 - α)) * (optProfit G : ℝ) ≤
        p * (profit G ((denseAlg α τ approx).run n G) : ℝ) +
        (1 - p) * (profit G (greedyAlg.run n G) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hg_opt (by linarith : 0 ≤ 1 - p)
      have heq : (1 - p) * ((1 / (2 - α)) * (optProfit G : ℝ)) =
          ((1 - p) / (2 - α)) * (optProfit G : ℝ) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hcomb

/-- **Corollary `corollary:overall_comp_ratio`** (`main.tex:229-233`):
For `α ∈ (0, 1)`, `τ > 1`, `η ∈ (0, 1 / 2)` satisfying Equation (2.1) and
`p = α / (2 + 2 * η * (2 - α))`, Algorithm `overallalgorithm` has competitive ratio at least
`1 / 2 + (α * η / 2) / (1 + 2 * η * (1 - α / 2))`. -/
public theorem corollary_overall_comp_ratio {α τ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : 1 < τ) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hcond : η ≤ 3 / 2 - τ ^ 2 -
      ((2 * Real.sqrt 3 + 9 / 2) * epsOfAlpha α +
        epsOfAlpha α / (1 - epsOfAlpha α) + α / 2) * (2 * (2 * τ - 1) / (τ - 1)))
    (approx : ApproxOpt α) :
    let p := α / (2 + 2 * η * (2 - α))
    have hp0 : 0 ≤ p := div_nonneg hα0.le (by nlinarith)
    have hp1 : p ≤ 1 := (div_le_one (by nlinarith : (0 : ℝ) < 2 + 2 * η * (2 - α))).2
      (by nlinarith)
    IsCompetitiveMax (overallAlg p α τ hp0 hp1 approx)
      (1 / 2 + (α * η / 2) / (1 + 2 * η * (1 - α / 2))) := by
  intro p hp0 hp1
  have hgen := overallAlg_comp_ratio_of_prob hp0 hp1 hα0 hα1 hτ hη0 hη1 hcond approx
  have hd1 : (2 + 2 * η * (2 - α)) ≠ 0 := by nlinarith
  have hd2 : (1 + 2 * η * (1 - α / 2)) ≠ 0 := by nlinarith
  have hd3 : (2 - α) ≠ 0 := by linarith
  have heq1 : 1 / 2 + p * η = 1 / 2 + (α * η / 2) / (1 + 2 * η * (1 - α / 2)) := by
    dsimp only [p]; field_simp [hd1, hd2]
  have heq2 : (1 - p) / (2 - α) = 1 / 2 + (α * η / 2) / (1 + 2 * η * (1 - α / 2)) := by
    have hd_eq : 2 + 2 * η * (2 - α) = 2 * (1 + 2 * η * (1 - α / 2)) := by ring
    have h1p : (1 - p) * (2 + 2 * η * (2 - α)) = (2 - α) * (1 + 2 * η) := by
      dsimp only [p]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hd1]; ring
    have hd2_2 : 2 * (1 + 2 * η * (1 - α / 2)) ≠ 0 := by nlinarith
    have hl : (1 - p) / (2 - α) = (1 + 2 * η) / (2 * (1 + 2 * η * (1 - α / 2))) := by
      rw [div_eq_div_iff hd3 hd2_2, ← hd_eq, h1p]; ring
    have hr : 1 / 2 + (α * η / 2) / (1 + 2 * η * (1 - α / 2)) =
        (1 + 2 * η) / (2 * (1 + 2 * η * (1 - α / 2))) := by
      rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) hd2]
      have hnum : 1 * (1 + 2 * η * (1 - α / 2)) + 2 * (α * η / 2) = 1 + 2 * η := by ring
      rw [hnum]
    exact hl.trans hr.symm
  rw [heq1, heq2, min_self] at hgen
  exact hgen

/-- Numeric helper: `(10⁻¹² : ℝ) ^ (1 / 4 : ℝ) = 10⁻³`. -/
private theorem epsOfAlpha_ten_neg_twelve :
    epsOfAlpha ((10 : ℝ) ^ (-12 : ℤ)) = (10 : ℝ) ^ (-3 : ℤ) := by
  set x := epsOfAlpha ((10 : ℝ) ^ (-12 : ℤ))
  set y := ((10 : ℝ) ^ (-3 : ℤ))
  have hpow4 : x ^ 4 = y ^ 4 := by
    dsimp only [x, y]
    rw [epsOfAlpha_pow_four (by positivity)]
    norm_num
  have hl : 0 < x := epsOfAlpha_pos (by positivity)
  have hr : 0 < y := by positivity
  have hfac : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = 0 := by
    have : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = x ^ 4 - y ^ 4 := by ring
    linarith
  have hpos : 0 < (x + y) * (x ^ 2 + y ^ 2) := by positivity
  have hsub : x - y = 0 := (mul_eq_zero.1 hfac).resolve_right hpos.ne'
  linarith

/-- Numeric helper verifying Equation (2.1) at the concrete parameters of
`corollary:overallalgorithm`: `α = 10⁻¹²`, `τ = 1.0946`, `η = 0.0555`. -/
private theorem overallalgorithm_constants_cond :
    (555 / 10000 : ℝ) ≤ 3 / 2 - (10946 / 10000 : ℝ) ^ 2 -
      ((2 * Real.sqrt 3 + 9 / 2) * epsOfAlpha ((10 : ℝ) ^ (-12 : ℤ)) +
        epsOfAlpha ((10 : ℝ) ^ (-12 : ℤ)) / (1 - epsOfAlpha ((10 : ℝ) ^ (-12 : ℤ))) +
        (10 : ℝ) ^ (-12 : ℤ) / 2) *
      (2 * (2 * (10946 / 10000 : ℝ) - 1) / ((10946 / 10000 : ℝ) - 1)) := by
  rw [epsOfAlpha_ten_neg_twelve]
  have hsqrt3 : Real.sqrt 3 < 17321 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  norm_num at hsqrt3 ⊢
  nlinarith

/-- **Corollary `corollary:overallalgorithm`** (`main.tex:235-240`):
For `α = 10⁻¹²`, `τ = 1.0946`, `η = 0.0555`, and `p = 4.5 × 10⁻¹³`, Algorithm `overallalgorithm`
is `(1 / 2 + 2 × 10⁻¹⁴)`-competitive for `MaxAgree`. -/
public theorem corollary_overallalgorithm (approx : ApproxOpt ((10 : ℝ) ^ (-12 : ℤ))) :
    IsCompetitiveMax
      (overallAlg (45 / 10 ^ 14 : ℝ) ((10 : ℝ) ^ (-12 : ℤ)) (10946 / 10000 : ℝ)
        (by norm_num) (by norm_num) approx)
      (1 / 2 + 2 * (10 : ℝ) ^ (-14 : ℤ)) := by
  have hgen := overallAlg_comp_ratio_of_prob
    (p := (45 / 10 ^ 14 : ℝ)) (α := (10 : ℝ) ^ (-12 : ℤ))
    (τ := (10946 / 10000 : ℝ)) (η := (555 / 10000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) overallalgorithm_constants_cond approx
  have hmin : (1 / 2 + 2 * (10 : ℝ) ^ (-14 : ℤ)) ≤
      min (1 / 2 + (45 / 10 ^ 14 : ℝ) * (555 / 10000 : ℝ))
          ((1 - (45 / 10 ^ 14 : ℝ)) / (2 - (10 : ℝ) ^ (-12 : ℤ))) := by
    rw [le_min_iff]
    constructor <;> norm_num
  rw [isCompetitiveMax_iff] at hgen ⊢
  intro n G
  exact (mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg _)).trans (hgen n G)

/-! ### Non-Vacuity & Formalization Note Witnesses -/

/-- Joint non-vacuity witness for `theorem_dense`: on the 4-vertex disjoint union of two edges
(`K₂ ⊔ K₂`), `optProfit = 6 = (4).choose 2 ≥ (1 - α / 2) * (4).choose 2`, and the concrete
parameter triple `(α, τ, η) = (10⁻¹², 1.0946, 0.0555)` satisfies all hypotheses of
`theorem_dense` with `exactApproxOpt`. -/
public theorem theorem_dense_nonvacuous :
    let α : ℝ := (10 : ℝ) ^ (-12 : ℤ)
    let τ : ℝ := 10946 / 10000
    let η : ℝ := 555 / 10000
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ u ≠ v ∧ u.val / 2 = v.val / 2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    0 < α ∧ α < 1 ∧ 1 < τ ∧ 0 < η ∧ η < 1 / 2 ∧
    (1 - α / 2) * (((4 : ℕ).choose 2 : ℕ) : ℝ) ≤ (optProfit G : ℝ) ∧
    (1 / 2 + η) * (optProfit G : ℝ) ≤
      (profit G ((denseAlg α τ (exactApproxOpt α (by positivity))).run 4 G) : ℝ) := by
  intro α τ η G
  have hopt_eq : optProfit G = 6 := by
    have hle : optProfit G ≤ 6 := optProfit_le_choose_two G
    let C0 : Clustering 4 := clusteringOfLabel (fun u : Fin 4 ↦ u.val / 2)
    have hC0 : profit G C0 = 6 := by
      classical
      rw [profit_eq_card_filter]
      have hall : (orderedPairs 4).filter (fun p ↦ agrees G C0 p.1 p.2) = orderedPairs 4 := by
        rw [Finset.filter_eq_self]
        intro p hp
        rw [mem_orderedPairs] at hp
        rw [agrees_iff, part_clusteringOfLabel_eq_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt hp, h⟩⟩
      rw [hall, card_orderedPairs]
      rfl
    have hge := le_optProfit G C0
    omega
  have hch4 : (4 : ℕ).choose 2 = 6 := rfl
  have hdense : (1 - α / 2) * (((4 : ℕ).choose 2 : ℕ) : ℝ) ≤ (optProfit G : ℝ) := by
    rw [hopt_eq, hch4]; norm_num [α]
  refine ⟨by norm_num [α], by norm_num [α], by norm_num [τ], by norm_num [η], by norm_num [η],
    hdense, ?_⟩
  exact theorem_dense (by norm_num [α]) (by norm_num [α]) (by norm_num [τ]) (by norm_num [η])
    (by norm_num [η]) overallalgorithm_constants_cond (exactApproxOpt α (by positivity)) G hdense

/-- Compiling witness for `## Formalization Notes` (`main.tex:295`, `theorem:dense`):
If `Dense` enforced `t₁ ≥ 100` (placing all vertices in singletons when `n < 100`), then on `K₂`
(`n = 2`), `optProfit K₂ = 1 ≥ (1 - α / 2) * 2.choose 2` holds for every `α ∈ (0, 1)`, whereas the
singleton clustering has profit `0 < (1 / 2 + η) * optProfit K₂`. Starting `t₁ = 1` resolves this
without changing the asymptotic analysis. -/
public theorem dense_t1_ge_100_counterexample_K2 {α η : ℝ} (hα0 : 0 < α) (hη0 : 0 < η) :
    let K2 : SimpleGraph (Fin 2) := ⊤
    let singletons : Clustering 2 := clusteringOfLabel id
    (1 - α / 2) * (((2 : ℕ).choose 2 : ℕ) : ℝ) ≤ (optProfit K2 : ℝ) ∧
    (profit K2 singletons : ℝ) < (1 / 2 + η) * (optProfit K2 : ℝ) := by
  intro K2 singletons
  have hopt : optProfit K2 = 1 := by
    have hle : optProfit K2 ≤ 1 := optProfit_le_choose_two K2
    let C1 : Clustering 2 := clusteringOfLabel (fun _ : Fin 2 ↦ ())
    have hC1 : profit K2 C1 = 1 := by
      classical
      rw [profit_eq_card_filter]
      have hall : (orderedPairs 2).filter (fun p ↦ agrees K2 C1 p.1 p.2) = orderedPairs 2 := by
        rw [Finset.filter_eq_self]
        intro p hp
        rw [mem_orderedPairs] at hp
        rw [agrees_iff, part_clusteringOfLabel_eq_iff]
        exact ⟨fun _ ↦ rfl, fun _ ↦ ne_of_lt hp⟩
      rw [hall, card_orderedPairs]
      rfl
    have hge := le_optProfit K2 C1
    omega
  have hsing : profit K2 singletons = 0 := by
    classical
    rw [profit_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hag
    rw [mem_orderedPairs] at hp
    rw [agrees_iff, part_clusteringOfLabel_eq_iff] at hag
    exact ne_of_lt hp (hag.1 (ne_of_lt hp))
  have hch2 : (2 : ℕ).choose 2 = 1 := rfl
  rw [hopt, hsing, hch2]
  constructor <;> norm_num <;> linarith

end

end Papers.arxiv_1001_0920
