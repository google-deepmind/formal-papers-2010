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

public import Papers.arxiv_1001_0920.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Online Correlation Clustering: Yao's Principle and `MaxAgree` Upper Bounds

Formalization of Section 2.2 (`thm:max_bound`, `thm:yao`) of Claire Mathieu, Ocan Sankur, and
Warren Schudy, *"Online Correlation Clustering"* (`arXiv:1001.0920`, STACS 2010).

## Main definitions

- `GraphInstance`: a correlation clustering instance `(n, G)` (`Σ n : ℕ, SimpleGraph (Fin n)`).
- `threeBlockGraph`: the `6 * m`-vertex three-block adversary graph (`G₁, G₂, G₃`, each split
  into left and right halves of size `m`) described in Section 2.2 of `main.tex`.

## Main results

- `thm_yao` and `thm_yao_max` (`thm:yao`, Yao's Min-Max Theorem, maximization version):
  for any finite input distribution `D`, the competitive ratio of any randomized online algorithm
  is at most `max_A (E_I[profit(A(I))] / E_I[profit(OPT(I))])`.
- `thm_max_bound_det` (`thm:max_bound`, deterministic part): the competitive ratio of any
  deterministic online algorithm for `MaxAgree` is at most `0.803` (proved `≤ 19 / 24 < 0.803`).
- `thm_max_bound_rand` (`thm:max_bound`, randomized part): the competitive ratio of any
  randomized online algorithm for `MaxAgree` is at most `0.834` (proved `≤ 998 / 1197 < 0.834`).
- `thm_max_bound` (`thm:max_bound`): combined statement for randomized and deterministic
  online algorithms.
-/

public section

namespace Papers.arxiv_1001_0920

/-- A correlation clustering input instance consisting of a vertex count `n` and a graph on
`Fin n`. -/
public abbrev GraphInstance : Type :=
  Σ n : ℕ, SimpleGraph (Fin n)

/-- **Theorem `thm:yao` (Yao's Min-Max Theorem, maximization version)** (`main.tex:174-180`):
Fix a distribution `D` over a finite family of inputs `I : ι → GraphInstance` with strictly
positive expected optimal profit. If every deterministic online algorithm `A` has expected-profit
ratio `E_I[profit(A(I))] / E_I[profit(OPT(I))] ≤ M`, then any `c`-competitive randomized online
algorithm `R` satisfies `c ≤ M`. -/
public theorem thm_yao {ι : Type*} [Fintype ι] (D : PMF ι) (I : ι → GraphInstance)
    (hopt_pos : 0 < ∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ))
    (M : ℝ)
    (hdet : ∀ A : DetOnlineAlg,
      (∑ i : ι, (D i).toReal * (profit (I i).2 (A.run (I i).1 (I i).2) : ℝ)) /
        (∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ)) ≤ M)
    (R : RandOnlineAlg) (c : ℝ) (hcomp : IsCompetitiveMax R c) :
    c ≤ M := by
  rw [isCompetitiveMax_iff] at hcomp
  set Eopt : ℝ := ∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ)
  have hdet_mul : ∀ A : DetOnlineAlg,
      ∑ i : ι, (D i).toReal * (profit (I i).2 (A.run (I i).1 (I i).2) : ℝ) ≤ M * Eopt := by
    intro A
    exact (div_le_iff₀ hopt_pos).1 (hdet A)
  have h1 : c * Eopt ≤ ∑ i : ι, (D i).toReal * expectedProfit R (I i).2 := by
    calc c * Eopt
        = ∑ i : ι, c * ((D i).toReal * (optProfit (I i).2 : ℝ)) := Finset.mul_sum ..
      _ = ∑ i : ι, (D i).toReal * (c * (optProfit (I i).2 : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : ι, (D i).toReal * expectedProfit R (I i).2 := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hcomp (I i).1 (I i).2) ENNReal.toReal_nonneg
  have hsumm : ∀ i ∈ (Finset.univ : Finset ι),
      Summable (fun ω : R.Coins ↦
        (D i).toReal * ((R.dist ω).toReal *
          (profit (I i).2 ((R.alg ω).run (I i).1 (I i).2) : ℝ))) :=
    fun i _ ↦ (summable_expectedProfit R (I i).2).mul_left (D i).toReal
  have hswap : ∑ i : ι, (D i).toReal * expectedProfit R (I i).2 =
      ∑' ω : R.Coins, (R.dist ω).toReal *
        (∑ i : ι, (D i).toReal * (profit (I i).2 ((R.alg ω).run (I i).1 (I i).2) : ℝ)) := by
    have hstep1 : ∑ i : ι, (D i).toReal * expectedProfit R (I i).2 =
        ∑ i : ι, ∑' ω : R.Coins,
          (D i).toReal * ((R.dist ω).toReal *
            (profit (I i).2 ((R.alg ω).run (I i).1 (I i).2) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [expectedProfit_eq_tsum, ← tsum_mul_left]
    rw [hstep1, ← Summable.tsum_finsetSum hsumm]
    refine tsum_congr fun ω ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsumm_lhs : Summable (fun ω : R.Coins ↦ (R.dist ω).toReal *
      (∑ i : ι, (D i).toReal * (profit (I i).2 ((R.alg ω).run (I i).1 (I i).2) : ℝ))) := by
    have h0 := summable_sum (s := Finset.univ) (fun i hi ↦ hsumm i hi)
    refine h0.congr fun ω ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑' ω : R.Coins, (R.dist ω).toReal *
      (∑ i : ι, (D i).toReal * (profit (I i).2 ((R.alg ω).run (I i).1 (I i).2) : ℝ)) ≤
      M * Eopt := by
    calc ∑' ω : R.Coins, (R.dist ω).toReal *
          (∑ i : ι, (D i).toReal * (profit (I i).2 ((R.alg ω).run (I i).1 (I i).2) : ℝ))
        ≤ ∑' ω : R.Coins, (R.dist ω).toReal * (M * Eopt) := by
          refine hsumm_lhs.tsum_le_tsum (fun ω ↦ ?_) ((pmf_toReal_summable R.dist).mul_right _)
          exact mul_le_mul_of_nonneg_left (hdet_mul (R.alg ω)) ENNReal.toReal_nonneg
      _ = (∑' ω : R.Coins, (R.dist ω).toReal) * (M * Eopt) := tsum_mul_right
      _ = M * Eopt := by rw [pmf_tsum_toReal, one_mul]
  have h3 : c * Eopt ≤ M * Eopt := by linarith
  exact le_of_mul_le_mul_right h3 hopt_pos

/-- **Theorem `thm:yao` (attained maximum form)** (`main.tex:174-180`):
The maximum over deterministic online algorithms `A` of `E_I[profit(A(I))] / E_I[profit(OPT(I))]`
is attained by some deterministic online algorithm `A₀`, and every `c`-competitive randomized
online algorithm satisfies `c ≤ ratio A₀`. -/
public theorem thm_yao_max {ι : Type*} [Fintype ι] (D : PMF ι) (I : ι → GraphInstance)
    (hopt_pos : 0 < ∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ)) :
    ∃ A₀ : DetOnlineAlg,
      (∀ A : DetOnlineAlg,
        (∑ i : ι, (D i).toReal * (profit (I i).2 (A.run (I i).1 (I i).2) : ℝ)) /
          (∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ)) ≤
        (∑ i : ι, (D i).toReal * (profit (I i).2 (A₀.run (I i).1 (I i).2) : ℝ)) /
          (∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ))) ∧
      (∀ (R : RandOnlineAlg) (c : ℝ), IsCompetitiveMax R c →
        c ≤ (∑ i : ι, (D i).toReal * (profit (I i).2 (A₀.run (I i).1 (I i).2) : ℝ)) /
          (∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ))) := by
  classical
  -- The image of DetOnlineAlg in Π i : ι, Clustering (I i).1 is finite and nonempty!
  let _ : ∀ i : ι, Finite (Clustering (I i).1) := fun i ↦ finite_clustering (I i).1
  let f : DetOnlineAlg → (∀ i : ι, Clustering (I i).1) := fun A i ↦ A.run (I i).1 (I i).2
  let val : (∀ i : ι, Clustering (I i).1) → ℝ := fun C ↦
    (∑ i : ι, (D i).toReal * (profit (I i).2 (C i) : ℝ)) /
      (∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ))
  let S : Set (∀ i : ι, Clustering (I i).1) := Set.range f
  have hSfin : S.Finite := Set.toFinite S
  have htriv : DetOnlineAlg :=
    { run := fun n _ ↦ ⊥
      no_split := by
        intro n _ u v huv
        have h1 : u = v := by
          have hu : u ∈ (⊥ : Clustering n).part v := by
            rw [← huv]; exact (⊥ : Clustering n).mem_part_self.2 (Finset.mem_univ u)
          have hbot : (⊥ : Clustering n).part v = {v} := by
            refine Finpartition.part_eq_of_mem ⊥ ?_ (Finset.mem_singleton_self v)
            rw [Finpartition.mem_bot_iff]; exact ⟨v, Finset.mem_univ v, rfl⟩
          rw [hbot, Finset.mem_singleton] at hu
          exact hu
        rw [h1] }
  have hSne : hSfin.toFinset.Nonempty := ⟨f htriv, hSfin.mem_toFinset.2 ⟨htriv, rfl⟩⟩
  obtain ⟨C₀, hC₀mem, hC₀max⟩ := Finset.exists_max_image hSfin.toFinset val hSne
  rw [hSfin.mem_toFinset] at hC₀mem
  obtain ⟨A₀, rfl⟩ := hC₀mem
  have hmax : ∀ A : DetOnlineAlg, val (f A) ≤ val (f A₀) := fun A ↦
    hC₀max (f A) (hSfin.mem_toFinset.2 ⟨A, rfl⟩)
  exact ⟨A₀, hmax, fun R c hcomp ↦ thm_yao D I hopt_pos (val (f A₀)) hmax R c hcomp⟩

/-! ### Three-Block Adversary Graph (`main.tex:182-199`) -/

/-- Block index (`0`, `1`, or `2`) of a vertex in `Fin (6 * m)`. -/
public def blockOf (m : ℕ) (v : Fin (6 * m)) : ℕ :=
  v.val / (2 * m)

/-- Side predicate (`true` for left, `false` for right) in the three-block graph parameterized by
the left half `L₁ ⊆ Fin (2 * m)` of the first block `G₁`. -/
public def isLeft (m : ℕ) (L₁ : Finset (Fin (2 * m))) (v : Fin (6 * m)) : Prop :=
  if h : v.val < 2 * m then ⟨v.val, h⟩ ∈ L₁
  else if v.val < 4 * m then v.val < 3 * m
  else v.val < 5 * m

/-- Characterization of `isLeft`. -/
public theorem isLeft_iff (m : ℕ) (L₁ : Finset (Fin (2 * m))) (v : Fin (6 * m)) :
    isLeft m L₁ v ↔
      (if h : v.val < 2 * m then ⟨v.val, h⟩ ∈ L₁
       else if v.val < 4 * m then v.val < 3 * m
       else v.val < 5 * m) :=
  Iff.rfl

/-- Decidability of `isLeft`. -/
public instance instDecidableIsLeft (m : ℕ) (L₁ : Finset (Fin (2 * m))) (v : Fin (6 * m)) :
    Decidable (isLeft m L₁ v) :=
  decidable_of_iff _ (isLeft_iff m L₁ v).symm

/-- The `6 * m`-vertex three-block graph `G₁ ⊔ G₂ ⊔ G₃` (`main.tex:186-195`):
edges within each block `G_i` are positive; edges between two vertices on the same side
(left-left or right-right) are positive; edges between opposite sides of distinct blocks are
negative. -/
public def threeBlockGraph (m : ℕ) (L₁ : Finset (Fin (2 * m))) : SimpleGraph (Fin (6 * m)) where
  Adj u v := u ≠ v ∧ (blockOf m u = blockOf m v ∨ (isLeft m L₁ u ↔ isLeft m L₁ v))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun h2 ↦ Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- The induced subgraph of `threeBlockGraph m L₁` on the first `2 * m` vertices (`G₁`) is the
complete positive graph `⊤`. -/
public theorem prefixGraph_threeBlockGraph (m : ℕ) (L₁ : Finset (Fin (2 * m))) :
    prefixGraph (threeBlockGraph m L₁) (2 * m) (by omega) = ⊤ := by
  ext u v
  simp only [prefixGraph_adj, threeBlockGraph, SimpleGraph.top_adj, blockOf, Fin.val_castLE]
  constructor
  · rintro ⟨hne, _⟩; exact fun h ↦ hne (congrArg _ h)
  · intro hne
    refine ⟨fun h ↦ hne (Fin.castLE_injective (by omega) h), Or.inl ?_⟩
    have hu : u.val / (2 * m) = 0 := Nat.div_eq_of_lt u.isLt
    have hv : v.val / (2 * m) = 0 := Nat.div_eq_of_lt v.isLt
    rw [hu, hv]

/-- Lower bound on `optProfit (threeBlockGraph m L₁)` when `L₁.card = m`:
the two-cluster side partition `{L₁ ∪ L₂ ∪ L₃, R₁ ∪ R₂ ∪ R₃}` has cost `3 * m * m`, so
`optProfit (threeBlockGraph m L₁) ≥ (6 * m).choose 2 - 3 * m * m`. -/
public theorem optProfit_threeBlockGraph_ge (m : ℕ) (L₁ : Finset (Fin (2 * m)))
    (hL₁ : L₁.card = m) :
    (6 * m).choose 2 - 3 * m * m ≤ optProfit (threeBlockGraph m L₁) := by
  classical
  let G := threeBlockGraph m L₁
  let Cside := clusteringOfLabel (fun v : Fin (6 * m) ↦ decide (isLeft m L₁ v))
  have hle := le_optProfit G Cside
  have hsum := cost_add_profit G Cside
  -- Count disagreements of Cside: only pairs (u, v) in the same block with opposite sides!
  have hcost : cost G Cside ≤ 3 * m * m := by
    suffices h2 : 2 * cost G Cside ≤ 2 * (3 * m * m) by omega
    rw [two_mul_cost]
    let L : Fin 3 → Finset (Fin (6 * m)) := fun b ↦
      Finset.univ.filter (fun v ↦ blockOf m v = b.val ∧ isLeft m L₁ v)
    let R : Fin 3 → Finset (Fin (6 * m)) := fun b ↦
      Finset.univ.filter (fun v ↦ blockOf m v = b.val ∧ ¬ isLeft m L₁ v)
    have hsub : (Finset.univ : Finset (Fin (6 * m) × Fin (6 * m))).filter
        (fun p ↦ p.1 ≠ p.2 ∧ disagrees G Cside p.1 p.2) ⊆
        (Finset.univ : Finset (Fin 3)).biUnion (fun b ↦ (L b ×ˢ R b) ∪ (R b ×ˢ L b)) := by
      intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disagrees_iff, Cside, ne_eq,
        part_clusteringOfLabel_eq_iff, G, threeBlockGraph] at hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, L, R, Finset.mem_filter]
      have hblt : blockOf m u < 3 := by
        unfold blockOf
        have hm : 0 < m := by have := u.isLt; omega
        exact Nat.div_lt_of_lt_mul (by linarith [u.isLt])
      refine ⟨⟨blockOf m u, hblt⟩, ?_⟩
      by_cases hu : isLeft m L₁ u <;> by_cases hv : isLeft m L₁ v
      · exfalso
        have h1 : decide (isLeft m L₁ u) = decide (isLeft m L₁ v) := by simp [hu, hv]
        exact hp.2.1 ⟨hp.1, Or.inr (by simp [hu, hv])⟩ h1
      · have hneq : decide (isLeft m L₁ u) ≠ decide (isLeft m L₁ v) := by simp [hu, hv]
        have hblk : blockOf m u = blockOf m v := by
          rcases (hp.2.2 hneq).2 with h1 | h2
          · exact h1
          · exact (hv (h2.1 hu)).elim
        left; exact ⟨⟨rfl, hu⟩, ⟨hblk.symm, hv⟩⟩
      · have hneq : decide (isLeft m L₁ u) ≠ decide (isLeft m L₁ v) := by simp [hu, hv]
        have hblk : blockOf m u = blockOf m v := by
          rcases (hp.2.2 hneq).2 with h1 | h2
          · exact h1
          · exact (hu (h2.2 hv)).elim
        right; exact ⟨⟨rfl, hu⟩, ⟨hblk.symm, hv⟩⟩
      · exfalso
        have h1 : decide (isLeft m L₁ u) = decide (isLeft m L₁ v) := by simp [hu, hv]
        exact hp.2.1 ⟨hp.1, Or.inr (by simp [hu, hv])⟩ h1
    have hcardL : ∀ b : Fin 3, (L b).card = m := by
      intro b
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [L]
      · fin_cases b
        · change (L 0).card = m
          have hbij : (L 0).card = L₁.card := by
            refine Finset.card_bij (fun v hv ↦ ⟨v.val, ?_⟩) ?_ ?_ ?_
            · rw [Finset.mem_filter] at hv
              have hdiv : v.val / (2 * m) = 0 := hv.2.1
              exact (Nat.div_eq_zero_iff_lt (by omega)).1 hdiv
            · intro v hv
              rw [Finset.mem_filter] at hv
              have hdiv : v.val / (2 * m) = 0 := hv.2.1
              have hlt : v.val < 2 * m := (Nat.div_eq_zero_iff_lt (by omega)).1 hdiv
              have hisL := (isLeft_iff m L₁ v).1 hv.2.2
              simpa [hlt] using hisL
            · intro v₁ _ v₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro u hu
              refine ⟨⟨u.val, by omega⟩, ?_, Fin.ext rfl⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, Nat.div_eq_of_lt u.isLt, ?_⟩
              rw [isLeft_iff]; simpa [u.isLt] using hu
          rw [hbij, hL₁]
        · change (L 1).card = m
          have hbij : (L 1).card = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun v hv ↦ ⟨v.val - 2 * m, ?_⟩) ?_ ?_ ?_
            · rw [Finset.mem_filter] at hv
              have h1 : v.val / (2 * m) = 1 := hv.2.1
              have hge : 2 * m ≤ v.val := by
                have := Nat.div_mul_le_self v.val (2 * m); rw [h1] at this; linarith
              have hlt4 : v.val < 4 * m := by
                have := Nat.lt_mul_div_succ v.val (show 0 < 2 * m by omega)
                rw [h1] at this; linarith
              have hnot2 : ¬ v.val < 2 * m := by omega
              have hisL := (isLeft_iff m L₁ v).1 hv.2.2
              simp only [hnot2, ↓reduceDIte, hlt4, ↓reduceIte] at hisL
              omega
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ hv₁ v₂ hv₂ h
              rw [Finset.mem_filter] at hv₁ hv₂
              have h1 : v₁.val / (2 * m) = 1 := hv₁.2.1
              have h2 : v₂.val / (2 * m) = 1 := hv₂.2.1
              have hge1 : 2 * m ≤ v₁.val := by
                have := Nat.div_mul_le_self v₁.val (2 * m); rw [h1] at this; linarith
              have hge2 : 2 * m ≤ v₂.val := by
                have := Nat.div_mul_le_self v₂.val (2 * m); rw [h2] at this; linarith
              have hv : v₁.val - 2 * m = v₂.val - 2 * m := congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro i _
              refine ⟨⟨2 * m + i.val, by omega⟩, ?_, Fin.ext (by simp)⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · change (2 * m + i.val) / (2 * m) = 1
                rw [Nat.add_div_left i.val (show 0 < 2 * m by omega),
                  Nat.div_eq_of_lt (by omega : i.val < 2 * m)]
              · rw [isLeft_iff]
                have hnot2 : ¬ (2 * m + i.val < 2 * m) := by omega
                have hlt4 : 2 * m + i.val < 4 * m := by omega
                simp only [hnot2, ↓reduceDIte, hlt4, ↓reduceIte]
                omega
          simpa using hbij
        · change (L 2).card = m
          have hbij : (L 2).card = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun v hv ↦ ⟨v.val - 4 * m, ?_⟩) ?_ ?_ ?_
            · rw [Finset.mem_filter] at hv
              have h1 : v.val / (2 * m) = 2 := hv.2.1
              have hge : 4 * m ≤ v.val := by
                have := Nat.div_mul_le_self v.val (2 * m); rw [h1] at this; linarith
              have hnot2 : ¬ v.val < 2 * m := by omega
              have hnot4 : ¬ v.val < 4 * m := by omega
              have hisL := (isLeft_iff m L₁ v).1 hv.2.2
              simp only [hnot2, ↓reduceDIte, hnot4, ↓reduceIte] at hisL
              omega
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ hv₁ v₂ hv₂ h
              rw [Finset.mem_filter] at hv₁ hv₂
              have h1 : v₁.val / (2 * m) = 2 := hv₁.2.1
              have h2 : v₂.val / (2 * m) = 2 := hv₂.2.1
              have hge1 : 4 * m ≤ v₁.val := by
                have := Nat.div_mul_le_self v₁.val (2 * m); rw [h1] at this; linarith
              have hge2 : 4 * m ≤ v₂.val := by
                have := Nat.div_mul_le_self v₂.val (2 * m); rw [h2] at this; linarith
              have hv : v₁.val - 4 * m = v₂.val - 4 * m := congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro i _
              refine ⟨⟨4 * m + i.val, by omega⟩, ?_, Fin.ext (by simp)⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · change (4 * m + i.val) / (2 * m) = 2
                rw [show 4 * m = 2 * (2 * m) by ring, mul_comm 2 (2 * m),
                  Nat.mul_add_div (show 0 < 2 * m by omega),
                  Nat.div_eq_of_lt (by omega : i.val < 2 * m), add_zero]
              · rw [isLeft_iff]
                have hnot2 : ¬ (4 * m + i.val < 2 * m) := by omega
                have hnot4 : ¬ (4 * m + i.val < 4 * m) := by omega
                simp only [hnot2, ↓reduceDIte, hnot4, ↓reduceIte]
                omega
          simpa using hbij
    have hcardR : ∀ b : Fin 3, (R b).card = m := by
      intro b
      have htot : (Finset.univ.filter
          (fun v : Fin (6 * m) ↦ blockOf m v = b.val)).card = 2 * m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · have hbij : (Finset.univ.filter (fun v : Fin (6 * m) ↦ blockOf m v = b.val)).card =
              (Finset.univ : Finset (Fin (2 * m))).card := by
            refine Finset.card_bij (fun v hv ↦ ⟨v.val - b.val * (2 * m), ?_⟩) ?_ ?_ ?_
            · rw [Finset.mem_filter] at hv
              have hdiv : v.val / (2 * m) = b.val := hv.2
              have hlt : v.val < (b.val + 1) * (2 * m) := by
                have := Nat.lt_mul_div_succ v.val (show 0 < 2 * m by omega)
                rw [hdiv] at this; linarith
              have hlt' : v.val < b.val * (2 * m) + 2 * m := by linarith
              omega
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ hv₁ v₂ hv₂ h
              rw [Finset.mem_filter] at hv₁ hv₂
              have hdiv1 : v₁.val / (2 * m) = b.val := hv₁.2
              have hdiv2 : v₂.val / (2 * m) = b.val := hv₂.2
              have hge1 : b.val * (2 * m) ≤ v₁.val := by
                have := Nat.div_mul_le_self v₁.val (2 * m); rw [hdiv1] at this; exact this
              have hge2 : b.val * (2 * m) ≤ v₂.val := by
                have := Nat.div_mul_le_self v₂.val (2 * m); rw [hdiv2] at this; exact this
              have hv : v₁.val - b.val * (2 * m) = v₂.val - b.val * (2 * m) := congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro i _
              have hlt : b.val * (2 * m) + i.val < 6 * m := by
                have hb : b.val ≤ 2 := by omega
                nlinarith [i.isLt]
              refine ⟨⟨b.val * (2 * m) + i.val, hlt⟩, ?_, Fin.ext (by simp)⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              change (b.val * (2 * m) + i.val) / (2 * m) = b.val
              rw [mul_comm b.val (2 * m), Nat.mul_add_div (show 0 < 2 * m by omega),
                Nat.div_eq_of_lt i.isLt, add_zero]
          simpa using hbij
      have hdisj : Disjoint (L b) (R b) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rw [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      have hunion : L b ∪ R b =
          Finset.univ.filter (fun v : Fin (6 * m) ↦ blockOf m v = b.val) := by
        ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hsumLR := Finset.card_union_of_disjoint hdisj
      rw [hunion, htot, hcardL b] at hsumLR
      omega
    calc ((Finset.univ : Finset (Fin (6 * m) × Fin (6 * m))).filter
            (fun p ↦ p.1 ≠ p.2 ∧ disagrees G Cside p.1 p.2)).card
        ≤ ((Finset.univ : Finset (Fin 3)).biUnion (fun b ↦ (L b ×ˢ R b) ∪ (R b ×ˢ L b))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b : Fin 3, ((L b ×ˢ R b) ∪ (R b ×ˢ L b)).card := Finset.card_biUnion_le
      _ ≤ ∑ b : Fin 3, ((L b ×ˢ R b).card + (R b ×ˢ L b).card) :=
          Finset.sum_le_sum fun b _ ↦ Finset.card_union_le _ _
      _ = ∑ b : Fin 3, (m * m + m * m) := by
          refine Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.card_product, Finset.card_product, hcardL b, hcardR b]
      _ = 2 * (3 * m * m) := by simp; ring
  change (6 * m).choose 2 - 3 * m * m ≤ optProfit G
  omega

/-- Every partition of a 4-element positive cycle `(c1-c2-c4-c3-c1)` with negative diagonals
`(c1-c4)` and `(c2-c3)` incurs at least `2` disagreements. -/
private theorem c4_disagreements_ge_two {α : Type*} [DecidableEq α] (c1 c2 c3 c4 : α) :
    2 ≤ (if c1 ≠ c2 then 1 else 0) + (if c1 ≠ c3 then 1 else 0) +
        (if c2 ≠ c4 then 1 else 0) + (if c3 ≠ c4 then 1 else 0) +
        (if c1 = c4 then 1 else 0) + (if c2 = c3 then 1 else 0) := by
  split_ifs <;> first | omega | (exfalso; grind)

/-- **Double-counting lower bound on blocks `G₂ ∪ G₃`**:
For every clustering `C` of `threeBlockGraph m L₁`, the number of disagreeing pairs of `C` with
both endpoints in `[2 * m, 6 * m)` is at least `2 * m * m`. -/
public theorem cost_blocks12_ge (m : ℕ) (L₁ : Finset (Fin (2 * m))) (C : Clustering (6 * m)) :
    let _ := Classical.decPred
      (fun p : Fin (6 * m) × Fin (6 * m) ↦
        disagrees (threeBlockGraph m L₁) C p.1 p.2 ∧ 2 * m ≤ p.1.val)
    2 * m * m ≤ ((orderedPairs (6 * m)).filter
      (fun p ↦ disagrees (threeBlockGraph m L₁) C p.1 p.2 ∧ 2 * m ≤ p.1.val)).card := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let G := threeBlockGraph m L₁
    let E := (orderedPairs (6 * m)).filter (fun p ↦ disagrees G C p.1 p.2 ∧ 2 * m ≤ p.1.val)
    let f1 : Fin m → Fin (6 * m) := fun i ↦ ⟨2 * m + i.val, by omega⟩
    let f2 : Fin m → Fin (6 * m) := fun i ↦ ⟨3 * m + i.val, by omega⟩
    let f3 : Fin m → Fin (6 * m) := fun i ↦ ⟨4 * m + i.val, by omega⟩
    let f4 : Fin m → Fin (6 * m) := fun i ↦ ⟨5 * m + i.val, by omega⟩
    let ind : Fin (6 * m) → Fin (6 * m) → ℕ := fun u v ↦ if (u, v) ∈ E then 1 else 0
    have hdiv_km : ∀ (k : ℕ) (i : Fin m), (k * m + i.val) / (2 * m) = k / 2 := by
      intro k i
      have h2m : 0 < 2 * m := by omega
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
          have hk : k ≤ 2 * (k / 2) + 1 := by omega
          nlinarith [i.isLt]))
      · exact (Nat.le_div_iff_mul_le h2m).2 (by
          have hk : 2 * (k / 2) ≤ k := by omega
          nlinarith)
    -- For every 4-tuple (a, b, c, d) ∈ (Fin m)^4, the 6 edges of the C₄ contribute ≥ 2 to ind!
    have h4 : ∀ a b c d : Fin m,
        2 ≤ ind (f1 a) (f2 b) + ind (f1 a) (f3 c) + ind (f2 b) (f4 d) +
            ind (f3 c) (f4 d) + ind (f1 a) (f4 d) + ind (f2 b) (f3 c) := by
      intro a b c d
      have h12 : (f1 a, f2 b) ∈ E ↔ C.part (f1 a) ≠ C.part (f2 b) := by
        simp only [E, Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, threeBlockGraph,
          blockOf, f1, f2]
        have hlt : (⟨2 * m + a.val, by omega⟩ : Fin (6 * m)) < ⟨3 * m + b.val, by omega⟩ := by
          change 2 * m + a.val < 3 * m + b.val; omega
        have hne : (⟨2 * m + a.val, by omega⟩ : Fin (6 * m)) ≠ ⟨3 * m + b.val, by omega⟩ :=
          ne_of_lt hlt
        have hblk : (2 * m + a.val) / (2 * m) = (3 * m + b.val) / (2 * m) := by
          rw [hdiv_km 2 a, hdiv_km 3 b]
        have hge : 2 * m ≤ 2 * m + a.val := by omega
        simp [hlt, hne, hblk, hge]
      have h34 : (f3 c, f4 d) ∈ E ↔ C.part (f3 c) ≠ C.part (f4 d) := by
        simp only [E, Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, threeBlockGraph,
          blockOf, f3, f4]
        have hlt : (⟨4 * m + c.val, by omega⟩ : Fin (6 * m)) < ⟨5 * m + d.val, by omega⟩ := by
          change 4 * m + c.val < 5 * m + d.val; omega
        have hne : (⟨4 * m + c.val, by omega⟩ : Fin (6 * m)) ≠ ⟨5 * m + d.val, by omega⟩ :=
          ne_of_lt hlt
        have hblk : (4 * m + c.val) / (2 * m) = (5 * m + d.val) / (2 * m) := by
          rw [hdiv_km 4 c, hdiv_km 5 d]
        have hge : 2 * m ≤ 4 * m + c.val := by omega
        simp [hlt, hne, hblk, hge]
      have h13 : (f1 a, f3 c) ∈ E ↔ C.part (f1 a) ≠ C.part (f3 c) := by
        simp only [E, Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, threeBlockGraph,
          isLeft_iff, f1, f3]
        have hlt : (⟨2 * m + a.val, by omega⟩ : Fin (6 * m)) < ⟨4 * m + c.val, by omega⟩ := by
          change 2 * m + a.val < 4 * m + c.val; omega
        have hne : (⟨2 * m + a.val, by omega⟩ : Fin (6 * m)) ≠ ⟨4 * m + c.val, by omega⟩ :=
          ne_of_lt hlt
        have hL1 : ¬ (2 * m + a.val < 2 * m) := by omega
        have hL1' : 2 * m + a.val < 4 * m := by omega
        have hL1'' : 2 * m + a.val < 3 * m := by omega
        have hL3 : ¬ (4 * m + c.val < 2 * m) := by omega
        have hL3' : ¬ (4 * m + c.val < 4 * m) := by omega
        have hL3'' : 4 * m + c.val < 5 * m := by omega
        have hge : 2 * m ≤ 2 * m + a.val := by omega
        simp [hlt, hne, hL1, hL1', hL1'', hL3, hL3', hL3'', hge]
      have h24 : (f2 b, f4 d) ∈ E ↔ C.part (f2 b) ≠ C.part (f4 d) := by
        simp only [E, Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, threeBlockGraph,
          isLeft_iff, f2, f4]
        have hlt : (⟨3 * m + b.val, by omega⟩ : Fin (6 * m)) < ⟨5 * m + d.val, by omega⟩ := by
          change 3 * m + b.val < 5 * m + d.val; omega
        have hne : (⟨3 * m + b.val, by omega⟩ : Fin (6 * m)) ≠ ⟨5 * m + d.val, by omega⟩ :=
          ne_of_lt hlt
        have hR2 : ¬ (3 * m + b.val < 2 * m) := by omega
        have hR2' : 3 * m + b.val < 4 * m := by omega
        have hR2'' : ¬ (3 * m + b.val < 3 * m) := by omega
        have hR4 : ¬ (5 * m + d.val < 2 * m) := by omega
        have hR4' : ¬ (5 * m + d.val < 4 * m) := by omega
        have hR4'' : ¬ (5 * m + d.val < 5 * m) := by omega
        have hge : 2 * m ≤ 3 * m + b.val := by omega
        simp [hlt, hne, hR2, hR2', hR2'', hR4, hR4', hR4'', hge]
      have h14 : (f1 a, f4 d) ∈ E ↔ C.part (f1 a) = C.part (f4 d) := by
        simp only [E, Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, threeBlockGraph,
          blockOf, isLeft_iff, f1, f4]
        have hlt : (⟨2 * m + a.val, by omega⟩ : Fin (6 * m)) < ⟨5 * m + d.val, by omega⟩ := by
          change 2 * m + a.val < 5 * m + d.val; omega
        have hblk : (2 * m + a.val) / (2 * m) ≠ (5 * m + d.val) / (2 * m) := by
          rw [hdiv_km 2 a, hdiv_km 5 d]; decide
        have hL1 : ¬ (2 * m + a.val < 2 * m) := by omega
        have hL1' : 2 * m + a.val < 4 * m := by omega
        have hL1'' : 2 * m + a.val < 3 * m := by omega
        have hR4 : ¬ (5 * m + d.val < 2 * m) := by omega
        have hR4' : ¬ (5 * m + d.val < 4 * m) := by omega
        have hR4'' : ¬ (5 * m + d.val < 5 * m) := by omega
        have hge : 2 * m ≤ 2 * m + a.val := by omega
        simp [hlt, hblk, hL1, hL1', hL1'', hR4, hR4', hR4'', hge]
      have h23 : (f2 b, f3 c) ∈ E ↔ C.part (f2 b) = C.part (f3 c) := by
        simp only [E, Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, threeBlockGraph,
          blockOf, isLeft_iff, f2, f3]
        have hlt : (⟨3 * m + b.val, by omega⟩ : Fin (6 * m)) < ⟨4 * m + c.val, by omega⟩ := by
          change 3 * m + b.val < 4 * m + c.val; omega
        have hblk : (3 * m + b.val) / (2 * m) ≠ (4 * m + c.val) / (2 * m) := by
          rw [hdiv_km 3 b, hdiv_km 4 c]; decide
        have hR2 : ¬ (3 * m + b.val < 2 * m) := by omega
        have hR2' : 3 * m + b.val < 4 * m := by omega
        have hR2'' : ¬ (3 * m + b.val < 3 * m) := by omega
        have hL3 : ¬ (4 * m + c.val < 2 * m) := by omega
        have hL3' : ¬ (4 * m + c.val < 4 * m) := by omega
        have hL3'' : 4 * m + c.val < 5 * m := by omega
        have hge : 2 * m ≤ 3 * m + b.val := by omega
        simp [hlt, hblk, hR2, hR2', hR2'', hL3, hL3', hL3'', hge]
      simp only [ind, h12, h13, h24, h34, h14, h23]
      exact c4_disagreements_ge_two (C.part (f1 a)) (C.part (f2 b)) (C.part (f3 c)) (C.part (f4 d))
    -- Sum h4 over all (a, b, c, d) ∈ (Fin m)^4!
    let S_pair (g h : Fin m → Fin (6 * m)) : ℕ :=
      ∑ x : Fin m, ∑ y : Fin m, ind (g x) (h y)
    have hsum4 : 2 * (m * m * m * m) ≤
        m * m * (S_pair f1 f2 + S_pair f1 f3 + S_pair f2 f4 +
                 S_pair f3 f4 + S_pair f1 f4 + S_pair f2 f3) := by
      have hle : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, 2 ≤
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            (ind (f1 a) (f2 b) + ind (f1 a) (f3 c) + ind (f2 b) (f4 d) +
             ind (f3 c) (f4 d) + ind (f1 a) (f4 d) + ind (f2 b) (f3 c)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ h4 a b c d
      have hlhs : (∑ _a : Fin m, ∑ _b : Fin m, ∑ _c : Fin m, ∑ _d : Fin m, 2) =
          2 * (m * m * m * m) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have hrhs : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            (ind (f1 a) (f2 b) + ind (f1 a) (f3 c) + ind (f2 b) (f4 d) +
             ind (f3 c) (f4 d) + ind (f1 a) (f4 d) + ind (f2 b) (f3 c))) =
          m * m * (S_pair f1 f2 + S_pair f1 f3 + S_pair f2 f4 +
                   S_pair f3 f4 + S_pair f1 f4 + S_pair f2 f3) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, S_pair]
        simp_rw [← Finset.mul_sum]
        ring
      rw [hlhs, hrhs] at hle
      exact hle
    -- Each of the 6 S_pair terms counts E intersected with a disjoint quadrant pair!
    have hquad_card : ∀ (k₁ k₂ : ℕ) (g h : Fin m → Fin (6 * m)),
        (∀ i, (g i).val = k₁ * m + i.val) → (∀ j, (h j).val = k₂ * m + j.val) →
        S_pair g h = (E.filter (fun p ↦ p.1.val / m = k₁ ∧ p.2.val / m = k₂)).card := by
      intro k₁ k₂ g h hg hh
      unfold S_pair ind
      have hsum : ∑ x : Fin m, ∑ y : Fin m, (if (g x, h y) ∈ E then 1 else 0) =
          (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
            (fun q ↦ (g q.1, h q.2) ∈ E)).card := by
        rw [Finset.card_filter, Finset.sum_product]
      rw [hsum]
      refine Finset.card_bij (fun q _ ↦ (g q.1, h q.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨hq, ?_, ?_⟩
        · rw [hg, mul_comm k₁ m, Nat.mul_add_div hm, Nat.div_eq_of_lt q.1.isLt, add_zero]
        · rw [hh, mul_comm k₂ m, Nat.mul_add_div hm, Nat.div_eq_of_lt q.2.isLt, add_zero]
      · intro q₁ _ q₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        have h1 : (g q₁.1).val = (g q₂.1).val := congrArg Fin.val hEq.1
        have h2 : (h q₁.2).val = (h q₂.2).val := congrArg Fin.val hEq.2
        rw [hg, hg] at h1; rw [hh, hh] at h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        have h1lt : p.1.val - k₁ * m < m := by
          have h1 := Nat.lt_mul_div_succ p.1.val hm
          rw [hp.2.1] at h1
          have h1' : p.1.val < k₁ * m + m := by linarith
          omega
        have h2lt : p.2.val - k₂ * m < m := by
          have h2 := Nat.lt_mul_div_succ p.2.val hm
          rw [hp.2.2] at h2
          have h2' : p.2.val < k₂ * m + m := by linarith
          omega
        have h1ge : k₁ * m ≤ p.1.val := by
          have := Nat.div_mul_le_self p.1.val m; rw [hp.2.1] at this; exact this
        have h2ge : k₂ * m ≤ p.2.val := by
          have := Nat.div_mul_le_self p.2.val m; rw [hp.2.2] at this; exact this
        have hg1 : g ⟨p.1.val - k₁ * m, h1lt⟩ = p.1 := Fin.ext (by rw [hg]; dsimp only; omega)
        have hh2 : h ⟨p.2.val - k₂ * m, h2lt⟩ = p.2 := Fin.ext (by rw [hh]; dsimp only; omega)
        refine ⟨(⟨p.1.val - k₁ * m, h1lt⟩, ⟨p.2.val - k₂ * m, h2lt⟩), ?_, ?_⟩
        · rw [hg1, hh2]; exact hp.1
        · exact Prod.ext hg1 hh2
    have hsum_le_E : S_pair f1 f2 + S_pair f1 f3 + S_pair f2 f4 +
        S_pair f3 f4 + S_pair f1 f4 + S_pair f2 f3 ≤ E.card := by
      rw [hquad_card 2 3 f1 f2 (fun _ ↦ rfl) (fun _ ↦ rfl),
          hquad_card 2 4 f1 f3 (fun _ ↦ rfl) (fun _ ↦ rfl),
          hquad_card 3 5 f2 f4 (fun _ ↦ rfl) (fun _ ↦ rfl),
          hquad_card 4 5 f3 f4 (fun _ ↦ rfl) (fun _ ↦ rfl),
          hquad_card 2 5 f1 f4 (fun _ ↦ rfl) (fun _ ↦ rfl),
          hquad_card 3 4 f2 f3 (fun _ ↦ rfl) (fun _ ↦ rfl)]
      let pairs6 : Finset (ℕ × ℕ) := {(2, 3), (2, 4), (3, 5), (4, 5), (2, 5), (3, 4)}
      have hbiU : (pairs6.biUnion
          (fun q ↦ E.filter (fun p ↦ p.1.val / m = q.1 ∧ p.2.val / m = q.2))).card ≤ E.card :=
        Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ ↦ Finset.filter_subset _ _)
      rw [Finset.card_biUnion] at hbiU
      · simp only [pairs6] at hbiU
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton] at hbiU
        dsimp only at hbiU
        omega
      · intro q₁ _ q₂ _ hne
        change Disjoint (E.filter _) (E.filter _)
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    have hmm : 0 < m * m := Nat.mul_pos hm hm
    have hmul : m * m * (2 * m * m) ≤ m * m * E.card := by
      calc m * m * (2 * m * m)
          = 2 * (m * m * m * m) := by ring
        _ ≤ m * m * (S_pair f1 f2 + S_pair f1 f3 + S_pair f2 f4 +
                     S_pair f3 f4 + S_pair f1 f4 + S_pair f2 f3) := hsum4
        _ ≤ m * m * E.card := Nat.mul_le_mul_left (m * m) hsum_le_E
    convert Nat.le_of_mul_le_mul_left hmul hmm

/-- Number of pairs `(u, v) ∈ L₁ × (univ \ L₁)` placed in the same cluster of a clustering `C₁`
of `Fin (2 * m)`. -/
public noncomputable def sameClusterCrossLR (m : ℕ) (L₁ : Finset (Fin (2 * m)))
    (C₁ : Clustering (2 * m)) : ℕ := by
  classical
  exact ((L₁ ×ˢ (Finset.univ \ L₁)).filter (fun p ↦ C₁.part p.1 = C₁.part p.2)).card

/-- **Core cost lower bound on `threeBlockGraph m L₁`**:
For any clustering `C` of `Fin (6 * m)` that does not split any cluster of `C₁` on the first
`2 * m` vertices,
`cost (threeBlockGraph m L₁) C ≥ 3 * m * m + 3 * sameClusterCrossLR m L₁ C₁`. -/
public theorem cost_threeBlockGraph_ge (m : ℕ) (L₁ : Finset (Fin (2 * m))) (hL₁ : L₁.card = m)
    (C₁ : Clustering (2 * m)) (C : Clustering (6 * m))
    (hns : ∀ u v : Fin (2 * m), C₁.part u = C₁.part v →
      C.part (Fin.castLE (by omega) u) = C.part (Fin.castLE (by omega) v)) :
    3 * m * m + 3 * sameClusterCrossLR m L₁ C₁ ≤ cost (threeBlockGraph m L₁) C := by
  classical
  let G := threeBlockGraph m L₁
  let cast : Fin (2 * m) → Fin (6 * m) := Fin.castLE (by omega)
  let L₁' : Finset (Fin (6 * m)) := L₁.map ⟨cast, Fin.castLE_injective (by omega)⟩
  let R₁' : Finset (Fin (6 * m)) :=
    (Finset.univ \ L₁).map ⟨cast, Fin.castLE_injective (by omega)⟩
  have hL₁'_card : L₁'.card = m := by rw [Finset.card_map, hL₁]
  have hR₁'_card : R₁'.card = m := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hL₁]; omega
  -- Partition disagreeing pairs into three pairwise disjoint subsets of orderedPairs (6 * m):
  -- E₁: both endpoints in [2m, 6m)
  -- E₂: both endpoints in [0, 2m) (with one in L₁', one in R₁')
  -- E₃: first endpoint in [0, 2m) and second endpoint in [2m, 6m)
  let E := (orderedPairs (6 * m)).filter (fun p ↦ disagrees G C p.1 p.2)
  let E₁ := E.filter (fun p ↦ 2 * m ≤ p.1.val)
  let E₂ := E.filter (fun p ↦ p.2.val < 2 * m)
  let E₃ := E.filter (fun p ↦ p.1.val < 2 * m ∧ 2 * m ≤ p.2.val)
  have h12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [E₁, E₂, E, Finset.mem_filter, mem_orderedPairs] at h1 h2
    have hlt : p.1.val < p.2.val := h1.1.1
    omega
  have h12_3 : Disjoint (E₁ ∪ E₂) E₃ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [E₁, E₂, E₃, E, Finset.mem_union, Finset.mem_filter] at h1 h2
    omega
  have hsubE : (E₁ ∪ E₂) ∪ E₃ ⊆ E :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hsplit : E₁.card + E₂.card + E₃.card ≤ cost G C := by
    rw [cost_eq_card_filter]
    have h := Finset.card_le_card hsubE
    rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12] at h
    exact h
  -- Bound 1: E₁.card ≥ 2 * m * m.
  have hE1 : 2 * m * m ≤ E₁.card := by
    have h := cost_blocks12_ge m L₁ C
    convert h using 2
    ext p
    simp only [E₁, E, Finset.mem_filter, mem_orderedPairs]
    tauto
  -- Define S₁C = number of pairs in L₁' × R₁' in the SAME cluster of C.
  let S₁C := ((L₁' ×ˢ R₁').filter (fun p ↦ C.part p.1 = C.part p.2)).card
  have hS₁_mono : sameClusterCrossLR m L₁ C₁ ≤ S₁C := by
    unfold sameClusterCrossLR
    refine Finset.card_le_card_of_injOn (fun p ↦ (cast p.1, cast p.2)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, L₁', R₁',
        Finset.mem_map, Function.Embedding.coeFn_mk] at hp ⊢
      exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hns p.1 p.2 hp.2⟩
    · intro p₁ _ p₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext (Fin.castLE_injective (by omega) hEq.1)
        (Fin.castLE_injective (by omega) hEq.2)
  -- Bound 2: E₂.card ≥ m * m - S₁C!
  have hE2 : m * m - S₁C ≤ E₂.card := by
    let D₁C := ((L₁' ×ˢ R₁').filter (fun p ↦ C.part p.1 ≠ C.part p.2)).card
    have hsumSD : S₁C + D₁C = m * m := by
      have h := Finset.card_filter_add_card_filter_not (s := L₁' ×ˢ R₁')
        (fun p ↦ C.part p.1 = C.part p.2)
      rw [Finset.card_product, hL₁'_card, hR₁'_card] at h
      exact h
    suffices hD : D₁C ≤ E₂.card by omega
    refine Finset.card_le_card_of_injOn (fun p ↦ if p.1 < p.2 then p else (p.2, p.1)) ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, L₁', R₁',
        Finset.mem_map, Function.Embedding.coeFn_mk] at hp
      rcases hp.1.1 with ⟨u, hu, rfl⟩
      rcases hp.1.2 with ⟨v, hv, rfl⟩
      dsimp only
      have hne : cast u ≠ cast v := by
        intro hEq
        have huv : u = v := Fin.castLE_injective (by omega) hEq
        subst huv
        exact (Finset.mem_sdiff.1 hv).2 hu
      have hblk : blockOf m (cast u) = blockOf m (cast v) := by
        unfold blockOf; simp only [cast, Fin.val_castLE]
        rw [Nat.div_eq_of_lt u.isLt, Nat.div_eq_of_lt v.isLt]
      by_cases hlt : cast u < cast v
      · simp only [hlt, ↓reduceIte, Finset.mem_coe, E₂, E, Finset.mem_filter, mem_orderedPairs,
          disagrees_iff, G, threeBlockGraph]
        refine ⟨⟨trivial, ?_⟩, v.isLt⟩
        simp [hne, hblk, hp.2]
      · have hgt : cast v < cast u := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        simp only [hlt, ↓reduceIte, Finset.mem_coe, E₂, E, Finset.mem_filter, mem_orderedPairs,
          disagrees_iff, G, threeBlockGraph]
        refine ⟨⟨hgt, ?_⟩, u.isLt⟩
        simp [hne.symm, hblk.symm, hp.2.symm]
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, L₁', R₁',
        Finset.mem_map, Function.Embedding.coeFn_mk] at hp₁ hp₂
      have hdisjLR : Disjoint L₁' R₁' := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [L₁', R₁', Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx1 with ⟨u, hu, rfl⟩; rcases hx2 with ⟨v, hv, hEq'⟩
        have huv : v = u := Fin.castLE_injective (by omega) hEq'
        exact (Finset.mem_sdiff.1 hv).2 (huv ▸ hu)
      have hp1L : p₁.1 ∈ L₁' := by
        rcases hp₁.1.1 with ⟨u, hu, h1⟩; exact Finset.mem_map.2 ⟨u, hu, h1⟩
      have hp1R : p₁.2 ∈ R₁' := by
        rcases hp₁.1.2 with ⟨v, hv, h1⟩; exact Finset.mem_map.2 ⟨v, hv, h1⟩
      have hp2L : p₂.1 ∈ L₁' := by
        rcases hp₂.1.1 with ⟨u, hu, h1⟩; exact Finset.mem_map.2 ⟨u, hu, h1⟩
      have hp2R : p₂.2 ∈ R₁' := by
        rcases hp₂.1.2 with ⟨v, hv, h1⟩; exact Finset.mem_map.2 ⟨v, hv, h1⟩
      by_cases h1 : p₁.1 < p₁.2 <;> by_cases h2 : p₂.1 < p₂.2
      · simpa [h1, h2] using hEq
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hEq1 : p₁.1 = p₂.2 := congrArg Prod.fst hEq
        exact (Finset.disjoint_left.1 hdisjLR hp1L (hEq1 ▸ hp2R)).elim
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hEq1 : p₁.2 = p₂.1 := congrArg Prod.fst hEq
        exact (Finset.disjoint_left.1 hdisjLR hp2L (hEq1 ▸ hp1R)).elim
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        exact Prod.ext hEq.2 hEq.1
  -- Bound 3: E₃.card ≥ 4 * S₁C!
  have hE3 : 4 * S₁C ≤ E₃.card := by
    let W := Finset.univ.filter (fun w : Fin (6 * m) ↦ 2 * m ≤ w.val)
    have hWcard : W.card = 4 * m := by
      have hbij : W.card = (Finset.Ico (2 * m) (6 * m)).card := by
        refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
        · intro w hw
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hw ⊢
          exact ⟨hw, w.isLt⟩
        · intro w₁ _ w₂ _ h; exact Fin.ext h
        · intro y hy
          rw [Finset.mem_Ico] at hy
          refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hy.1
      rw [hbij, Nat.card_Ico]; omega
    -- Partition E₃ by (w ∈ W, B ∈ C.parts)!
    have hE3_ge : ∑ w ∈ W, ∑ B ∈ C.parts, min (B ∩ L₁').card (B ∩ R₁').card ≤ E₃.card := by
      have hpart : ∑ w ∈ W, ∑ B ∈ C.parts,
          (E₃.filter (fun p ↦ p.2 = w ∧ p.1 ∈ B)).card ≤ E₃.card := by
        rw [← Finset.sum_product']
        have hdisj_biU : (W ×ˢ C.parts).biUnion
            (fun q ↦ E₃.filter (fun p ↦ p.2 = q.1 ∧ p.1 ∈ q.2)) ⊆ E₃ :=
          Finset.biUnion_subset.2 fun _ _ ↦ Finset.filter_subset _ _
        have hcard_biU := Finset.card_le_card hdisj_biU
        rw [Finset.card_biUnion] at hcard_biU
        · exact hcard_biU
        · intro q₁ hq₁ q₂ hq₂ hne
          change Disjoint (E₃.filter _) (E₃.filter _)
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
          exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1)
            (C.eq_of_mem_parts hq₁.2 hq₂.2 h1.2.2 h2.2.2))
      refine le_trans ?_ hpart
      refine Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun B hB ↦ ?_
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      -- Vertices u ∈ B ∩ L₁' have block 0 and isLeft = true; u ∈ B ∩ R₁' have isLeft = false.
      have hL_prop : ∀ u ∈ B ∩ L₁', u.val < 2 * m ∧ isLeft m L₁ u := by
        intro u hu
        rw [Finset.mem_inter] at hu
        simp only [L₁', Finset.mem_map, Function.Embedding.coeFn_mk] at hu
        rcases hu.2 with ⟨x, hx, rfl⟩
        exact ⟨x.isLt, by simp [isLeft_iff, cast, x.isLt, hx]⟩
      have hR_prop : ∀ u ∈ B ∩ R₁', u.val < 2 * m ∧ ¬ isLeft m L₁ u := by
        intro u hu
        rw [Finset.mem_inter] at hu
        simp only [R₁', Finset.mem_map, Function.Embedding.coeFn_mk] at hu
        rcases hu.2 with ⟨x, hx, rfl⟩
        exact ⟨x.isLt, by simp [isLeft_iff, cast, x.isLt, (Finset.mem_sdiff.1 hx).2]⟩
      have hblk_ne : ∀ u : Fin (6 * m), u.val < 2 * m → blockOf m u ≠ blockOf m w := by
        intro u hu
        unfold blockOf
        have h0 : u.val / (2 * m) = 0 := Nat.div_eq_of_lt hu
        have hge1 : 1 ≤ w.val / (2 * m) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · omega
          · exact Nat.le_div_iff_mul_le (by omega) |>.2 (by omega)
        omega
      -- Helper: inject a subset S ⊆ B (with uniform disagrees with w) into E₃.filter!
      have hinj_side : ∀ S : Finset (Fin (6 * m)),
          (∀ u ∈ S, u ∈ B ∧ u.val < 2 * m ∧ disagrees G C u w) →
          S.card ≤ (E₃.filter (fun p ↦ p.2 = w ∧ p.1 ∈ B)).card := by
        intro S hS
        refine Finset.card_le_card_of_injOn (fun u ↦ (u, w)) ?_ ?_
        · intro u hu
          have ⟨huB, hult, hdis⟩ := hS u hu
          simp only [Finset.mem_coe, E₃, E, Finset.mem_filter, mem_orderedPairs]
          exact ⟨⟨⟨by change u.val < w.val; omega, hdis⟩, hult, hw⟩, trivial, huB⟩
        · intro u₁ _ u₂ _ hEq; exact (Prod.mk.inj hEq).1
      by_cases hwB : w ∈ B
      · -- w ∈ B: C.part u = C.part w for all u ∈ B, so u disagrees with w iff u has opposite side!
        by_cases hwL : isLeft m L₁ w
        · refine (Nat.min_le_right _ _).trans (hinj_side (B ∩ R₁') fun u hu ↦ ?_)
          have ⟨hult, huR⟩ := hR_prop u hu
          have huB : u ∈ B := (Finset.mem_inter.1 hu).1
          refine ⟨huB, hult, ?_⟩
          rw [disagrees_iff]
          have hCe : C.part u = C.part w := by
            rw [C.part_eq_of_mem hB huB, C.part_eq_of_mem hB hwB]
          simp [G, threeBlockGraph, hblk_ne u hult, hwL, huR, hCe]
        · refine (Nat.min_le_left _ _).trans (hinj_side (B ∩ L₁') fun u hu ↦ ?_)
          have ⟨hult, huL⟩ := hL_prop u hu
          have huB : u ∈ B := (Finset.mem_inter.1 hu).1
          refine ⟨huB, hult, ?_⟩
          rw [disagrees_iff]
          have hCe : C.part u = C.part w := by
            rw [C.part_eq_of_mem hB huB, C.part_eq_of_mem hB hwB]
          simp [G, threeBlockGraph, hblk_ne u hult, hwL, huL, hCe]
      · -- w ∉ B: C.part u ≠ C.part w for all u ∈ B, so u disagrees with w iff u has same side!
        by_cases hwL : isLeft m L₁ w
        · refine (Nat.min_le_left _ _).trans (hinj_side (B ∩ L₁') fun u hu ↦ ?_)
          have ⟨hult, huL⟩ := hL_prop u hu
          have huB : u ∈ B := (Finset.mem_inter.1 hu).1
          refine ⟨huB, hult, ?_⟩
          rw [disagrees_iff]
          have hCne : C.part u ≠ C.part w := by
            rw [C.part_eq_of_mem hB huB]
            exact fun h ↦ hwB (h ▸ C.mem_part_self.2 (Finset.mem_univ w))
          have hne : u ≠ w := fun h ↦ by omega
          simp [G, threeBlockGraph, hne, hwL, huL, hCne]
        · refine (Nat.min_le_right _ _).trans (hinj_side (B ∩ R₁') fun u hu ↦ ?_)
          have ⟨hult, huR⟩ := hR_prop u hu
          have huB : u ∈ B := (Finset.mem_inter.1 hu).1
          refine ⟨huB, hult, ?_⟩
          rw [disagrees_iff]
          have hCne : C.part u ≠ C.part w := by
            rw [C.part_eq_of_mem hB huB]
            exact fun h ↦ hwB (h ▸ C.mem_part_self.2 (Finset.mem_univ w))
          have hne : u ≠ w := fun h ↦ by omega
          simp [G, threeBlockGraph, hne, hwL, huR, hCne]
    -- Show S₁C = ∑ B ∈ C.parts, (B ∩ L₁').card * (B ∩ R₁').card!
    have hS₁C_eq : S₁C = ∑ B ∈ C.parts, (B ∩ L₁').card * (B ∩ R₁').card := by
      have hbiU : (L₁' ×ˢ R₁').filter (fun p ↦ C.part p.1 = C.part p.2) =
          C.parts.biUnion (fun B ↦ (B ∩ L₁') ×ˢ (B ∩ R₁')) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hu, hv⟩, hCe⟩
          exact ⟨C.part u, C.part_mem.2 (Finset.mem_univ u),
            ⟨C.mem_part_self.2 (Finset.mem_univ u), hu⟩,
            ⟨hCe ▸ C.mem_part_self.2 (Finset.mem_univ v), hv⟩⟩
        · rintro ⟨B, hB, ⟨huB, huL⟩, ⟨hvB, hvR⟩⟩
          exact ⟨⟨huL, hvR⟩, by rw [C.part_eq_of_mem hB huB, C.part_eq_of_mem hB hvB]⟩
      change ((L₁' ×ˢ R₁').filter (fun p ↦ C.part p.1 = C.part p.2)).card = _
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun B _ ↦ Finset.card_product _ _
      · intro B₁ hB₁ B₂ hB₂ hne
        change Disjoint ((B₁ ∩ L₁') ×ˢ (B₁ ∩ R₁')) ((B₂ ∩ L₁') ×ˢ (B₂ ∩ R₁'))
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_product, Finset.mem_inter] at h1 h2
        exact hne (C.eq_of_mem_parts hB₁ hB₂ h1.1.1 h2.1.1)
    -- Use m * min l r ≥ l * r (since l ≤ m and r ≤ m)!
    have hmin_ge : 4 * S₁C ≤ 4 * m * ∑ B ∈ C.parts, min (B ∩ L₁').card (B ∩ R₁').card := by
      rw [hS₁C_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      have hl : (B ∩ L₁').card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hL₁'_card.le
      have hr : (B ∩ R₁').card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hR₁'_card.le
      have hlr : (B ∩ L₁').card * (B ∩ R₁').card ≤ m * min (B ∩ L₁').card (B ∩ R₁').card := by
        rcases le_total (B ∩ L₁').card (B ∩ R₁').card with h | h
        · rw [min_eq_left h, mul_comm m]; exact Nat.mul_le_mul_left _ hr
        · rw [min_eq_right h]; exact Nat.mul_le_mul_right _ hl
      calc 4 * ((B ∩ L₁').card * (B ∩ R₁').card)
          ≤ 4 * (m * min (B ∩ L₁').card (B ∩ R₁').card) := Nat.mul_le_mul_left 4 hlr
        _ = 4 * m * min (B ∩ L₁').card (B ∩ R₁').card := by ring
    rw [Finset.sum_const, smul_eq_mul, hWcard] at hE3_ge
    exact hmin_ge.trans hE3_ge
  have hS₁_le : S₁C ≤ m * m := by
    calc S₁C ≤ (L₁' ×ˢ R₁').card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m * m := by rw [Finset.card_product, hL₁'_card, hR₁'_card]
  have h2m : 2 * m * m = 2 * (m * m) := by ring
  have h3m : 3 * m * m = 3 * (m * m) := by ring
  change 3 * m * m + 3 * sameClusterCrossLR m L₁ C₁ ≤ cost G C
  omega

/-- **Theorem `thm:max_bound` (deterministic part)** (`main.tex:169-170`):
The competitive ratio of any deterministic online algorithm for `MaxAgree` is at most `0.803`
(in fact at most `19 / 24 < 0.800`). -/
public theorem thm_max_bound_det (A : DetOnlineAlg) (c : ℝ) (hcomp : IsDetCompetitiveMax A c) :
    c ≤ 803 / 1000 := by
  rw [isDetCompetitiveMax_iff] at hcomp
  by_contra hgt
  push Not at hgt
  -- First show by induction on t ≤ 10 that A must merge all of K_t into a single cluster!
  have hall_merged : ∀ t ≤ 10, ∀ u v : Fin t, (A.run t ⊤).part u = (A.run t ⊤).part v := by
    intro t ht
    induction t with
    | zero => intro u; exact Fin.elim0 u
    | succ k ih =>
      have hk : k ≤ 9 := by omega
      have hprev := ih (by omega)
      -- By no_split, all vertices < k are in the same cluster at step k + 1.
      have hcast_eq : ∀ u v : Fin k,
          (A.run (k + 1) ⊤).part u.castSucc = (A.run (k + 1) ⊤).part v.castSucc := by
        intro u v
        have hpre : prefixGraph (⊤ : SimpleGraph (Fin (k + 1))) k (Nat.le_succ k) = ⊤ := by
          ext x y; simp [prefixGraph_adj, Fin.castLE_injective (Nat.le_succ k) |>.ne_iff]
        exact A.no_split ⊤ u v (by rw [hpre]; exact hprev u v)
      -- Show Fin.last k is also in that cluster (if k > 0).
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · intro u v; exact congrArg _ (Fin.ext (by omega))
      · have hlast : (A.run (k + 1) ⊤).part (⟨0, by omega⟩ : Fin (k + 1)) =
            (A.run (k + 1) ⊤).part (Fin.last k) := by
          by_contra hsep
          -- Then profit on K_{k+1} is at most k.choose 2 (every edge to Fin.last k is cut)!
          have hprof_le :
              profit (⊤ : SimpleGraph (Fin (k + 1))) (A.run (k + 1) ⊤) ≤ k.choose 2 := by
            classical
            rw [profit_eq_card_filter, ← card_orderedPairs k]
            have hsub : (orderedPairs (k + 1)).filter
                (fun p ↦ agrees (⊤ : SimpleGraph (Fin (k + 1))) (A.run (k + 1) ⊤) p.1 p.2) ⊆
                (orderedPairs (k + 1)).filter (fun p ↦ p.2.val < k) := by
              intro p hp
              rw [Finset.mem_filter] at hp ⊢
              rw [mem_orderedPairs] at hp
              refine ⟨mem_orderedPairs.2 hp.1, ?_⟩
              by_contra hge
              have hp2 : p.2 = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
              have hp1lt : p.1.val < k := by
                have : p.1.val < p.2.val := hp.1
                omega
              have hne : p.1 ≠ p.2 := ne_of_lt hp.1
              have hag := (agrees_iff _ _ _ _).1 hp.2
              have hpart_eq : (A.run (k + 1) ⊤).part p.1 = (A.run (k + 1) ⊤).part p.2 :=
                hag.1 (by simp [hne])
              have h0p1 : (A.run (k + 1) ⊤).part (⟨0, by omega⟩ : Fin (k + 1)) =
                  (A.run (k + 1) ⊤).part p.1 := hcast_eq ⟨0, hkpos⟩ ⟨p.1.val, hp1lt⟩
              exact hsep (h0p1.trans (hpart_eq.trans (by rw [hp2])))
            have hbij : ((orderedPairs (k + 1)).filter (fun p ↦ p.2.val < k)).card =
                (orderedPairs k).card := by
              refine Finset.card_bij
                (fun p hp ↦
                  (⟨p.1.val, by
                      rw [Finset.mem_filter, mem_orderedPairs] at hp
                      have : p.1.val < p.2.val := hp.1
                      omega⟩,
                   ⟨p.2.val, (Finset.mem_filter.1 hp).2⟩)) ?_ ?_ ?_
              · intro p hp
                rw [Finset.mem_filter, mem_orderedPairs] at hp
                rw [mem_orderedPairs]
                exact hp.1
              · intro p₁ _ p₂ _ hEq
                simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
                exact Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2)
              · intro q hq
                rw [mem_orderedPairs] at hq
                refine ⟨(q.1.castSucc, q.2.castSucc), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
                rw [Finset.mem_filter, mem_orderedPairs]
                exact ⟨hq, q.2.isLt⟩
            exact (Finset.card_le_card hsub).trans hbij.le
          have hopt_top : optProfit (⊤ : SimpleGraph (Fin (k + 1))) = (k + 1).choose 2 := by
            classical
            have h1 := optCost_add_optProfit (⊤ : SimpleGraph (Fin (k + 1)))
            have h0 : optCost (⊤ : SimpleGraph (Fin (k + 1))) = 0 := by
              let Ctop := clusteringOfLabel (fun _ : Fin (k + 1) ↦ ())
              have hle := optCost_le (⊤ : SimpleGraph (Fin (k + 1))) Ctop
              have hc0 : cost (⊤ : SimpleGraph (Fin (k + 1))) Ctop = 0 := by
                rw [cost_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro ⟨u, v⟩ hp
                simp only [mem_orderedPairs, disagrees_iff, SimpleGraph.top_adj, Ctop, ne_eq,
                  part_clusteringOfLabel_eq_iff, not_true_eq_false, iff_false, not_not] at hp ⊢
                exact ne_of_lt hp
              omega
            omega
          have hcompk := hcomp (k + 1) ⊤
          rw [hopt_top] at hcompk
          have hratio : 5 * k.choose 2 ≤ 4 * (k + 1).choose 2 := by
            interval_cases k <;> decide
          have hpos : 0 < (k + 1).choose 2 := Nat.choose_pos (by omega)
          have hprof_r : (profit (⊤ : SimpleGraph (Fin (k + 1))) (A.run (k + 1) ⊤) : ℝ) ≤
              (k.choose 2 : ℝ) := by exact_mod_cast hprof_le
          have hratio_r : 5 * (k.choose 2 : ℝ) ≤ 4 * ((k + 1).choose 2 : ℝ) := by
            exact_mod_cast hratio
          have hpos_r : (0 : ℝ) < ((k + 1).choose 2 : ℝ) := by exact_mod_cast hpos
          nlinarith
        intro u v
        by_cases hu : u.val < k <;> by_cases hv : v.val < k
        · exact hcast_eq ⟨u.val, hu⟩ ⟨v.val, hv⟩
        · have hvlast : v = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hvlast, ← hlast]
          exact hcast_eq ⟨u.val, hu⟩ ⟨0, hkpos⟩
        · have hulast : u = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hulast, ← hlast]
          exact hcast_eq ⟨0, hkpos⟩ ⟨v.val, hv⟩
        · have hulast : u = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
          have hvlast : v = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hulast, hvlast]
  -- Now evaluate A on threeBlockGraph 5 L₁ (30 vertices)!
  let L₁ : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 ↦ u.val < 5)
  have hL₁ : L₁.card = 5 := by decide
  have hS₁ : sameClusterCrossLR 5 L₁ (A.run 10 ⊤) = 25 := by
    classical
    unfold sameClusterCrossLR
    have hfilt : (L₁ ×ˢ (Finset.univ \ L₁)).filter
        (fun p ↦ (A.run 10 ⊤).part p.1 = (A.run 10 ⊤).part p.2) =
        L₁ ×ˢ (Finset.univ \ L₁) := by
      rw [Finset.filter_eq_self]
      intro p _
      exact hall_merged 10 (le_refl 10) p.1 p.2
    rw [hfilt, Finset.card_product, hL₁, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hL₁]
  have hcost_ge := cost_threeBlockGraph_ge 5 L₁ hL₁ (A.run 10 ⊤)
    (A.run 30 (threeBlockGraph 5 L₁)) (by
      intro u v huv
      have hpre := prefixGraph_threeBlockGraph 5 L₁
      exact A.no_split_le (by omega) (threeBlockGraph 5 L₁) u v (by rwa [hpre]))
  rw [hS₁] at hcost_ge
  have hsum := cost_add_profit (threeBlockGraph 5 L₁) (A.run 30 (threeBlockGraph 5 L₁))
  have hopt := optProfit_threeBlockGraph_ge 5 L₁ hL₁
  have hcomp30 := hcomp 30 (threeBlockGraph 5 L₁)
  have hch30 : (6 * 5).choose 2 = 435 := by decide
  rw [hch30] at hsum hopt
  have hprof_le :
      (profit (threeBlockGraph 5 L₁) (A.run 30 (threeBlockGraph 5 L₁)) : ℝ) ≤ 285 := by
    have hnat : profit (threeBlockGraph 5 L₁) (A.run 30 (threeBlockGraph 5 L₁)) ≤ 285 := by omega
    exact_mod_cast hnat
  have hopt_ge : (360 : ℝ) ≤ (optProfit (threeBlockGraph 5 L₁) : ℝ) := by
    exact_mod_cast (by omega : 360 ≤ optProfit (threeBlockGraph 5 L₁))
  nlinarith

/-- Binomial identity for random balanced splits of `Fin (2 * m)`:
for any `m ≥ 1` and distinct `u, v : Fin (2 * m)`, the number of `m`-element subsets `L₁`
containing `u` and not `v` is `(2 * m - 2).choose (m - 1)`, and
`2 * (2 * m - 1) * (2 * (2 * m - 2).choose (m - 1)) = 2 * m * (2 * m).choose m`. -/
private theorem binomial_split_identity (m : ℕ) (hm : 1 ≤ m) :
    (2 * m - 1) * (2 * (2 * m - 2).choose (m - 1)) = m * (2 * m).choose m := by
  have h1 : (2 * m) * (2 * m - 1).choose (m - 1) = m * (2 * m).choose m := by
    have h := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
    have ha : 2 * m - 1 + 1 = 2 * m := by omega
    have hb : m - 1 + 1 = m := by omega
    rw [ha, hb] at h
    linarith
  have h2 : (2 * m - 1) * (2 * m - 2).choose (m - 1) = m * (2 * m - 1).choose m := by
    have h := Nat.add_one_mul_choose_eq (2 * m - 2) (m - 1)
    have ha : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    have hb : m - 1 + 1 = m := by omega
    rw [ha, hb] at h
    linarith
  have hsymm : (2 * m - 1).choose m = (2 * m - 1).choose (m - 1) := by
    have h := Nat.choose_symm (show m ≤ 2 * m - 1 by omega)
    have hsub : 2 * m - 1 - m = m - 1 := by omega
    rw [hsub] at h
    exact h.symm
  rw [hsymm] at h2
  nlinarith

/-- Counting `m`-element subsets `L₁ ⊆ Fin (2 * m)` that separate two distinct vertices `u ≠ v`. -/
private theorem card_powersetCard_separating (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2 * m))
    (huv : u ≠ v) :
    (((Finset.univ : Finset (Fin (2 * m))).powersetCard m).filter
      (fun L₁ ↦ (u ∈ L₁ ∧ v ∉ L₁) ∨ (v ∈ L₁ ∧ u ∉ L₁))).card =
    2 * (2 * m - 2).choose (m - 1) := by
  classical
  let P := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  let S₁ := P.filter (fun L₁ ↦ u ∈ L₁ ∧ v ∉ L₁)
  let S₂ := P.filter (fun L₁ ↦ v ∈ L₁ ∧ u ∉ L₁)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro L h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.2.1
  have hunion : P.filter (fun L₁ ↦ (u ∈ L₁ ∧ v ∉ L₁) ∨ (v ∈ L₁ ∧ u ∉ L₁)) = S₁ ∪ S₂ := by
    ext L; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_one : ∀ a b : Fin (2 * m), a ≠ b →
      (P.filter (fun L₁ ↦ a ∈ L₁ ∧ b ∉ L₁)).card = (2 * m - 2).choose (m - 1) := by
    intro a b hab
    let rem : Finset (Fin (2 * m)) := (Finset.univ.erase a).erase b
    have hrem_card : rem.card = 2 * m - 2 := by
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hbij : (P.filter (fun L₁ ↦ a ∈ L₁ ∧ b ∉ L₁)).card = (rem.powersetCard (m - 1)).card := by
      refine Finset.card_bij (fun L₁ _ ↦ L₁.erase a) ?_ ?_ ?_
      · intro L₁ hL₁
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hL₁
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by rw [Finset.card_erase_of_mem hL₁.2.1, hL₁.1]⟩
        intro x hx
        rw [Finset.mem_erase] at hx
        exact Finset.mem_erase.2 ⟨fun hxb ↦ hL₁.2.2 (hxb ▸ hx.2),
          Finset.mem_erase.2 ⟨hx.1, Finset.mem_univ x⟩⟩
      · intro L₁ hL₁ L₂ hL₂ hEq
        simp only [Finset.mem_filter] at hL₁ hL₂
        rw [← Finset.insert_erase hL₁.2.1, ← Finset.insert_erase hL₂.2.1, hEq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have haT : a ∉ T := fun h ↦ by
          have := hT.1 h
          simp only [rem, Finset.mem_erase] at this
          exact this.2.1 rfl
        have hbT : b ∉ T := fun h ↦ by
          have := hT.1 h
          simp only [rem, Finset.mem_erase] at this
          exact this.1 rfl
        refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨by rw [Finset.card_insert_of_notMem haT, hT.2]; omega,
          Finset.mem_insert_self a T, fun hb ↦ ?_⟩
        rw [Finset.mem_insert] at hb
        rcases hb with hba | hb
        · exact hab hba.symm
        · exact hbT hb
    rw [hbij, Finset.card_powersetCard, hrem_card]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_one u v huv, hcard_one v u huv.symm,
    ← two_mul]

/-- Average of `sameClusterCrossLR m L₁ C₁` over all `m`-element subsets `L₁` of `Fin (2 * m)`:
`∑_{L₁} sameClusterCrossLR m L₁ C₁ = 2 * (2 * m - 2).choose (m - 1) * profit ⊤ C₁`. -/
private theorem sum_sameClusterCrossLR (m : ℕ) (hm : 1 ≤ m) (C₁ : Clustering (2 * m)) :
    ∑ L₁ ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard m, sameClusterCrossLR m L₁ C₁ =
      2 * (2 * m - 2).choose (m - 1) * profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ := by
  classical
  let P := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  let InPairs := (orderedPairs (2 * m)).filter (fun p ↦ C₁.part p.1 = C₁.part p.2)
  have hprof_eq : profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ = InPairs.card := by
    rw [profit_eq_card_filter]
    congr 1; ext p
    rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs, agrees_iff, SimpleGraph.top_adj]
    constructor
    · rintro ⟨hlt, hiff⟩; exact ⟨hlt, hiff.1 (ne_of_lt hlt)⟩
    · rintro ⟨hlt, hEq⟩; exact ⟨hlt, by simp [ne_of_lt hlt, hEq]⟩
  -- For each L₁, sameClusterCrossLR m L₁ C₁ = #{p ∈ InPairs | p separated by L₁}.
  have hL₁_eq : ∀ L₁ ∈ P, sameClusterCrossLR m L₁ C₁ =
      (InPairs.filter (fun p ↦ (p.1 ∈ L₁ ∧ p.2 ∉ L₁) ∨ (p.2 ∈ L₁ ∧ p.1 ∉ L₁))).card := by
    intro L₁ _
    unfold sameClusterCrossLR
    refine Finset.card_bij (fun p _ ↦ if p.1 < p.2 then p else (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hp
      have hne : p.1 ≠ p.2 := fun h ↦ hp.1.2 (h ▸ hp.1.1)
      by_cases hlt : p.1 < p.2
      · simp only [hlt, ↓reduceIte]
        rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs]
        exact ⟨⟨hlt, hp.2⟩, Or.inl hp.1⟩
      · have hgt : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        simp only [hlt, ↓reduceIte]
        rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs]
        exact ⟨⟨hgt, hp.2.symm⟩, Or.inr hp.1⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hp₁ hp₂
      by_cases h1 : p₁.1 < p₁.2 <;> by_cases h2 : p₂.1 < p₂.2
      · simpa [h1, h2] using hEq
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hEq1 : p₁.1 = p₂.2 := congrArg Prod.fst hEq
        exact (hp₂.1.2 (hEq1 ▸ hp₁.1.1)).elim
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hEq1 : p₁.2 = p₂.1 := congrArg Prod.fst hEq
        exact (hp₁.1.2 (hEq1 ▸ hp₂.1.1)).elim
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        exact Prod.ext hEq.2 hEq.1
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hp
      rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨p, ?_, by simp [hp.1.1]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        exact ⟨⟨h1, h2⟩, hp.1.2⟩
      · have hnot : ¬ (p.2 < p.1) := lt_asymm hp.1.1
        refine ⟨(p.2, p.1), ?_, by simp [hnot]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        exact ⟨⟨h1, h2⟩, hp.1.2.symm⟩
  calc ∑ L₁ ∈ P, sameClusterCrossLR m L₁ C₁
      = ∑ L₁ ∈ P, ∑ p ∈ InPairs,
          if (p.1 ∈ L₁ ∧ p.2 ∉ L₁) ∨ (p.2 ∈ L₁ ∧ p.1 ∉ L₁) then 1 else 0 := by
        refine Finset.sum_congr rfl fun L₁ hL₁ ↦ by
          rw [hL₁_eq L₁ hL₁, Finset.card_filter]
    _ = ∑ p ∈ InPairs, ∑ L₁ ∈ P,
          if (p.1 ∈ L₁ ∧ p.2 ∉ L₁) ∨ (p.2 ∈ L₁ ∧ p.1 ∉ L₁) then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ InPairs, (2 * (2 * m - 2).choose (m - 1)) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.card_filter]
        rw [Finset.mem_filter, mem_orderedPairs] at hp
        exact card_powersetCard_separating m hm p.1 p.2 (ne_of_lt hp.1)
    _ = InPairs.card * (2 * (2 * m - 2).choose (m - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (2 * m - 2).choose (m - 1) * profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ := by
        rw [hprof_eq, mul_comm]

/-- **Theorem `thm:max_bound` (randomized part)** (`main.tex:167-168`):
The competitive ratio of any randomized online algorithm for `MaxAgree` is at most `0.834`
(proved `≤ 998 / 1197 < 0.834` via Yao's Min-Max Theorem `thm_yao` on `m = 100`). -/
public theorem thm_max_bound_rand (R : RandOnlineAlg) (c : ℝ) (hcomp : IsCompetitiveMax R c) :
    c ≤ 834 / 1000 := by
  classical
  let m : ℕ := 100
  let P := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  have hPcard : P.card = (2 * m).choose m := by
    simp [P, Finset.card_powersetCard]
  have hPpos : 0 < P.card := by
    rw [hPcard]
    exact Nat.choose_pos (by omega)
  let ι := Option { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P }
  let w : ι → ENNReal
    | none => (3 : ENNReal) / 5
    | some _ => ((2 : ENNReal) / 5) / (P.card : ENNReal)
  have hPne0 : (P.card : ENNReal) ≠ 0 := by exact_mod_cast (ne_of_gt hPpos)
  have hPneTop : (P.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top P.card
  have hcard_sub : (Finset.univ : Finset { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P }).card =
      P.card := Finset.card_univ.trans (Fintype.card_coe P)
  have hw_sum : ∑ i : ι, w i = 1 := by
    rw [Fintype.sum_option]
    simp only [w, Finset.sum_const, hcard_sub, nsmul_eq_mul]
    rw [mul_comm (P.card : ENNReal), ENNReal.div_mul_cancel hPne0 hPneTop]
    have hadd : (3 : ENNReal) / 5 + (2 : ENNReal) / 5 = (5 : ENNReal) / 5 := by
      rw [← ENNReal.add_div]; norm_num
    rw [hadd, ENNReal.div_self (by norm_num) (by norm_num)]
  let D : PMF ι := PMF.ofFintype w hw_sum
  let I : ι → GraphInstance
    | none => ⟨2 * m, ⊤⟩
    | some L₁ => ⟨6 * m, threeBlockGraph m L₁.1⟩
  have hDnone : (D none).toReal = 3 / 5 := by
    simp only [D, PMF.ofFintype_apply, w]
    rw [ENNReal.toReal_div]; norm_num
  have hDsome : ∀ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
      (D (some L₁)).toReal = (2 / 5) / (P.card : ℝ) := by
    intro L₁
    simp only [D, PMF.ofFintype_apply, w]
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  -- Lower bound on E_I[optProfit(I)]:
  have hopt_top : optProfit (⊤ : SimpleGraph (Fin (2 * m))) = (2 * m).choose 2 := by
    have h1 := optCost_add_optProfit (⊤ : SimpleGraph (Fin (2 * m)))
    have h0 : optCost (⊤ : SimpleGraph (Fin (2 * m))) = 0 := by
      let Ctop := clusteringOfLabel (fun _ : Fin (2 * m) ↦ ())
      have hle := optCost_le (⊤ : SimpleGraph (Fin (2 * m))) Ctop
      have hc0 : cost (⊤ : SimpleGraph (Fin (2 * m))) Ctop = 0 := by
        rw [cost_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ hp
        simp only [mem_orderedPairs, disagrees_iff, SimpleGraph.top_adj, Ctop, ne_eq,
          part_clusteringOfLabel_eq_iff, not_true_eq_false, iff_false, not_not] at hp ⊢
        exact ne_of_lt hp
      omega
    omega
  have hch200_nat : (2 * m).choose 2 = 19900 := by
    rw [Nat.choose_two_right]; norm_num [m]
  have hch600_nat : (6 * m).choose 2 = 179700 := by
    rw [Nat.choose_two_right]; norm_num [m]
  have hEopt_ge : (71820 : ℝ) ≤ ∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ) := by
    rw [Fintype.sum_option, hDnone]
    simp only [I, hopt_top]
    have hch200 : ((2 * m).choose 2 : ℝ) = 19900 := by exact_mod_cast hch200_nat
    have hch600 : ((6 * m).choose 2 - 3 * m * m : ℕ) = 149700 := by
      rw [hch600_nat]; norm_num [m]
    have hsum_some : (59880 : ℝ) ≤
        ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
          (D (some L₁)).toReal * (optProfit (threeBlockGraph m L₁.1) : ℝ) := by
      have hterm : ∀ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
          ((2 / 5 : ℝ) / (P.card : ℝ)) * 149700 ≤
          (D (some L₁)).toReal * (optProfit (threeBlockGraph m L₁.1) : ℝ) := by
        intro L₁
        rw [hDsome L₁]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hL₁card : L₁.1.card = m := (Finset.mem_powersetCard.1 L₁.2).2
        have hge := optProfit_threeBlockGraph_ge m L₁.1 hL₁card
        rw [hch600] at hge
        exact_mod_cast hge
      calc (59880 : ℝ)
          = (P.card : ℝ) * (((2 / 5 : ℝ) / (P.card : ℝ)) * 149700) := by
            have hPne : (P.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hPpos)
            field_simp; ring
        _ = ∑ _L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
              ((2 / 5 : ℝ) / (P.card : ℝ)) * 149700 := by
            rw [Finset.sum_const, hcard_sub, nsmul_eq_mul]
        _ ≤ ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
              (D (some L₁)).toReal * (optProfit (threeBlockGraph m L₁.1) : ℝ) :=
            Finset.sum_le_sum fun L₁ _ ↦ hterm L₁
    rw [hch200]
    linarith
  have hEopt_pos : 0 < ∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ) := by linarith
  -- Upper bound E_I[profit(A(I))] ≤ 59880 for EVERY deterministic online algorithm A!
  have hdet : ∀ A : DetOnlineAlg,
      (∑ i : ι, (D i).toReal * (profit (I i).2 (A.run (I i).1 (I i).2) : ℝ)) /
        (∑ i : ι, (D i).toReal * (optProfit (I i).2 : ℝ)) ≤ 834 / 1000 := by
    intro A
    let C₁ := A.run (2 * m) ⊤
    have hEalg_le :
        ∑ i : ι, (D i).toReal * (profit (I i).2 (A.run (I i).1 (I i).2) : ℝ) ≤ 59880 := by
      rw [Fintype.sum_option, hDnone]
      simp only [I]
      -- Bound each some L₁ term via cost_threeBlockGraph_ge!
      have hterm : ∀ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
          (profit (threeBlockGraph m L₁.1) (A.run (6 * m) (threeBlockGraph m L₁.1)) : ℝ) ≤
          149700 - 3 * (sameClusterCrossLR m L₁.1 C₁ : ℝ) := by
        intro L₁
        have hL₁card : L₁.1.card = m := (Finset.mem_powersetCard.1 L₁.2).2
        have hcost := cost_threeBlockGraph_ge m L₁.1 hL₁card C₁
          (A.run (6 * m) (threeBlockGraph m L₁.1)) (by
            intro u v huv
            have hpre := prefixGraph_threeBlockGraph m L₁.1
            exact A.no_split_le (by omega) (threeBlockGraph m L₁.1) u v (by rwa [hpre]))
        have hsum := cost_add_profit (threeBlockGraph m L₁.1)
          (A.run (6 * m) (threeBlockGraph m L₁.1))
        rw [hch600_nat] at hsum
        have hnat : profit (threeBlockGraph m L₁.1) (A.run (6 * m) (threeBlockGraph m L₁.1)) +
            3 * sameClusterCrossLR m L₁.1 C₁ ≤ 149700 := by omega
        have hreal :
            (profit (threeBlockGraph m L₁.1) (A.run (6 * m) (threeBlockGraph m L₁.1)) : ℝ) +
            3 * (sameClusterCrossLR m L₁.1 C₁ : ℝ) ≤ 149700 := by exact_mod_cast hnat
        linarith
      -- Sum over all L₁ ∈ P!
      have hsum_S : ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
          (sameClusterCrossLR m L₁.1 C₁ : ℝ) =
          ((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ) *
            (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ) := by
        have hattach :
            ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P }, sameClusterCrossLR m L₁.1 C₁ =
            ∑ L₁ ∈ P, sameClusterCrossLR m L₁ C₁ :=
          Finset.sum_coe_sort P (fun L₁ ↦ sameClusterCrossLR m L₁ C₁)
        have hnat := sum_sameClusterCrossLR m (by omega) C₁
        rw [← hattach] at hnat
        exact_mod_cast hnat
      have havg_ge : (1 / 2 : ℝ) * (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ) ≤
          (1 / (P.card : ℝ)) * ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
            (sameClusterCrossLR m L₁.1 C₁ : ℝ) := by
        rw [hsum_S]
        have hbid := binomial_split_identity m (by omega)
        rw [← hPcard] at hbid
        have hPpos_r : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hPpos
        have hfrac : (1 / 2 : ℝ) ≤ ((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ) / (P.card : ℝ) := by
          rw [le_div_iff₀ hPpos_r]
          have hnat_ineq : P.card ≤ 2 * (2 * (2 * m - 2).choose (m - 1)) := by
            change 199 * (2 * (2 * m - 2).choose (m - 1)) = 100 * P.card at hbid
            omega
          have hreal_ineq : (P.card : ℝ) ≤ 2 * ((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat_ineq
          calc (1 / 2 : ℝ) * (P.card : ℝ)
              ≤ (1 / 2 : ℝ) * (2 * ((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hreal_ineq (by norm_num)
            _ = ((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ) := by ring
        have hprof_nn : (0 : ℝ) ≤ (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ) :=
          Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hfrac hprof_nn
        calc (1 / 2 : ℝ) * (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ)
            ≤ ((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ) / (P.card : ℝ) *
                (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ) := hmul
          _ = (1 / (P.card : ℝ)) * (((2 * (2 * m - 2).choose (m - 1) : ℕ) : ℝ) *
                (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ)) := by ring
      have hsum_some : ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
          (D (some L₁)).toReal *
            (profit (threeBlockGraph m L₁.1) (A.run (6 * m) (threeBlockGraph m L₁.1)) : ℝ) ≤
          59880 - (3 / 5 : ℝ) * (profit (⊤ : SimpleGraph (Fin (2 * m))) C₁ : ℝ) := by
        have h1 : ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
            (D (some L₁)).toReal *
              (profit (threeBlockGraph m L₁.1) (A.run (6 * m) (threeBlockGraph m L₁.1)) : ℝ) ≤
            ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
              ((2 / 5 : ℝ) / (P.card : ℝ)) * (149700 - 3 * (sameClusterCrossLR m L₁.1 C₁ : ℝ)) := by
          refine Finset.sum_le_sum fun L₁ _ ↦ ?_
          rw [hDsome L₁]
          exact mul_le_mul_of_nonneg_left (hterm L₁) (by positivity)
        have h2 : ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
            ((2 / 5 : ℝ) / (P.card : ℝ)) * (149700 - 3 * (sameClusterCrossLR m L₁.1 C₁ : ℝ)) =
            59880 - (6 / 5 : ℝ) * ((1 / (P.card : ℝ)) *
              ∑ L₁ : { L₁ : Finset (Fin (2 * m)) // L₁ ∈ P },
                (sameClusterCrossLR m L₁.1 C₁ : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
            hcard_sub, nsmul_eq_mul]
          have hPne : (P.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hPpos)
          field_simp; ring
        linarith
      linarith
    rw [div_le_iff₀ hEopt_pos]
    linarith
  exact thm_yao D I hEopt_pos (834 / 1000) hdet R c hcomp

/-- **Theorem `thm:max_bound`** (`main.tex:165-171`):
The competitive ratio of any randomized online algorithm for `MaxAgree` is at most `0.834`, and
the competitive ratio of any deterministic online algorithm for `MaxAgree` is at most `0.803`. -/
public theorem thm_max_bound :
    (∀ (R : RandOnlineAlg) (c : ℝ), IsCompetitiveMax R c → c ≤ 834 / 1000) ∧
    (∀ (A : DetOnlineAlg) (c : ℝ), IsDetCompetitiveMax A c → c ≤ 803 / 1000) :=
  ⟨thm_max_bound_rand, thm_max_bound_det⟩

end Papers.arxiv_1001_0920
