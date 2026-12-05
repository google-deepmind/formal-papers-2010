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
public import Papers.arxiv_1001_0920.Greedy

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Online Correlation Clustering: Minimizing Disagreements Online

Formalization of Section 3 (`thm:greedy_min`, `lemma:greedy_WW'`, `lemma:greedy_inequality`,
`thm:greedy_bound`) of Claire Mathieu, Ocan Sankur, and Warren Schudy,
*"Online Correlation Clustering"* (`arXiv:1001.0920`, STACS 2010).

## Main definitions

- `crossPosEdges`: `|Γ⁺(C ∩ W₁, ..., C ∩ W_K)|` for a cluster `C` and clustering `W`.
- `twoCliqueBridgeGraph`: the `2 * m`-vertex two-clique bridge instance for `thm:greedy_bound`.

## Main results

- `lemma_greedy_inequality` (`lemma:greedy_inequality`):
  `|C| ≤ max_i |C ∩ W_i| + 2 * |Γ⁺(C ∩ W₁, ..., C ∩ W_K)|` for every `Greedy` cluster `C`.
- `cost_greedy_le_two_n_add_one_mul_opt` / `thm_greedy_min` (`thm:greedy_min`):
  Algorithm `Greedy` is `(2 * n + 1)`-competitive for `MinDisAgree`.
- `thm_greedy_bound_det`, `thm_greedy_bound_competitive`, `thm_greedy_bound_omega_n`,
  `thm_greedy_bound_rand_unconstrained` (`thm:greedy_bound`): `n - 1 - optCost` and `Ω(n)`
  competitive-ratio lower bounds for `MinDisAgree`.
-/

public section

namespace Papers.arxiv_1001_0920

/-! ### Section 3: Minimizing Disagreements Online (`thm:greedy_min`, `thm:greedy_bound`) -/

/-- Number of positive unordered edges inside `C` whose endpoints lie in different clusters of `W`,
i.e., `|Γ⁺(C ∩ W₁, ..., C ∩ W_K)|` (`main.tex:689-691`). -/
public noncomputable def crossPosEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (W : Clustering n) : ℕ := by
  classical
  exact ((orderedPairs n).filter
    (fun p ↦ p.1 ∈ C ∧ p.2 ∈ C ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)).card

/-- Computing `crossPosEdges` with any `DecidablePred`. -/
public theorem crossPosEdges_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (W : Clustering n)
    [DecidablePred (fun p : Fin n × Fin n ↦
      p.1 ∈ C ∧ p.2 ∈ C ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)] :
    crossPosEdges G C W =
      ((orderedPairs n).filter
        (fun p ↦ p.1 ∈ C ∧ p.2 ∈ C ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)).card := by
  unfold crossPosEdges
  congr 1; ext p; simp

/-- Algebraic inequality for `i₀ ≠ j₀`: if `a i₀` maximizes `a` and `b j₀` maximizes `b` with
`i₀ ≠ j₀`, then
`(a i₀ - a j₀) * (b j₀ - b i₀) ≤ (∑ a)(∑ b) - 2 ∑ aᵢ bᵢ`. -/
private theorem cross_prod_lower_bound {ι : Type*} (s : Finset ι)
    (a b : ι → ℕ) {i₀ j₀ : ι} (hi₀ : i₀ ∈ s) (hj₀ : j₀ ∈ s) (hij : i₀ ≠ j₀)
    (hmaxA : ∀ k ∈ s, a k ≤ a i₀) (hmaxB : ∀ k ∈ s, b k ≤ b j₀) :
    ((a i₀ : ℤ) - (a j₀ : ℤ)) * ((b j₀ : ℤ) - (b i₀ : ℤ)) ≤
      (∑ k ∈ s, (a k : ℤ)) * (∑ k ∈ s, (b k : ℤ)) - 2 * ∑ k ∈ s, (a k : ℤ) * (b k : ℤ) := by
  classical
  let rest := (s.erase i₀).erase j₀
  have hj₀_in : j₀ ∈ s.erase i₀ := Finset.mem_erase.2 ⟨hij.symm, hj₀⟩
  have hsum_split : ∀ f : ι → ℤ,
      ∑ k ∈ s, f k = f i₀ + f j₀ + ∑ k ∈ rest, f k := by
    intro f
    rw [← Finset.add_sum_erase s f hi₀, ← Finset.add_sum_erase (s.erase i₀) f hj₀_in]
    ring
  set Ra : ℤ := ∑ k ∈ rest, (a k : ℤ)
  set Rb : ℤ := ∑ k ∈ rest, (b k : ℤ)
  have hRa0 : 0 ≤ Ra := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  have hRb0 : 0 ≤ Rb := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  have hrest_le : 2 * ∑ k ∈ rest, (a k : ℤ) * (b k : ℤ) ≤ (a i₀ : ℤ) * Rb + (b j₀ : ℤ) * Ra := by
    have h1 : ∑ k ∈ rest, (a k : ℤ) * (b k : ℤ) ≤ ∑ k ∈ rest, (a i₀ : ℤ) * (b k : ℤ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hks : k ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hmaxA k hks)) (Nat.cast_nonneg _)
    have h2 : ∑ k ∈ rest, (a k : ℤ) * (b k : ℤ) ≤ ∑ k ∈ rest, (a k : ℤ) * (b j₀ : ℤ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hks : k ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hmaxB k hks)) (Nat.cast_nonneg _)
    rw [← Finset.mul_sum] at h1
    rw [← Finset.sum_mul] at h2
    linarith
  have hA := hsum_split (fun k ↦ (a k : ℤ))
  have hB := hsum_split (fun k ↦ (b k : ℤ))
  have hAB := hsum_split (fun k ↦ (a k : ℤ) * (b k : ℤ))
  rw [hA, hB, hAB]
  change ((a i₀ : ℤ) - (a j₀ : ℤ)) * ((b j₀ : ℤ) - (b i₀ : ℤ)) ≤
    ((a i₀ : ℤ) + (a j₀ : ℤ) + Ra) * ((b i₀ : ℤ) + (b j₀ : ℤ) + Rb) -
      2 * ((a i₀ : ℤ) * (b i₀ : ℤ) + (a j₀ : ℤ) * (b j₀ : ℤ) +
        ∑ k ∈ rest, (a k : ℤ) * (b k : ℤ))
  have hnonneg : 0 ≤ (a j₀ : ℤ) * Rb + (b i₀ : ℤ) * Ra + Ra * Rb := by
    nlinarith [Nat.cast_nonneg (α := ℤ) (a j₀), Nat.cast_nonneg (α := ℤ) (b i₀)]
  nlinarith

/-- **Lemma `lemma:greedy_inequality`** (`main.tex:694-699`):
For every greedy cluster `C` (created by `Greedy`) and every clustering `W`,
`|C| ≤ max_{Wᵢ ∈ W} |C ∩ Wᵢ| + 2 * |Γ⁺(C ∩ W₁, ..., C ∩ W_K)|`. -/
public theorem lemma_greedy_inequality {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Clustering n) {C : Finset (Fin n)} (hC : IsGreedyCluster G C) :
    C.card ≤ (W.parts.sup fun Wᵢ ↦ (C ∩ Wᵢ).card) + 2 * crossPosEdges G C W := by
  induction hC with
  | singleton v =>
    have hmem : W.part v ∈ W.parts := W.part_mem.2 (Finset.mem_univ v)
    have h1 : 1 ≤ ({v} ∩ W.part v).card := by
      have : v ∈ ({v} : Finset (Fin n)) ∩ W.part v :=
        Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, W.mem_part_self.2 (Finset.mem_univ v)⟩
      exact Finset.card_pos.2 ⟨v, this⟩
    have hle : ({v} ∩ W.part v).card ≤ W.parts.sup (fun Wᵢ ↦ ({v} ∩ Wᵢ).card) :=
      Finset.le_sup (f := fun Wᵢ ↦ ({v} ∩ Wᵢ).card) hmem
    simp only [Finset.card_singleton]
    omega
  | @merge A B hA hB hdisj hgain ihA ihB =>
    classical
    -- Number of positive edges between A and B crossing clusters of W.
    let crossAB := ((A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)).card
    -- Decompose crossPosEdges G (A ∪ B) W ≥ crossPosEdges G A W + crossPosEdges G B W + crossAB.
    have hcross_ge : crossPosEdges G A W + crossPosEdges G B W + crossAB ≤
        crossPosEdges G (A ∪ B) W := by
      rw [crossPosEdges_eq_card_filter, crossPosEdges_eq_card_filter, crossPosEdges_eq_card_filter]
      let EA := (orderedPairs n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)
      let EB := (orderedPairs n).filter
        (fun p ↦ p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)
      let EAB := (orderedPairs n).filter
        (fun p ↦ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)) ∧
          G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)
      have hcard_EAB : EAB.card = crossAB := by
        refine Finset.card_bij (fun p _ ↦ if p.1 ∈ A then p else (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [EAB, Finset.mem_filter, mem_orderedPairs] at hp
          simp only [Finset.mem_filter, Finset.mem_product]
          rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2, hp.2.2.1, hp.2.2.2]
          · have hnotA : p.1 ∉ A := fun h ↦ Finset.disjoint_left.1 hdisj h h1
            simp [hnotA, h1, h2, (G.adj_comm _ _).1 hp.2.2.1, hp.2.2.2.symm]
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [EAB, Finset.mem_filter, mem_orderedPairs] at hp₁ hp₂
          by_cases h1 : p₁.1 ∈ A <;> by_cases h2 : p₂.1 ∈ A
          · simpa [h1, h2] using heq
          · simp only [h1, h2, ↓reduceIte] at heq
            have hlt1 : p₁.1 < p₁.2 := hp₁.1
            have hlt2 : p₂.1 < p₂.2 := hp₂.1
            have hEq1 : p₁.1 = p₂.2 := congrArg Prod.fst heq
            have hEq2 : p₁.2 = p₂.1 := congrArg Prod.snd heq
            rw [hEq1, hEq2] at hlt1
            exact (lt_asymm hlt1 hlt2).elim
          · simp only [h1, h2, ↓reduceIte] at heq
            have hlt1 : p₁.1 < p₁.2 := hp₁.1
            have hlt2 : p₂.1 < p₂.2 := hp₂.1
            have hEq1 : p₁.2 = p₂.1 := congrArg Prod.fst heq
            have hEq2 : p₁.1 = p₂.2 := congrArg Prod.snd heq
            rw [← hEq1, ← hEq2] at hlt2
            exact (lt_asymm hlt1 hlt2).elim
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact Prod.ext heq.2 heq.1
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          have hne : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.1 hdisj hp.1.1 (h ▸ hp.1.2)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨p, ?_, by simp [hp.1.1]⟩
            simp only [EAB, Finset.mem_filter, mem_orderedPairs]
            exact ⟨hlt, Or.inl hp.1, hp.2.1, hp.2.2⟩
          · have hnotA : p.2 ∉ A := fun h ↦ Finset.disjoint_left.1 hdisj h hp.1.2
            refine ⟨(p.2, p.1), ?_, by simp [hnotA]⟩
            simp only [EAB, Finset.mem_filter, mem_orderedPairs]
            exact ⟨hgt, Or.inr ⟨hp.1.2, hp.1.1⟩, (G.adj_comm _ _).1 hp.2.1, hp.2.2.symm⟩
      have hdAB : Disjoint EA EB := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [EA, EB, Finset.mem_filter] at h1 h2
        exact Finset.disjoint_left.1 hdisj h1.2.1 h2.2.1
      have hdEAB : Disjoint (EA ∪ EB) EAB := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [EA, EB, EAB, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, ha1, ha2, _⟩ | ⟨_, hb1, hb2, _⟩
        · rcases h2.2.1 with ⟨_, hb⟩ | ⟨hb, _⟩
          · exact Finset.disjoint_left.1 hdisj ha2 hb
          · exact Finset.disjoint_left.1 hdisj ha1 hb
        · rcases h2.2.1 with ⟨ha, _⟩ | ⟨_, ha⟩
          · exact Finset.disjoint_left.1 hdisj ha hb1
          · exact Finset.disjoint_left.1 hdisj ha hb2
      have hsub : (EA ∪ EB) ∪ EAB ⊆ (orderedPairs n).filter
          (fun p ↦ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2) := by
        intro p hp
        simp only [EA, EB, EAB, Finset.mem_union, Finset.mem_filter, mem_orderedPairs] at hp ⊢
        rcases hp with (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩) | ⟨h1, h2, h3, h4⟩
        · exact ⟨h1, Or.inl h2, Or.inl h3, h4, h5⟩
        · exact ⟨h1, Or.inr h2, Or.inr h3, h4, h5⟩
        · rcases h2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact ⟨h1, Or.inl ha, Or.inr hb, h3, h4⟩
          · exact ⟨h1, Or.inr hb, Or.inl ha, h3, h4⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdEAB, Finset.card_union_of_disjoint hdAB, hcard_EAB] at hle
      exact hle
    -- Upper bound posEdgesBetween G A B ≤ crossAB + ∑ Wᵢ ∈ W.parts, |A ∩ Wᵢ| * |B ∩ Wᵢ|.
    have hpos_le : posEdgesBetween G A B ≤
        crossAB + ∑ Wᵢ ∈ W.parts, (A ∩ Wᵢ).card * (B ∩ Wᵢ).card := by
      rw [posEdgesBetween_eq_card_filter]
      let Same := (A ×ˢ B).filter (fun p ↦ W.part p.1 = W.part p.2)
      have hsub : (A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2) ⊆
          (A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2) ∪ Same := by
        intro p hp
        simp only [Same, Finset.mem_union, Finset.mem_filter] at hp ⊢
        by_cases hW : W.part p.1 = W.part p.2
        · right; exact ⟨hp.1, hW⟩
        · left; exact ⟨hp.1, hp.2, hW⟩
      have hSame : Same.card = ∑ Wᵢ ∈ W.parts, (A ∩ Wᵢ).card * (B ∩ Wᵢ).card := by
        have hbiU : Same = W.parts.biUnion (fun Wᵢ ↦ (A ∩ Wᵢ) ×ˢ (B ∩ Wᵢ)) := by
          ext ⟨u, v⟩
          simp only [Same, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_inter]
          constructor
          · rintro ⟨⟨hu, hv⟩, hW⟩
            exact ⟨W.part u, W.part_mem.2 (Finset.mem_univ u),
              ⟨hu, W.mem_part_self.2 (Finset.mem_univ u)⟩,
              ⟨hv, hW ▸ W.mem_part_self.2 (Finset.mem_univ v)⟩⟩
          · rintro ⟨Wᵢ, hWᵢ, ⟨hu, huW⟩, ⟨hv, hvW⟩⟩
            exact ⟨⟨hu, hv⟩, by rw [W.part_eq_of_mem hWᵢ huW, W.part_eq_of_mem hWᵢ hvW]⟩
        rw [hbiU, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun Wᵢ _ ↦ Finset.card_product _ _
        · intro W₁ hW₁ W₂ hW₂ hne
          change Disjoint ((A ∩ W₁) ×ˢ (B ∩ W₁)) ((A ∩ W₂) ×ˢ (B ∩ W₂))
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_product, Finset.mem_inter] at h1 h2
          exact hne (W.eq_of_mem_parts hW₁ hW₂ h1.1.2 h2.1.2)
      calc ((A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2)).card
          ≤ ((A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2) ∪ Same).card :=
            Finset.card_le_card hsub
        _ ≤ crossAB + Same.card := Finset.card_union_le _ _
        _ = crossAB + ∑ Wᵢ ∈ W.parts, (A ∩ Wᵢ).card * (B ∩ Wᵢ).card := by rw [hSame]
    -- Express A.card and B.card as sums over W.parts.
    have hsum_inter : ∀ S : Finset (Fin n), ∑ Wᵢ ∈ W.parts, (S ∩ Wᵢ).card = S.card := by
      intro S
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦
          ⟨W.part u, W.part_mem.2 (Finset.mem_univ u), hu, W.mem_part_self.2 (Finset.mem_univ u)⟩⟩
      · intro W₁ hW₁ W₂ hW₂ hne
        exact (W.disjoint hW₁ hW₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hAB_inter : ∀ Wᵢ ∈ W.parts, ((A ∪ B) ∩ Wᵢ).card = (A ∩ Wᵢ).card + (B ∩ Wᵢ).card := by
      intro Wᵢ _
      rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    have hsup_eq : W.parts.sup (fun Wᵢ ↦ ((A ∪ B) ∩ Wᵢ).card) =
        W.parts.sup (fun Wᵢ ↦ (A ∩ Wᵢ).card + (B ∩ Wᵢ).card) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun Wᵢ hWᵢ ↦ ?_
        rw [hAB_inter Wᵢ hWᵢ]
        exact Finset.le_sup (f := fun Wᵢ ↦ (A ∩ Wᵢ).card + (B ∩ Wᵢ).card) hWᵢ
      · refine Finset.sup_le fun Wᵢ hWᵢ ↦ ?_
        rw [← hAB_inter Wᵢ hWᵢ]
        exact Finset.le_sup (f := fun Wᵢ ↦ ((A ∪ B) ∩ Wᵢ).card) hWᵢ
    rw [Finset.card_union_of_disjoint hdisj, hsup_eq]
    -- Show supA + supB ≤ sup(A+B) + 2 * crossAB!
    set a : Finset (Fin n) → ℕ := fun Wᵢ ↦ (A ∩ Wᵢ).card
    set b : Finset (Fin n) → ℕ := fun Wᵢ ↦ (B ∩ Wᵢ).card
    have hkey : W.parts.sup a + W.parts.sup b ≤
        W.parts.sup (fun Wᵢ ↦ a Wᵢ + b Wᵢ) + 2 * crossAB := by
      rcases W.parts.eq_empty_or_nonempty with hWemp | hWne
      · simp [hWemp]
      · obtain ⟨i₀, hi₀, ha_eq⟩ := Finset.exists_mem_eq_sup W.parts hWne a
        obtain ⟨j₀, hj₀, hb_eq⟩ := Finset.exists_mem_eq_sup W.parts hWne b
        rw [ha_eq, hb_eq]
        set M := W.parts.sup (fun Wᵢ ↦ a Wᵢ + b Wᵢ)
        by_cases hij : i₀ = j₀
        · subst hij
          have hle : a i₀ + b i₀ ≤ M := Finset.le_sup (f := fun Wᵢ ↦ a Wᵢ + b Wᵢ) hi₀
          omega
        · by_cases hd : a i₀ + b j₀ ≤ M
          · omega
          · have hMi₀ : a i₀ + b i₀ ≤ M := Finset.le_sup (f := fun Wᵢ ↦ a Wᵢ + b Wᵢ) hi₀
            have hMj₀ : a j₀ + b j₀ ≤ M := Finset.le_sup (f := fun Wᵢ ↦ a Wᵢ + b Wᵢ) hj₀
            have hmaxA : ∀ k ∈ W.parts, a k ≤ a i₀ := fun k hk ↦
              ha_eq ▸ Finset.le_sup (f := a) hk
            have hmaxB : ∀ k ∈ W.parts, b k ≤ b j₀ := fun k hk ↦
              hb_eq ▸ Finset.le_sup (f := b) hk
            have hprod := cross_prod_lower_bound W.parts a b hi₀ hj₀ hij hmaxA hmaxB
            have hsumA : (∑ k ∈ W.parts, (a k : ℤ)) = (A.card : ℤ) := by
              exact_mod_cast hsum_inter A
            have hsumB : (∑ k ∈ W.parts, (b k : ℤ)) = (B.card : ℤ) := by
              exact_mod_cast hsum_inter B
            rw [hsumA, hsumB] at hprod
            have hgain_eq := gain_eq_two_mul_pos_sub G hdisj
            have hcross_lb : (A.card : ℤ) * (B.card : ℤ) -
                2 * ∑ k ∈ W.parts, (a k : ℤ) * (b k : ℤ) < 2 * (crossAB : ℤ) := by
              have hpos_z : (posEdgesBetween G A B : ℤ) ≤
                  (crossAB : ℤ) + ∑ k ∈ W.parts, (a k : ℤ) * (b k : ℤ) := by
                exact_mod_cast hpos_le
              linarith
            set d : ℤ := (a i₀ : ℤ) + (b j₀ : ℤ) - (M : ℤ)
            have hd_pos : 1 ≤ d := by omega
            have ha_diff : d ≤ (a i₀ : ℤ) - (a j₀ : ℤ) := by omega
            have hb_diff : d ≤ (b j₀ : ℤ) - (b i₀ : ℤ) := by omega
            have hsq : d ≤ ((a i₀ : ℤ) - (a j₀ : ℤ)) * ((b j₀ : ℤ) - (b i₀ : ℤ)) := by
              nlinarith
            omega
    change A.card + B.card ≤
      W.parts.sup (fun Wᵢ ↦ a Wᵢ + b Wᵢ) + 2 * crossPosEdges G (A ∪ B) W
    omega

/-- **Theorem `thm:greedy_min`** (`main.tex:674-677`, proof `main.tex:702-729`):
Any greedy clustering `C` (in particular `greedyAlg.run n G`) satisfies
`cost G C ≤ (2 * n + 1) * optCost G`. -/
public theorem cost_greedy_le_two_n_add_one_mul_opt {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Clustering n) (hC : IsGreedyClustering G C) :
    cost G C ≤ (2 * n + 1) * optCost G := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cost G C ≤ 0 := cost_le_choose_two G C
    omega
  · let W := exactOpt G
    have hWne : W.parts.Nonempty := by
      have : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      exact ⟨W.part ⟨0, hn⟩, W.part_mem.2 this⟩
    -- Choose a leader Wᵢ ∈ W.parts maximizing |A ∩ Wᵢ| for each cluster A ∈ C.parts.
    have hex_leader : ∀ A : Finset (Fin n),
        ∃ L ∈ W.parts, (A ∩ L).card = W.parts.sup (fun Wᵢ ↦ (A ∩ Wᵢ).card) := fun A ↦
      Finset.exists_mem_eq_sup W.parts hWne (fun Wᵢ ↦ (A ∩ Wᵢ).card) |>
        fun ⟨L, hL, hEq⟩ ↦ ⟨L, hL, hEq.symm⟩
    let leader : Finset (Fin n) → Finset (Fin n) := fun A ↦ Classical.choose (hex_leader A)
    have hleader_mem : ∀ A, leader A ∈ W.parts := fun A ↦ (Classical.choose_spec (hex_leader A)).1
    have hleader_max : ∀ A, (A ∩ leader A).card = W.parts.sup (fun Wᵢ ↦ (A ∩ Wᵢ).card) :=
      fun A ↦ (Classical.choose_spec (hex_leader A)).2
    -- Form C' by merging all clusters of C sharing the same leader.
    let C' := clusteringOfLabel (fun v : Fin n ↦ leader (C.part v))
    have hcoarsen : ∀ u v : Fin n, C.part u = C.part v → C'.part u = C'.part v := by
      intro u v huv
      rw [part_clusteringOfLabel_eq_iff, huv]
    have hcost_le : cost G C ≤ cost G C' :=
      cost_le_of_coarsening_nonpos_gain G C C' hcoarsen ((isGreedyClustering_iff G C).1 hC).2
    -- Construct injection φ : C'.parts → W.parts sending each merged cluster back to its leader.
    have hex_phi : ∀ B : Finset (Fin n),
        B ∈ C'.parts → ∃ L ∈ W.parts, ∀ u ∈ B, leader (C.part u) = L := by
      intro B hB
      obtain ⟨u₀, hu₀⟩ := C'.nonempty_of_mem_parts hB
      refine ⟨leader (C.part u₀), hleader_mem _, fun u hu ↦ ?_⟩
      have hEq : C'.part u = C'.part u₀ := by
        rw [C'.part_eq_of_mem hB hu, C'.part_eq_of_mem hB hu₀]
      exact (part_clusteringOfLabel_eq_iff _ u u₀).1 hEq
    let φ : Finset (Fin n) → Finset (Fin n) := fun B ↦
      if hB : B ∈ C'.parts then Classical.choose (hex_phi B hB) else ∅
    have hφ_mem : ∀ B ∈ C'.parts, φ B ∈ W.parts := by
      intro B hB
      simp only [φ, hB, ↓reduceDIte]
      exact (Classical.choose_spec (hex_phi B hB)).1
    have hφ_eq : ∀ B (hB : B ∈ C'.parts), ∀ u ∈ B, leader (C.part u) = φ B := by
      intro B hB u hu
      simp only [φ, hB, ↓reduceDIte]
      exact (Classical.choose_spec (hex_phi B hB)).2 u hu
    have hφ_inj : Set.InjOn φ (C'.parts : Set (Finset (Fin n))) := by
      intro B₁ hB₁ B₂ hB₂ hEq
      obtain ⟨u₁, hu₁⟩ := C'.nonempty_of_mem_parts hB₁
      obtain ⟨u₂, hu₂⟩ := C'.nonempty_of_mem_parts hB₂
      have hl : leader (C.part u₁) = leader (C.part u₂) := by
        rw [hφ_eq B₁ hB₁ u₁ hu₁, hφ_eq B₂ hB₂ u₂ hu₂, hEq]
      have hp : C'.part u₁ = C'.part u₂ := (part_clusteringOfLabel_eq_iff _ u₁ u₂).2 hl
      rw [← C'.part_eq_of_mem hB₁ hu₁, ← C'.part_eq_of_mem hB₂ hu₂, hp]
    -- Apply Lemma lemma:greedy_WW'.
    have hWW' := lemma_greedy_WW' G W C' φ hφ_mem hφ_inj
    -- Show ∑ B ∈ C'.parts, (B \ φ B).card = ∑ A ∈ C.parts, (A \ leader A).card!
    have hsdiff_eq : ∑ B ∈ C'.parts, (B \ φ B).card = ∑ A ∈ C.parts, (A \ leader A).card := by
      have hLHS : (C'.parts.biUnion (fun B ↦ B \ φ B)).card = ∑ B ∈ C'.parts, (B \ φ B).card := by
        refine Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦ ?_
        exact (C'.disjoint hB₁ hB₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
      have hRHS : (C.parts.biUnion (fun A ↦ A \ leader A)).card =
          ∑ A ∈ C.parts, (A \ leader A).card := by
        refine Finset.card_biUnion fun A₁ hA₁ A₂ hA₂ hne ↦ ?_
        exact (C.disjoint hA₁ hA₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
      rw [← hLHS, ← hRHS]
      congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨B, hB, huB, huNot⟩
        refine ⟨C.part u, C.part_mem.2 (Finset.mem_univ u),
          C.mem_part_self.2 (Finset.mem_univ u), ?_⟩
        rwa [hφ_eq B hB u huB]
      · rintro ⟨A, hA, huA, huNot⟩
        refine ⟨C'.part u, C'.part_mem.2 (Finset.mem_univ u),
          C'.mem_part_self.2 (Finset.mem_univ u), ?_⟩
        rw [← hφ_eq (C'.part u) (C'.part_mem.2 (Finset.mem_univ u)) u
          (C'.mem_part_self.2 (Finset.mem_univ u)), C.part_eq_of_mem hA huA]
        exact huNot
    -- Bound ∑ A ∈ C.parts, (A \ leader A).card ≤ 2 * ∑ A ∈ C.parts, crossPosEdges G A W.
    have hsdiff_le : ∑ A ∈ C.parts, (A \ leader A).card ≤
        2 * ∑ A ∈ C.parts, crossPosEdges G A W := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hineq := lemma_greedy_inequality G W (((isGreedyClustering_iff G C).1 hC).1 A hA)
      rw [← hleader_max A] at hineq
      have hsdiff_card : (A \ leader A).card + (A ∩ leader A).card = A.card :=
        Finset.card_sdiff_add_card_inter A (leader A)
      omega
    -- Finally, ∑ A ∈ C.parts, crossPosEdges G A W ≤ cost G W!
    have hcross_le_opt : ∑ A ∈ C.parts, crossPosEdges G A W ≤ cost G W := by
      rw [cost_eq_card_filter]
      let f : Finset (Fin n) → Finset (Fin n × Fin n) := fun A ↦
        (orderedPairs n).filter
          (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2 ∧ W.part p.1 ≠ W.part p.2)
      have hsum : ∑ A ∈ C.parts, crossPosEdges G A W = (C.parts.biUnion f).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun A _ ↦ crossPosEdges_eq_card_filter G A W
        · intro A₁ hA₁ A₂ hA₂ hne
          change Disjoint (f A₁) (f A₂)
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [f, Finset.mem_filter] at h1 h2
          exact Finset.disjoint_left.1 (C.disjoint hA₁ hA₂ hne) h1.2.1 h2.2.1
      rw [hsum]
      refine Finset.card_le_card fun p hp ↦ ?_
      simp only [f, Finset.mem_biUnion, Finset.mem_filter, mem_orderedPairs, disagrees_iff] at hp ⊢
      rcases hp with ⟨_, _, hlt, _, _, hadj, hWne⟩
      exact ⟨hlt, by simp [hadj, hWne]⟩
    have hcostW : cost G W = optCost G := cost_exactOpt G
    rw [hsdiff_eq] at hWW'
    have h1 : cost G C' ≤ cost G W + n * (2 * cost G W) := by
      have hmul : ∑ A ∈ C.parts, (A \ leader A).card ≤ 2 * cost G W := by omega
      have hWW'_n : (cost G C' : ℤ) - (cost G W : ℤ) ≤ (n : ℤ) * ((2 * cost G W : ℕ) : ℤ) := by
        calc (cost G C' : ℤ) - (cost G W : ℤ)
            ≤ (n : ℤ) * (∑ A ∈ C.parts, (A \ leader A).card : ℕ) := hWW'
          _ ≤ (n : ℤ) * ((2 * cost G W : ℕ) : ℤ) := by
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmul) (Nat.cast_nonneg n)
      have h2 : cost G C' ≤ cost G W + n * (2 * cost G W) := by
        push_cast at hWW'_n
        have h2z : (cost G C' : ℤ) ≤ (cost G W : ℤ) + (n : ℤ) * (2 * (cost G W : ℤ)) := by
          linarith
        exact_mod_cast h2z
      exact h2
    rw [hcostW] at h1
    nlinarith

/-- **Theorem `thm:greedy_min`** (`main.tex:674-677`):
Algorithm `Greedy` is `(2 * n + 1)`-competitive for `MinDisAgree`. -/
public theorem thm_greedy_min :
    IsDetCompetitiveMin greedyAlg (fun n ↦ 2 * (n : ℝ) + 1) := by
  rw [isDetCompetitiveMin_iff]
  intro n G
  have h := cost_greedy_le_two_n_add_one_mul_opt G (greedyAlg.run n G)
    (isGreedyClustering_greedyAlg n G)
  exact_mod_cast h

/-- The `2 * m`-vertex two-clique bridge graph from the proof of `thm:greedy_bound`
(`main.tex:737-745`): clique `A = {0} ∪ {m+1, ..., 2m-1}` of size `m`, clique `B = {1, ..., m}`
of size `m`, with positive bridge edges `(0, 1), ..., (0, k)` and all other edges between `A` and
`B` negative. Its prefix on `Fin (k + 1)` is a complete positive clique `K_{k+1}`. -/
public def twoCliqueBridgeGraph (m k : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u ≠ v ∧
    (((u.val = 0 ∨ m < u.val) ∧ (v.val = 0 ∨ m < v.val)) ∨
     ((1 ≤ u.val ∧ u.val ≤ m) ∧ (1 ≤ v.val ∧ v.val ≤ m)) ∨
     (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ k) ∨
     (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ k))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- The prefix of `twoCliqueBridgeGraph m k` on the first `k + 1` vertices (for `k ≤ m`) is the
complete positive graph `⊤ : SimpleGraph (Fin (k + 1))`. -/
public theorem prefixGraph_twoCliqueBridgeGraph {m k : ℕ} (hk : k ≤ m) (h2m : k + 1 ≤ 2 * m) :
    prefixGraph (twoCliqueBridgeGraph m k) (k + 1) h2m = ⊤ := by
  ext u v
  simp only [prefixGraph_adj, twoCliqueBridgeGraph, SimpleGraph.top_adj, Fin.val_castLE]
  constructor
  · rintro ⟨hne, _⟩; exact fun h ↦ hne (congrArg _ h)
  · intro hne
    refine ⟨fun h ↦ hne (Fin.castLE_injective h2m h), ?_⟩
    by_cases hu : u.val = 0
    · right; right; left; exact ⟨hu, by omega, by omega⟩
    · by_cases hv : v.val = 0
      · right; right; right; exact ⟨hv, by omega, by omega⟩
      · right; left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The offline optimal `MinDisAgree` cost of the complete graph `⊤` is `0`. -/
public theorem optCost_top (n : ℕ) : optCost (⊤ : SimpleGraph (Fin n)) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := optCost_le (⊤ : SimpleGraph (Fin 0)) ⊥
    have h0 := cost_le_choose_two (⊤ : SimpleGraph (Fin 0)) ⊥
    simp only [Nat.choose_zero_succ] at h0
    omega
  · let Ctop := clusteringOfLabel (fun _ : Fin n ↦ ())
    have hle := optCost_le (⊤ : SimpleGraph (Fin n)) Ctop
    have h0 : cost (⊤ : SimpleGraph (Fin n)) Ctop = 0 := by
      rw [cost_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp
      simp only [mem_orderedPairs, disagrees_iff, SimpleGraph.top_adj, Ctop, ne_eq,
        part_clusteringOfLabel_eq_iff, not_true_eq_false, iff_false, not_not] at hp ⊢
      exact ne_of_lt hp
    omega

/-- The offline optimal `MinDisAgree` cost of `twoCliqueBridgeGraph m k` (for `1 ≤ k` and
`k + 1 ≤ m`) equals `k`, proved via `k` edge-disjoint bad triangles `{0, i, m + i}`. -/
public theorem optCost_twoCliqueBridgeGraph {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    optCost (twoCliqueBridgeGraph m k) = k := by
  classical
  let G := twoCliqueBridgeGraph m k
  -- Upper bound: clustering {A, B} has cost k.
  let CAB := clusteringOfLabel (fun v : Fin (2 * m) ↦ decide (v.val = 0 ∨ m < v.val))
  have hub : optCost G ≤ k := by
    refine (optCost_le G CAB).trans ?_
    rw [cost_eq_card_filter]
    have hbij : ((orderedPairs (2 * m)).filter (fun p ↦ disagrees G CAB p.1 p.2)).card ≤ k := by
      have hcard : ((orderedPairs (2 * m)).filter (fun p ↦ disagrees G CAB p.1 p.2)).card ≤
          (Finset.Icc 1 k).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ p.2.val) ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_coe, Finset.mem_filter, mem_orderedPairs, disagrees_iff, CAB,
            ne_eq, part_clusteringOfLabel_eq_iff, G, twoCliqueBridgeGraph, Finset.mem_Icc] at hp ⊢
          have hlt : u.val < v.val := hp.1
          by_cases hu : u.val = 0 ∨ m < u.val <;> by_cases hv : v.val = 0 ∨ m < v.val
          · exfalso; exact hp.2.1 ⟨ne_of_lt hp.1, Or.inl ⟨hu, hv⟩⟩ (by simp [hu, hv])
          · have h1 := hp.2.2 (by simp [hu, hv])
            rcases h1.2 with ⟨_, hbad⟩ | ⟨hbad, _⟩ | ⟨_, hv1, hvk⟩ | ⟨hv0, _⟩
            · exact (hv hbad).elim
            · omega
            · exact ⟨hv1, hvk⟩
            · omega
          · have h1 := hp.2.2 (by simp [hu, hv])
            rcases h1.2 with ⟨hbad, _⟩ | ⟨_, hbad⟩ | ⟨hu0, _⟩ | ⟨_, hu1, huk⟩
            · exact (hu hbad).elim
            · omega
            · omega
            · omega
          · exfalso
            exact hp.2.1 ⟨ne_of_lt hp.1, Or.inr (Or.inl ⟨⟨by omega, by omega⟩,
              ⟨by omega, by omega⟩⟩)⟩ (by simp [hu, hv])
        · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, mem_orderedPairs, disagrees_iff, CAB,
            ne_eq, part_clusteringOfLabel_eq_iff, G, twoCliqueBridgeGraph] at hp₁ hp₂
          have h1 : u₁.val = 0 := by
            by_cases hu : u₁.val = 0 ∨ m < u₁.val <;> by_cases hv : v₁.val = 0 ∨ m < v₁.val
            · exfalso; exact hp₁.2.1 ⟨ne_of_lt hp₁.1, Or.inl ⟨hu, hv⟩⟩ (by simp [hu, hv])
            · have hlt : u₁.val < v₁.val := hp₁.1
              rcases (hp₁.2.2 (by simp [hu, hv])).2 with ⟨_, hb⟩ | ⟨hb, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
              · exact (hv hb).elim
              · omega
              · exact h0
              · omega
            · have hlt : u₁.val < v₁.val := hp₁.1
              rcases (hp₁.2.2 (by simp [hu, hv])).2 with ⟨hb, _⟩ | ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
              · exact (hu hb).elim
              · omega
              · exact h0
              · omega
            · exfalso; exact hp₁.2.1 ⟨ne_of_lt hp₁.1, Or.inr (Or.inl ⟨⟨by omega, by omega⟩,
                ⟨by omega, by omega⟩⟩)⟩ (by simp [hu, hv])
          have h2 : u₂.val = 0 := by
            by_cases hu : u₂.val = 0 ∨ m < u₂.val <;> by_cases hv : v₂.val = 0 ∨ m < v₂.val
            · exfalso; exact hp₂.2.1 ⟨ne_of_lt hp₂.1, Or.inl ⟨hu, hv⟩⟩ (by simp [hu, hv])
            · have hlt : u₂.val < v₂.val := hp₂.1
              rcases (hp₂.2.2 (by simp [hu, hv])).2 with ⟨_, hb⟩ | ⟨hb, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
              · exact (hv hb).elim
              · omega
              · exact h0
              · omega
            · have hlt : u₂.val < v₂.val := hp₂.1
              rcases (hp₂.2.2 (by simp [hu, hv])).2 with ⟨hb, _⟩ | ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
              · exact (hu hb).elim
              · omega
              · exact h0
              · omega
            · exfalso; exact hp₂.2.1 ⟨ne_of_lt hp₂.1, Or.inr (Or.inl ⟨⟨by omega, by omega⟩,
                ⟨by omega, by omega⟩⟩)⟩ (by simp [hu, hv])
          exact Prod.ext (Fin.ext (by change u₁.val = u₂.val; omega)) (Fin.ext heq)
      simpa [Nat.card_Icc] using hcard
    exact hbij
  -- Lower bound: for every clustering C, each of the k edge-disjoint bad triangles {0, i, m+i}
  -- contributes at least 1 disagreement.
  have hlb : k ≤ optCost G := by
    have hspec := cost_exactOpt G
    rw [← hspec]
    set C := exactOpt G
    rw [cost_eq_card_filter]
    have htri : ∀ i : Fin k, ∃ p ∈ (orderedPairs (2 * m)).filter (fun p ↦ disagrees G C p.1 p.2),
        p = (⟨0, by omega⟩, ⟨i.val + 1, by omega⟩) ∨
        p = (⟨0, by omega⟩, ⟨m + i.val + 1, by omega⟩) ∨
        p = (⟨i.val + 1, by omega⟩, ⟨m + i.val + 1, by omega⟩) := by
      intro i
      let v0 : Fin (2 * m) := ⟨0, by omega⟩
      let vi : Fin (2 * m) := ⟨i.val + 1, by omega⟩
      let wi : Fin (2 * m) := ⟨m + i.val + 1, by omega⟩
      by_cases h1 : C.part v0 = C.part vi
      · by_cases h2 : C.part v0 = C.part wi
        · refine ⟨(vi, wi), ?_, Or.inr (Or.inr rfl)⟩
          simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
          refine ⟨by change i.val + 1 < m + i.val + 1; omega, ?_⟩
          have hsame : C.part vi = C.part wi := h1.symm.trans h2
          simp only [hsame, ne_eq, not_true_eq_false, iff_false]
          rintro ⟨_, h⟩; simp [vi, wi] at h; omega
        · refine ⟨(v0, wi), ?_, Or.inr (Or.inl rfl)⟩
          simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
          refine ⟨by change 0 < m + i.val + 1; omega, ?_⟩
          simp only [h2, ne_eq, not_false_eq_true, iff_true]
          exact ⟨by intro h; simp [Fin.ext_iff, v0, wi] at h,
            Or.inl ⟨Or.inl rfl, Or.inr (by simp [wi])⟩⟩
      · refine ⟨(v0, vi), ?_, Or.inl rfl⟩
        simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
        refine ⟨by change 0 < i.val + 1; omega, ?_⟩
        simp only [h1, ne_eq, not_false_eq_true, iff_true]
        exact ⟨by intro h; simp [Fin.ext_iff, v0, vi] at h,
          Or.inr (Or.inr (Or.inl ⟨rfl, by simp [vi], by simp [vi]⟩))⟩
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ ≤ ((orderedPairs (2 * m)).filter (fun p ↦ disagrees G C p.1 p.2)).card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ Classical.choose (htri i)) ?_ ?_
          · intro i _
            exact (Classical.choose_spec (htri i)).1
          · intro i _ j _ heq
            dsimp only at heq
            have hi := (Classical.choose_spec (htri i)).2
            have hj := (Classical.choose_spec (htri j)).2
            rw [heq] at hi
            rcases hi with h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2 <;>
              (rw [h1] at h2; simp only [Prod.mk.injEq, Fin.mk.injEq] at h2;
                exact Fin.ext (by omega))
  exact le_antisymm hub hlb

/-- If a clustering `C` of `twoCliqueBridgeGraph m k` places vertex `0` (`a`) in the same cluster as
some bridge neighbor `b ∈ {1, ..., k}`, then `cost (twoCliqueBridgeGraph m k) C ≥ 2 * m - 1 - k`. -/
public theorem cost_twoCliqueBridgeGraph_ge_of_merged {m k : ℕ} (hkm : k ≤ m)
    (C : Clustering (2 * m)) (b : Fin (2 * m)) (hb1 : 1 ≤ b.val) (hbk : b.val ≤ k)
    (hmerged : C.part ⟨0, by omega⟩ = C.part b) :
    2 * m - 1 - k ≤ cost (twoCliqueBridgeGraph m k) C := by
  classical
  let G := twoCliqueBridgeGraph m k
  let a : Fin (2 * m) := ⟨0, by omega⟩
  -- Every vertex x ∈ {k+1, ..., 2m-1} (cardinality 2m - 1 - k) contributes at least 1 disagreement.
  -- Wait: {k+1, ..., 2m-1} has cardinality (2m - 1) - k = 2m - 1 - k!!
  let S : Finset (Fin (2 * m)) := Finset.univ.filter (fun x ↦ k < x.val)
  have hScard : S.card = 2 * m - 1 - k := by
    have hbij : S.card = (Finset.Ico (k + 1) (2 * m)).card := by
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
        omega
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro y hy
        rw [Finset.mem_Ico] at hy
        refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hbij, Nat.card_Ico]; omega
  -- For every x ∈ S, a < x and b < x, and exactly one of (a, x), (b, x) is positive in G,
  -- so at least one of (a, x), (b, x) is a disagreement of C!
  have hex_dis : ∀ x ∈ S, ∃ p ∈ (orderedPairs (2 * m)).filter (fun p ↦ disagrees G C p.1 p.2),
      (p = (a, x) ∨ p = (b, x)) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hax_lt : a < x := by change 0 < x.val; omega
    have hbx_lt : b < x := by change b.val < x.val; omega
    by_cases hxm : x.val ≤ m
    · -- x ∈ B \ {b_1..b_k}: (b, x) is +, (a, x) is -.
      by_cases hCx : C.part a = C.part x
      · refine ⟨(a, x), ?_, Or.inl rfl⟩
        simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
        refine ⟨hax_lt, ?_⟩
        simp only [hCx, ne_eq, not_true_eq_false, iff_false]
        rintro ⟨_, h⟩; simp [a] at h; omega
      · refine ⟨(b, x), ?_, Or.inr rfl⟩
        simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
        refine ⟨hbx_lt, ?_⟩
        have hCbx : C.part b ≠ C.part x := hmerged ▸ hCx
        simp only [hCbx, ne_eq, not_false_eq_true, iff_true]
        exact ⟨ne_of_lt hbx_lt, Or.inr (Or.inl ⟨⟨hb1, by omega⟩, ⟨by omega, hxm⟩⟩)⟩
    · -- x ∈ A \ {a}: (a, x) is +, (b, x) is -.
      by_cases hCx : C.part a = C.part x
      · refine ⟨(b, x), ?_, Or.inr rfl⟩
        simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
        refine ⟨hbx_lt, ?_⟩
        have hCbx : C.part b = C.part x := hmerged.symm.trans hCx
        simp only [hCbx, ne_eq, not_true_eq_false, iff_false]
        rintro ⟨_, h⟩; omega
      · refine ⟨(a, x), ?_, Or.inl rfl⟩
        simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, G, twoCliqueBridgeGraph]
        refine ⟨hax_lt, ?_⟩
        simp only [hCx, ne_eq, not_false_eq_true, iff_true]
        exact ⟨ne_of_lt hax_lt, Or.inl ⟨Or.inl rfl, Or.inr (by omega)⟩⟩
  rw [cost_eq_card_filter, ← hScard]
  refine Finset.card_le_card_of_injOn
    (fun x ↦ if hx : x ∈ S then Classical.choose (hex_dis x hx) else (a, a)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx
    simp only [hx, ↓reduceDIte]
    exact (Classical.choose_spec (hex_dis x hx)).1
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe] at hx₁ hx₂
    simp only [hx₁, hx₂, ↓reduceDIte] at heq
    have h1 := (Classical.choose_spec (hex_dis x₁ hx₁)).2
    have h2 := (Classical.choose_spec (hex_dis x₂ hx₂)).2
    rw [heq] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (rw [h1] at h2; exact (Prod.mk.inj h2).2)

/-- **Theorem `thm:greedy_bound` (deterministic version)** (`main.tex:731-736`):
For any deterministic online algorithm `A`, any `k ≥ 1`, and any `m ≥ k + 1`, there exists an
instance of size `n ∈ {k + 1, 2 * m}` on which `cost G (A.run n G) ≥ n - 1 - optCost G`
(with `optCost G ∈ {0, k}`). -/
public theorem thm_greedy_bound_det (A : DetOnlineAlg) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    (cost (⊤ : SimpleGraph (Fin (k + 1))) (A.run (k + 1) ⊤) ≥
      (k + 1) - 1 - optCost (⊤ : SimpleGraph (Fin (k + 1)))) ∨
    (cost (twoCliqueBridgeGraph m k) (A.run (2 * m) (twoCliqueBridgeGraph m k)) ≥
      2 * m - 1 - optCost (twoCliqueBridgeGraph m k)) := by
  let a0 : Fin (k + 1) := ⟨0, by omega⟩
  by_cases hmerged : ∃ i : Fin (k + 1), i ≠ a0 ∧
      (A.run (k + 1) ⊤).part a0 = (A.run (k + 1) ⊤).part i
  · right
    obtain ⟨i, hi0, hpart⟩ := hmerged
    rw [optCost_twoCliqueBridgeGraph hk1 hkm]
    have h2m : k + 1 ≤ 2 * m := by omega
    have hpre := prefixGraph_twoCliqueBridgeGraph (by omega : k ≤ m) h2m
    have hns := A.no_split_le h2m (twoCliqueBridgeGraph m k) a0 i (by rwa [hpre])
    have hi1 : 1 ≤ i.val := by
      have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      omega
    exact cost_twoCliqueBridgeGraph_ge_of_merged (by omega) _ (Fin.castLE h2m i) hi1
      (by simp; omega) hns
  · left
    rw [optCost_top]
    push Not at hmerged
    -- Every edge (0, i) for i ∈ {1, ..., k} is cut in A.run (k + 1) ⊤, giving cost ≥ k!
    classical
    rw [cost_eq_card_filter]
    have hcard : k = (Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≠ a0)).card := by
      have h : Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≠ a0) = Finset.univ.erase a0 := by
        ext x; simp [Finset.mem_erase]
      rw [h, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_fin]
      omega
    change k ≤ _
    calc k = (Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≠ a0)).card := hcard
      _ ≤ ((orderedPairs (k + 1)).filter
            (fun p ↦ disagrees (⊤ : SimpleGraph (Fin (k + 1)))
              (A.run (k + 1) ⊤) p.1 p.2)).card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ (a0, i)) ?_ ?_
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_orderedPairs, disagrees_iff, SimpleGraph.top_adj] at hi ⊢
            have hne : a0 ≠ i := hi.symm
            have hlt : a0 < i := by
              have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
              change 0 < i.val; omega
            exact ⟨hlt, by simp [hne, hmerged i hi]⟩
          · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).2

/-- **Theorem `thm:greedy_bound` (competitive randomized version)** (`main.tex:731-736`):
For any `c`-competitive randomized online algorithm `R` for `MinDisAgree`, any `k ≥ 1`, and any
`m ≥ k + 1`, on the `n = 2 * m`-vertex instance `G = twoCliqueBridgeGraph m k` (with
`optCost G = k`), `expectedCost R G ≥ n - 1 - optCost G`. -/
public theorem thm_greedy_bound_competitive (R : RandOnlineAlg) (c : ℕ → ℝ)
    (hcomp : IsCompetitiveMin R c) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    let G := twoCliqueBridgeGraph m k
    expectedCost R G ≥ (2 * m : ℝ) - 1 - (optCost G : ℝ) ∧ optCost G = k := by
  intro G
  rw [isCompetitiveMin_iff] at hcomp
  have hopt : optCost G = k := optCost_twoCliqueBridgeGraph hk1 hkm
  refine ⟨?_, hopt⟩
  -- Since R is c-competitive and optCost ⊤ = 0, every ω in R.dist.support has cost 0 on K_{k+1}.
  have htop_zero : expectedCost R (⊤ : SimpleGraph (Fin (k + 1))) ≤ 0 := by
    have h := hcomp (k + 1) ⊤
    rw [optCost_top] at h
    simpa using h
  have hzero_supp : ∀ ω, R.dist ω ≠ 0 →
      cost (⊤ : SimpleGraph (Fin (k + 1))) ((R.alg ω).run (k + 1) ⊤) = 0 := by
    intro ω hω
    by_contra hne
    have hpos_p : 0 < (R.dist ω).toReal :=
      ENNReal.toReal_pos hω (R.dist.apply_ne_top ω)
    have hpos_c : (0 : ℝ) <
        (cost (⊤ : SimpleGraph (Fin (k + 1))) ((R.alg ω).run (k + 1) ⊤) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hterm_pos : 0 < (R.dist ω).toReal *
        (cost (⊤ : SimpleGraph (Fin (k + 1))) ((R.alg ω).run (k + 1) ⊤) : ℝ) :=
      mul_pos hpos_p hpos_c
    have hle : (R.dist ω).toReal *
        (cost (⊤ : SimpleGraph (Fin (k + 1))) ((R.alg ω).run (k + 1) ⊤) : ℝ) ≤
        expectedCost R (⊤ : SimpleGraph (Fin (k + 1))) := by
      rw [expectedCost_eq_tsum]
      exact Summable.le_tsum (summable_expectedCost R ⊤) ω fun ω' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    linarith
  -- Every ω in R.dist.support must merge 0 and 1 at time k + 1, hence has cost ≥ 2m - 1 - k on G.
  have hpointwise : ∀ ω, (R.dist ω).toReal * ((2 * m - 1 - k : ℕ) : ℝ) ≤
      (R.dist ω).toReal * (cost G ((R.alg ω).run (2 * m) G) : ℝ) := by
    intro ω
    by_cases hω : R.dist ω = 0
    · simp [hω]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hc0 := hzero_supp ω hω
      let a0 : Fin (k + 1) := ⟨0, by omega⟩
      let b1 : Fin (k + 1) := ⟨1, by omega⟩
      have hmerged : ((R.alg ω).run (k + 1) ⊤).part a0 = ((R.alg ω).run (k + 1) ⊤).part b1 := by
        by_contra hne
        classical
        rw [cost_eq_card_filter] at hc0
        have hmem : (a0, b1) ∈ (orderedPairs (k + 1)).filter
            (fun p ↦ disagrees (⊤ : SimpleGraph (Fin (k + 1)))
              ((R.alg ω).run (k + 1) ⊤) p.1 p.2) := by
          simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, SimpleGraph.top_adj]
          refine ⟨by change 0 < 1; omega, ?_⟩
          have hab : a0 ≠ b1 := fun h ↦ by simp [Fin.ext_iff, a0, b1] at h
          simp [hab, hne]
        have := Finset.card_pos.2 ⟨(a0, b1), hmem⟩
        omega
      have h2m : k + 1 ≤ 2 * m := by omega
      have hpre := prefixGraph_twoCliqueBridgeGraph (by omega : k ≤ m) h2m
      have hns := (R.alg ω).no_split_le h2m G a0 b1 (by rwa [hpre])
      have hge := cost_twoCliqueBridgeGraph_ge_of_merged (k := k) (by omega) _ (Fin.castLE h2m b1)
        (by simp [b1]) (by simp only [Fin.val_castLE]; exact hk1) hns
      exact_mod_cast hge
  have hsum_le : ((2 * m - 1 - k : ℕ) : ℝ) ≤ expectedCost R G := by
    rw [expectedCost_eq_tsum]
    calc ((2 * m - 1 - k : ℕ) : ℝ)
        = (∑' ω : R.Coins, (R.dist ω).toReal) * ((2 * m - 1 - k : ℕ) : ℝ) := by
          rw [pmf_tsum_toReal, one_mul]
      _ = ∑' ω : R.Coins, (R.dist ω).toReal * ((2 * m - 1 - k : ℕ) : ℝ) :=
          tsum_mul_right.symm
      _ ≤ ∑' ω : R.Coins, (R.dist ω).toReal * (cost G ((R.alg ω).run (2 * m) G) : ℝ) :=
          ((pmf_toReal_summable R.dist).mul_right _).tsum_le_tsum hpointwise
            (summable_expectedCost R G)
  have hcast : ((2 * m - 1 - k : ℕ) : ℝ) = (2 * m : ℝ) - 1 - (k : ℝ) := by
    have h1 : 1 ≤ 2 * m := by omega
    have h2 : k ≤ 2 * m - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast; ring
  rw [hopt, ← hcast]
  exact hsum_le

/-- **Theorem `thm:greedy_bound` (`Ω(n)` competitive ratio corollary)** (`main.tex:734`):
Any `c`-competitive randomized online algorithm for `MinDisAgree` satisfies `c (2 * m) ≥ 2 * m - 2`
for every `m ≥ 2` (and `c (2 * m + 1) ≥ 2 * m - 2` by adding an isolated vertex, hence
`c n ≥ n - 3` for all `n ≥ 4`). -/
public theorem thm_greedy_bound_omega_n (R : RandOnlineAlg) (c : ℕ → ℝ)
    (hcomp : IsCompetitiveMin R c) {m : ℕ} (hm : 2 ≤ m) :
    (2 * m : ℝ) - 2 ≤ c (2 * m) := by
  have ⟨hge, hopt⟩ := thm_greedy_bound_competitive R c hcomp (k := 1) (le_refl 1) hm
  have hup := (isCompetitiveMin_iff R c).1 hcomp (2 * m) (twoCliqueBridgeGraph m 1)
  rw [hopt] at hge hup
  norm_num at hge hup
  linarith

/-- **Theorem `thm:greedy_bound` (unconstrained randomized version)**:
Even without assuming `IsCompetitiveMin`, for every randomized online algorithm `R`, every `k ≥ 1`,
and every `m ≥ k + 1`, at least one of `⊤ : SimpleGraph (Fin (k + 1))` or
`twoCliqueBridgeGraph m k` incurs expected cost at least `(n - 1 - optCost) / 2`. -/
public theorem thm_greedy_bound_rand_unconstrained (R : RandOnlineAlg) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    (expectedCost R (⊤ : SimpleGraph (Fin (k + 1))) ≥
      (((k + 1 : ℕ) : ℝ) - 1 - (optCost (⊤ : SimpleGraph (Fin (k + 1))) : ℝ)) / 2) ∨
    (expectedCost R (twoCliqueBridgeGraph m k) ≥
      (((2 * m : ℕ) : ℝ) - 1 - (optCost (twoCliqueBridgeGraph m k) : ℝ)) / 2) := by
  classical
  let G₁ : SimpleGraph (Fin (k + 1)) := ⊤
  let G₂ : SimpleGraph (Fin (2 * m)) := twoCliqueBridgeGraph m k
  let P : R.Coins → Prop := fun ω ↦
    cost G₁ ((R.alg ω).run (k + 1) G₁) ≥ k
  let p₁ : ℝ := ∑' ω : R.Coins, if P ω then (R.dist ω).toReal else 0
  let p₂ : ℝ := ∑' ω : R.Coins, if ¬ P ω then (R.dist ω).toReal else 0
  have hsum1 : Summable (fun ω : R.Coins ↦ if P ω then (R.dist ω).toReal else 0) :=
    Summable.of_nonneg_of_le (fun ω ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun ω ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (pmf_toReal_summable R.dist)
  have hsum2 : Summable (fun ω : R.Coins ↦ if ¬ P ω then (R.dist ω).toReal else 0) :=
    Summable.of_nonneg_of_le (fun ω ↦ by by_cases h : P ω <;> simp [h, ENNReal.toReal_nonneg])
      (fun ω ↦ by by_cases h : P ω <;> simp [h, ENNReal.toReal_nonneg])
      (pmf_toReal_summable R.dist)
  have hp_add : p₁ + p₂ = 1 := by
    change (∑' ω, if P ω then (R.dist ω).toReal else 0) +
      (∑' ω, if ¬ P ω then (R.dist ω).toReal else 0) = 1
    rw [← hsum1.tsum_add hsum2]
    have hpt : ∀ ω, (if P ω then (R.dist ω).toReal else 0) +
        (if ¬ P ω then (R.dist ω).toReal else 0) = (R.dist ω).toReal := by
      intro ω; by_cases h : P ω <;> simp [h]
    simp_rw [hpt]
    exact pmf_tsum_toReal R.dist
  have hge1 : p₁ * (k : ℝ) ≤ expectedCost R G₁ := by
    rw [expectedCost_eq_tsum]
    calc p₁ * (k : ℝ)
        = ∑' ω, (if P ω then (R.dist ω).toReal else 0) * (k : ℝ) := tsum_mul_right.symm
      _ ≤ ∑' ω, (R.dist ω).toReal * (cost G₁ ((R.alg ω).run (k + 1) G₁) : ℝ) := by
          refine (hsum1.mul_right (k : ℝ)).tsum_le_tsum ?_ (summable_expectedCost R G₁)
          intro ω
          by_cases hP : P ω
          · simp only [hP, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hP) ENNReal.toReal_nonneg
          · simp only [hP, ↓reduceIte, zero_mul]
            exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hge2 : p₂ * ((2 * m - 1 - k : ℕ) : ℝ) ≤ expectedCost R G₂ := by
    rw [expectedCost_eq_tsum]
    calc p₂ * ((2 * m - 1 - k : ℕ) : ℝ)
        = ∑' ω, (if ¬ P ω then (R.dist ω).toReal else 0) * ((2 * m - 1 - k : ℕ) : ℝ) :=
          tsum_mul_right.symm
      _ ≤ ∑' ω, (R.dist ω).toReal * (cost G₂ ((R.alg ω).run (2 * m) G₂) : ℝ) := by
          refine (hsum2.mul_right _).tsum_le_tsum ?_ (summable_expectedCost R G₂)
          intro ω
          by_cases hP : P ω
          · simp only [hP, not_true_eq_false, ↓reduceIte, zero_mul]
            exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
          · simp only [hP, not_false_eq_true, ↓reduceIte]
            have hdet := thm_greedy_bound_det (R.alg ω) hk1 hkm
            rw [optCost_top, optCost_twoCliqueBridgeGraph hk1 hkm] at hdet
            have h2 : cost G₂ ((R.alg ω).run (2 * m) G₂) ≥ 2 * m - 1 - k := by
              rcases hdet with h1 | h2
              · exfalso; exact hP (by simpa [G₁] using h1)
              · exact h2
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) ENNReal.toReal_nonneg
  have hopt1 : optCost G₁ = 0 := optCost_top (k + 1)
  have hopt2 : optCost G₂ = k := optCost_twoCliqueBridgeGraph hk1 hkm
  have hcast : ((2 * m - 1 - k : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) - 1 - (k : ℝ) := by
    have h1 : 1 ≤ 2 * m := by omega
    have h2 : k ≤ 2 * m - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
  by_cases hp : (1 : ℝ) / 2 ≤ p₁
  · left
    change expectedCost R G₁ ≥ (((k + 1 : ℕ) : ℝ) - 1 - (optCost G₁ : ℝ)) / 2
    rw [hopt1]
    have : (1 / 2 : ℝ) * (k : ℝ) ≤ p₁ * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg k)
    push_cast; linarith
  · right
    change expectedCost R G₂ ≥ (((2 * m : ℕ) : ℝ) - 1 - (optCost G₂ : ℝ)) / 2
    rw [hopt2]
    have hp2 : (1 : ℝ) / 2 ≤ p₂ := by linarith
    have : (1 / 2 : ℝ) * ((2 * m - 1 - k : ℕ) : ℝ) ≤ p₂ * ((2 * m - 1 - k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)
    rw [hcast] at this hge2
    linarith

end Papers.arxiv_1001_0920
