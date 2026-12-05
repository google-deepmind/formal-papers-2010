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

public import Papers.arxiv_1001_0920.DenseForest
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Analytical Lemmas for Algorithm `Dense` (`arXiv:1001.0920`, Section 3.3)

This module formalizes the core analytical lemmas leading to `lemma:delta_cost` (the Main Lemma)
in Mathieu–Sankur–Schudy (`arXiv:1001.0920`, Section 3.3, `main.tex:362-370` and `448-668`):

- `S_set` and `lemma_Si` (`lemma:Si`, `main.tex:448-461`): bounding the vertices in non-singleton
  clusters of `\widehat{OPT}_{i-1}` outside the `⌊1/ε²⌋ - ⌊1/ε⌋` largest clusters.
- `diffPairs` and `gamma` (`γ^{i,j}_B`, Notation, `main.tex:463-468`): square root of the number
  of edges on `[0, min(t_i, t_j))` incident to `B` and classified differently in `OPT'_i` and
  `OPT'_j`.
- `T_set` and `lemma_Ti` (`lemma:Ti`, `main.tex:472-479`): bounding vertices in the top
  `⌊1/ε²⌋ - ⌊1/ε⌋` large clusters of `\widehat{OPT}_{i-1}` not half-contained in any cluster of
  `OPT'_i`.
- `delta_set` (`δ^i(B)`), `lemma_inclusion` (`lemma:inclusion`, `main.tex:498-540`), and
  `lemma_structure_mixed_clusterings` (`lemma:structure_mixed_clusterings`, `main.tex:543-598`).
- `lemma_delta_cost` (`lemma:delta_cost`, `main.tex:362-370`, `616-668`): bounding
  `cost(ℱ_{i-1}) - cost(ℱ_i) ≤ ((4 + 2√3)ε + ε/(1-ε)) t_i t_K`.
-/

namespace Papers.arxiv_1001_0920

public section

/-! ### Helper Combinatorial Inequalities -/

/-- The non-singleton clusters of a clustering `C`, represented as `Finset ℕ` subsets via
`toNatSet`. -/
public def largeNatParts {m : ℕ} (C : Clustering m) : Finset (Finset ℕ) :=
  (natParts C).filter (fun S ↦ 2 ≤ S.card)

/-- Membership characterization for `largeNatParts`. -/
public theorem mem_largeNatParts_iff {m : ℕ} (C : Clustering m) (S : Finset ℕ) :
    S ∈ largeNatParts C ↔ S ∈ natParts C ∧ 2 ≤ S.card := by
  simp [largeNatParts]

/-- Cardinality of `largeNatParts C` equals the cardinality of `largeClusters C`. -/
public theorem card_largeNatParts {m : ℕ} (C : Clustering m) :
    (largeNatParts C).card = (largeClusters C).card := by
  symm
  refine Finset.card_bij (fun A _ ↦ toNatSet A) ?_ ?_ ?_
  · intro A hA
    rw [mem_largeClusters_iff] at hA
    rw [mem_largeNatParts_iff, toNatSet_mem_natParts, card_toNatSet]
    exact hA
  · intro A₁ _ A₂ _ hEq
    exact toNatSet_injective m hEq
  · intro S hS
    rw [mem_largeNatParts_iff, mem_natParts] at hS
    rcases hS with ⟨⟨A, hA, rfl⟩, hcard⟩
    refine ⟨A, (mem_largeClusters_iff C A).2 ⟨hA, by rwa [card_toNatSet] at hcard⟩, rfl⟩

/-- Every cluster in `largeNatParts (hatOptAt k)` is a cluster of `optAt k`. -/
private theorem largeNatParts_hatOptAt_subset_optAt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (hk : k < (updateTimes α τ approx G).length) {S : Finset ℕ}
    (hS : S ∈ largeNatParts (hatOptAt α τ approx G k hk)) :
    S ∈ natParts (optAt α τ approx G k hk) := by
  rw [mem_largeNatParts_iff, mem_natParts] at hS
  rcases hS with ⟨⟨A, hA, rfl⟩, hcard⟩
  rw [toNatSet_mem_natParts]
  have hlarge : A ∈ largeClusters (hatOptAt α τ approx G k hk) :=
    (mem_largeClusters_iff _ _).2 ⟨hA, by rwa [card_toNatSet] at hcard⟩
  exact (lemma_structure1 hα0 hα1 τ approx G k hk).2.2 A hlarge

/-- Splitting a finite set by a decidable predicate partitions its cardinality. -/
private theorem card_filter_add_card_filter_not' {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-! ### The Set `𝒮^i` and Lemma `lemma:Si` (`main.tex:448-461`) -/

/-- The set `𝒮^i` (`main.tex:451-452`): vertices belonging to non-singleton clusters of
`\widehat{OPT}_{i-1}` that are not among its `⌊1/ε²⌋ - ⌊1/ε⌋` largest non-singleton clusters. -/
public noncomputable def S_set (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length) :
    Finset ℕ :=
  let ε := epsOfAlpha α
  let L := largeNatParts (hatOptAt α τ approx G (i - 1) (by omega))
  let top := topKClusters (Nat.floor (1 / ε ^ 2) - Nat.floor (1 / ε)) L
  (L.filter (fun A ↦ A ∉ top)).biUnion id

/-- Membership characterization for `S_set`. -/
public theorem mem_S_set_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (x : ℕ) :
    x ∈ S_set α τ approx G hi0 hi ↔
      ∃ A ∈ largeNatParts (hatOptAt α τ approx G (i - 1) (by omega)),
        A ∉ topKClusters
          (Nat.floor (1 / (epsOfAlpha α) ^ 2) - Nat.floor (1 / epsOfAlpha α))
          (largeNatParts (hatOptAt α τ approx G (i - 1) (by omega))) ∧
        x ∈ A := by
  simp only [S_set, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  exact ⟨fun ⟨A, ⟨h1, h2⟩, hx⟩ ↦ ⟨A, h1, h2, hx⟩, fun ⟨A, h1, h2, hx⟩ ↦ ⟨A, ⟨h1, h2⟩, hx⟩⟩

/-- **Lemma `lemma:Si`** (`main.tex:448-461`):
`|𝒮^i| ≤ (ε / (1 - ε)) * t_{i-1}`, valid for every `α ∈ (0, 1)` without assuming `1/ε ∈ ℕ`. -/
public theorem lemma_Si {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ) (approx : ApproxOpt α)
    {n : ℕ} (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length) :
    ((S_set α τ approx G hi0 hi).card : ℝ) ≤
      (epsOfAlpha α / (1 - epsOfAlpha α)) *
        ((updateTimes α τ approx G)[i - 1]'(by omega) : ℝ) := by
  set ε := epsOfAlpha α
  have hε0 : 0 < ε := epsOfAlpha_pos hα0
  have hε1 : ε < 1 := epsOfAlpha_lt_one hα0 hα1
  set M₁ := Nat.floor (1 / ε)
  set M₂ := Nat.floor (1 / ε ^ 2)
  set Cprev := hatOptAt α τ approx G (i - 1) (by omega)
  set L := largeNatParts Cprev
  set top := topKClusters (M₂ - M₁) L
  set R := L.filter (fun A ↦ A ∉ top)
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    apply Nat.floor_mono
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hε0) hsq
  have hLcard : L.card ≤ M₂ := by
    rw [card_largeNatParts]
    exact (lemma_structure1 hα0 hα1 τ approx G (i - 1) (by omega)).2.1
  have hS_le_sum : (S_set α τ approx G hi0 hi).card ≤ ∑ A ∈ R, A.card := by
    simpa [S_set, R, L, top, M₁, M₂, Cprev, ε] using Finset.card_biUnion_le (s := R) (t := id)
  have hR_card : R.card ≤ M₁ := by
    have htop_sub : top ⊆ L := topKClusters_subset (M₂ - M₁) L
    have hReq : R = L \ top := by
      ext A; simp [R, Finset.mem_sdiff]
    rw [hReq, Finset.card_sdiff_of_subset htop_sub, card_topKClusters]
    omega
  have hA_bound : ∀ A ∈ R,
      (M₂ - M₁ + 1) * A.card ≤ (updateTimes α τ approx G)[i - 1]'(by omega) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    exact card_le_of_not_mem_topKClusters_nat Cprev (Finset.filter_subset _ _) (M₂ - M₁) hA.1 hA.2
  have hnat_bound : (M₂ - M₁ + 1) * (S_set α τ approx G hi0 hi).card ≤
      M₁ * (updateTimes α τ approx G)[i - 1]'(by omega) := by
    calc (M₂ - M₁ + 1) * (S_set α τ approx G hi0 hi).card
        ≤ (M₂ - M₁ + 1) * ∑ A ∈ R, A.card := Nat.mul_le_mul_left _ hS_le_sum
      _ = ∑ A ∈ R, (M₂ - M₁ + 1) * A.card := Finset.mul_sum R _ _
      _ ≤ ∑ _A ∈ R, (updateTimes α τ approx G)[i - 1]'(by omega) := Finset.sum_le_sum hA_bound
      _ = R.card * (updateTimes α τ approx G)[i - 1]'(by omega) := by simp
      _ ≤ M₁ * (updateTimes α τ approx G)[i - 1]'(by omega) := Nat.mul_le_mul_right _ hR_card
  have hreal_bound : ((M₂ - M₁ + 1 : ℕ) : ℝ) * ((S_set α τ approx G hi0 hi).card : ℝ) ≤
      (M₁ : ℝ) * ((updateTimes α τ approx G)[i - 1]'(by omega) : ℝ) := by
    exact_mod_cast hnat_bound
  have hden_pos : (0 : ℝ) < ((M₂ - M₁ + 1 : ℕ) : ℝ) := by positivity
  have h1me_pos : (0 : ℝ) < 1 - ε := by linarith
  -- Key real inequality: M₁ / (M₂ - M₁ + 1) ≤ ε / (1 - ε).
  have hratio : (M₁ : ℝ) / ((M₂ - M₁ + 1 : ℕ) : ℝ) ≤ ε / (1 - ε) := by
    rw [div_le_div_iff₀ hden_pos h1me_pos]
    have hM₁_le : (M₁ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    have hM₂_gt : 1 / ε ^ 2 < (M₂ : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε ^ 2)
    have hsub_cast : ((M₂ - M₁ + 1 : ℕ) : ℝ) = (M₂ : ℝ) - (M₁ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hM₁_le_M₂, Nat.cast_one]
    rw [hsub_cast]
    have h1 : (M₁ : ℝ) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM₁_le hε0.le
      rwa [one_div_mul_cancel hε0.ne'] at this
    have h2 : 1 < ((M₂ : ℝ) + 1) * ε ^ 2 := by
      have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have := mul_lt_mul_of_pos_right hM₂_gt hsq
      rwa [one_div_mul_cancel hsq.ne'] at this
    have hmul : (M₁ : ℝ) * (1 - ε) * ε ≤ ε * ((M₂ : ℝ) - (M₁ : ℝ) + 1) * ε := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hε0
  have hS_div : ((S_set α τ approx G hi0 hi).card : ℝ) ≤
      ((M₁ : ℝ) / ((M₂ - M₁ + 1 : ℕ) : ℝ)) *
        ((updateTimes α τ approx G)[i - 1]'(by omega) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  exact hS_div.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))

/-! ### The Disagreement Metric `γ^{i,j}_B` (Notation, `main.tex:463-468`) -/

/-- Unordered pairs `{u, v}` (`u < v`) on `[0, min(t_i, t_j))` incident to at least one vertex of
`B` that are classified differently by `OPT'_i` and `OPT'_j` (`main.tex:463-468`). -/
public noncomputable def diffPairs (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ) :
    Finset (Fin (min ((updateTimes α τ approx G)[i]'hi) ((updateTimes α τ approx G)[j]'hj)) ×
            Fin (min ((updateTimes α τ approx G)[i]'hi) ((updateTimes α τ approx G)[j]'hj))) := by
  classical
  let tMin := min ((updateTimes α τ approx G)[i]'hi) ((updateTimes α τ approx G)[j]'hj)
  let h1 : tMin ≤ (updateTimes α τ approx G)[i]'hi := Nat.min_le_left _ _
  let h2 : tMin ≤ (updateTimes α τ approx G)[j]'hj := Nat.min_le_right _ _
  exact (orderedPairs tMin).filter fun p ↦
    (p.1.val ∈ B ∨ p.2.val ∈ B) ∧
    ¬ ((optAt α τ approx G i hi).part (Fin.castLE h1 p.1) =
         (optAt α τ approx G i hi).part (Fin.castLE h1 p.2) ↔
       (optAt α τ approx G j hj).part (Fin.castLE h2 p.1) =
         (optAt α τ approx G j hj).part (Fin.castLE h2 p.2))

/-- Membership characterization for `diffPairs`. -/
public theorem mem_diffPairs_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ)
    (p : Fin (min ((updateTimes α τ approx G)[i]'hi) ((updateTimes α τ approx G)[j]'hj)) ×
         Fin (min ((updateTimes α τ approx G)[i]'hi) ((updateTimes α τ approx G)[j]'hj))) :
    p ∈ diffPairs α τ approx G i j hi hj B ↔
      p.1 < p.2 ∧ (p.1.val ∈ B ∨ p.2.val ∈ B) ∧
      ¬ ((optAt α τ approx G i hi).part (Fin.castLE (Nat.min_le_left _ _) p.1) =
           (optAt α τ approx G i hi).part (Fin.castLE (Nat.min_le_left _ _) p.2) ↔
         (optAt α τ approx G j hj).part (Fin.castLE (Nat.min_le_right _ _) p.1) =
           (optAt α τ approx G j hj).part (Fin.castLE (Nat.min_le_right _ _) p.2)) := by
  classical
  simp only [diffPairs, Finset.mem_filter, mem_orderedPairs]

/-- **Notation `γ^{i,j}_B`** (`main.tex:463-468`): square root of the number of edges on
`[0, min(t_i, t_j))` incident to at least one vertex of `B` that are classified differently in
`OPT'_i` and `OPT'_j`. -/
public noncomputable def gamma (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ) : ℝ :=
  Real.sqrt ((diffPairs α τ approx G i j hi hj B).card : ℝ)

/-- `gamma` is nonnegative. -/
public theorem gamma_nonneg (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ) :
    0 ≤ gamma α τ approx G i j hi hj B :=
  Real.sqrt_nonneg _

/-- `(gamma i j B) ^ 2 = (diffPairs i j B).card`. -/
public theorem gamma_sq (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ) :
    (gamma α τ approx G i j hi hj B) ^ 2 = ((diffPairs α τ approx G i j hi hj B).card : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

/-- Symmetry of `diffPairs` cardinality in `i` and `j`. -/
public theorem card_diffPairs_comm (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ) :
    (diffPairs α τ approx G i j hi hj B).card = (diffPairs α τ approx G j i hj hi B).card := by
  have hmin : min ((updateTimes α τ approx G)[i]'hi) ((updateTimes α τ approx G)[j]'hj) =
      min ((updateTimes α τ approx G)[j]'hj) ((updateTimes α τ approx G)[i]'hi) := Nat.min_comm _ _
  refine Finset.card_bij (fun p _ ↦ (Fin.cast hmin p.1, Fin.cast hmin p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_diffPairs_iff] at hp ⊢
    rcases hp with ⟨hlt, hinc, hdiff⟩
    refine ⟨by simpa using hlt, by simpa using hinc, ?_⟩
    intro hiff
    exact hdiff hiff.symm
  · intro p₁ _ p₂ _ hEq
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at hEq
    exact Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2)
  · intro q hq
    refine ⟨(Fin.cast hmin.symm q.1, Fin.cast hmin.symm q.2), ?_, by ext <;> simp⟩
    rw [mem_diffPairs_iff] at hq ⊢
    rcases hq with ⟨hlt, hinc, hdiff⟩
    refine ⟨by simpa using hlt, by simpa using hinc, ?_⟩
    intro hiff
    exact hdiff hiff.symm

/-- Symmetry of `gamma`: `γ^{i,j}_B = γ^{j,i}_B`. -/
public theorem gamma_comm (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (B : Finset ℕ) :
    gamma α τ approx G i j hi hj B = gamma α τ approx G j i hj hi B := by
  unfold gamma
  rw [card_diffPairs_comm]

/-! ### The Set `𝒯^i` and Lemma `lemma:Ti` (`main.tex:472-479`) -/

/-- The set `𝒯^i` (`main.tex:475-477`): vertices of those among the `⌊1/ε²⌋ - ⌊1/ε⌋` largest
non-singleton clusters of `\widehat{OPT}_{i-1}` that are not half-contained in any cluster of
`OPT'_i`. -/
public noncomputable def T_set (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length) :
    Finset ℕ := by
  classical
  let ε := epsOfAlpha α
  let L := largeNatParts (hatOptAt α τ approx G (i - 1) (by omega))
  let top := topKClusters (Nat.floor (1 / ε ^ 2) - Nat.floor (1 / ε)) L
  exact (top.filter fun C ↦ ∀ D ∈ natParts (optAt α τ approx G i hi), ¬ isHalfContained C D).biUnion
    id

/-- Membership characterization for `T_set`. -/
public theorem mem_T_set_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (x : ℕ) :
    x ∈ T_set α τ approx G hi0 hi ↔
      ∃ C ∈ topKClusters
        (Nat.floor (1 / (epsOfAlpha α) ^ 2) - Nat.floor (1 / epsOfAlpha α))
        (largeNatParts (hatOptAt α τ approx G (i - 1) (by omega))),
        (∀ D ∈ natParts (optAt α τ approx G i hi), ¬ isHalfContained C D) ∧ x ∈ C := by
  classical
  simp only [T_set, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  exact ⟨fun ⟨C, ⟨h1, h2⟩, hx⟩ ↦ ⟨C, h1, h2, hx⟩, fun ⟨C, h1, h2, hx⟩ ↦ ⟨C, ⟨h1, h2⟩, hx⟩⟩

/-- Key per-cluster bound for `lemma:Ti`: if a cluster `C ∈ natParts (optAt (i - 1))` is not
half-contained in any cluster of `optAt i`, then `|C| ^ 2 ≤ 4 * (diffPairs (i - 1) i C).card`. -/
private theorem card_sq_le_four_mul_diffPairs_of_not_halfContained (α τ : ℝ) (approx : ApproxOpt α)
    {n : ℕ} (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length) {C : Finset ℕ}
    (hC : C ∈ natParts (optAt α τ approx G (i - 1) (by omega)))
    (hnot : ∀ D ∈ natParts (optAt α τ approx G i hi), ¬ isHalfContained C D) :
    C.card ^ 2 ≤ 4 * (diffPairs α τ approx G (i - 1) i (by omega) hi C).card := by
  classical
  set t1 := (updateTimes α τ approx G)[i - 1]'(by omega)
  set t2 := (updateTimes α τ approx G)[i]'hi
  have ht12 : t1 < t2 := updateTimes_getElem_lt α τ approx G (by omega) hi (by omega)
  set tMin := min t1 t2
  have htMin : tMin = t1 := Nat.min_eq_left ht12.le
  set C' : Finset (Fin tMin) := Finset.univ.filter fun u ↦ u.val ∈ C
  have hC'_card : C'.card = C.card := by
    rw [mem_natParts] at hC
    rcases hC with ⟨C₀, _, rfl⟩
    refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.1 hu).2
    · intro u₁ _ u₂ _ hEq; exact Fin.ext hEq
    · intro x hx
      have hxlt : x < tMin := by rw [htMin]; exact lt_of_mem_toNatSet hx
      exact ⟨⟨x, hxlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  set O1 := optAt α τ approx G (i - 1) (by omega)
  set O2 := optAt α τ approx G i hi
  set h1 : tMin ≤ t1 := Nat.min_le_left t1 t2
  set h2 : tMin ≤ t2 := Nat.min_le_right t1 t2
  -- Pairs in C' × C' separated by O2.
  set P := (C' ×ˢ C').filter fun p ↦ O2.part (Fin.castLE h2 p.1) ≠ O2.part (Fin.castLE h2 p.2)
  set Q := (C' ×ˢ C').filter fun p ↦ O2.part (Fin.castLE h2 p.1) = O2.part (Fin.castLE h2 p.2)
  have hPQ : P.card + Q.card = C'.card ^ 2 := by
    have := card_filter_add_card_filter_not' (C' ×ˢ C')
      (fun p ↦ O2.part (Fin.castLE h2 p.1) = O2.part (Fin.castLE h2 p.2))
    rw [Finset.card_product, ← sq] at this
    linarith
  -- Bound Q.card: 2 * Q.card ≤ C'.card ^ 2.
  have hQ_le : 2 * Q.card ≤ C'.card ^ 2 := by
    let slice : Finset (Fin t2) → Finset (Fin tMin) :=
      fun D ↦ C'.filter fun u ↦ Fin.castLE h2 u ∈ D
    have hQ_sub : Q ⊆ O2.parts.biUnion (fun D ↦ slice D ×ˢ slice D) := by
      intro p hp
      simp only [Q, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_biUnion]
      refine ⟨O2.part (Fin.castLE h2 p.1), O2.part_mem.2 (Finset.mem_univ _), ?_⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.2 ⟨hp.1.1, O2.mem_part_self.2 (Finset.mem_univ _)⟩,
        Finset.mem_filter.2 ⟨hp.1.2, ?_⟩⟩
      rw [hp.2]
      exact O2.mem_part_self.2 (Finset.mem_univ _)
    have hQ_sum : Q.card ≤ ∑ D ∈ O2.parts, (slice D).card ^ 2 := by
      calc Q.card ≤ (O2.parts.biUnion (fun D ↦ slice D ×ˢ slice D)).card :=
            Finset.card_le_card hQ_sub
        _ ≤ ∑ D ∈ O2.parts, (slice D ×ˢ slice D).card := Finset.card_biUnion_le
        _ = ∑ D ∈ O2.parts, (slice D).card ^ 2 := by
            refine Finset.sum_congr rfl fun D _ ↦ by rw [Finset.card_product, sq]
    have hslice_le : ∀ D ∈ O2.parts, 2 * (slice D).card ≤ C'.card := by
      intro D hD
      have hcard_inter : (slice D).card = (C ∩ toNatSet D).card := by
        refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
        · intro u hu
          simp only [slice, C', Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_inter.2 ⟨hu.1, (val_mem_toNatSet D (Fin.castLE h2 u)).2 hu.2⟩
        · intro u₁ _ u₂ _ hEq; exact Fin.ext hEq
        · intro x hx
          rw [Finset.mem_inter] at hx
          rcases (mem_natParts O1 C).1 hC with ⟨C₀, _, hC₀⟩
          have hxlt : x < tMin := by
            rw [htMin]; rw [← hC₀] at hx; exact lt_of_mem_toNatSet hx.1
          refine ⟨⟨x, hxlt⟩, ?_, rfl⟩
          simp only [slice, C', Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hx.1, ?_⟩
          exact (val_mem_toNatSet D ⟨x, lt_of_lt_of_le hxlt h2⟩).1 hx.2
      have hnh := hnot (toNatSet D) ((toNatSet_mem_natParts O2 D).2 hD)
      rw [isHalfContained_iff, not_lt] at hnh
      rw [hcard_inter, hC'_card]
      exact hnh
    have hsum_slice : ∑ D ∈ O2.parts, (slice D).card = C'.card := by
      have hdisj : Set.PairwiseDisjoint (O2.parts : Set (Finset (Fin t2))) slice := by
        intro D₁ hD₁ D₂ hD₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [slice, Finset.mem_filter] at hu₁ hu₂
        exact Finset.disjoint_left.1 (O2.disjoint hD₁ hD₂ hne) hu₁.2 hu₂.2
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext u
      simp only [Finset.mem_biUnion, slice, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hu, _⟩; exact hu
      · intro hu
        exact ⟨O2.part (Fin.castLE h2 u), O2.part_mem.2 (Finset.mem_univ _), hu,
          O2.mem_part_self.2 (Finset.mem_univ _)⟩
    calc 2 * Q.card ≤ 2 * ∑ D ∈ O2.parts, (slice D).card ^ 2 := Nat.mul_le_mul_left 2 hQ_sum
      _ = ∑ D ∈ O2.parts, (2 * (slice D).card) * (slice D).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ ↦ by ring
      _ ≤ ∑ D ∈ O2.parts, C'.card * (slice D).card :=
          Finset.sum_le_sum fun D hD ↦ Nat.mul_le_mul_right _ (hslice_le D hD)
      _ = C'.card * ∑ D ∈ O2.parts, (slice D).card := (Finset.mul_sum _ _ _).symm
      _ = C'.card ^ 2 := by rw [hsum_slice, sq]
  -- Bound P.card ≤ 2 * (diffPairs (i - 1) i C).card.
  have hP_le : P.card ≤ 2 * (diffPairs α τ approx G (i - 1) i (by omega) hi C).card := by
    let P_lt := P.filter fun p ↦ p.1 < p.2
    let P_gt := P.filter fun p ↦ p.2 < p.1
    have hP_union : P = P_lt ∪ P_gt := by
      ext p
      simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hne : p.1 ≠ p.2 := by
          intro hEq
          have hneq := (Finset.mem_filter.1 hp).2
          rw [hEq] at hneq
          exact hneq rfl
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hgt_eq : P_gt.card = P_lt.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, Ne.symm hp.1.2⟩, hp.2⟩
      · intro p₁ _ p₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext hEq.2 hEq.1
      · intro q hq
        refine ⟨(q.2, q.1), ?_, by simp⟩
        simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, Ne.symm hq.1.2⟩, hq.2⟩
    have hP_lt_sub : P_lt ⊆ diffPairs α τ approx G (i - 1) i (by omega) hi C := by
      intro p hp
      simp only [P_lt, P, C', Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp
      rw [mem_diffPairs_iff]
      refine ⟨hp.2, Or.inl hp.1.1.1, ?_⟩
      intro hiff
      apply hp.1.2
      apply hiff.1
      rcases (mem_natParts O1 C).1 hC with ⟨C₀, hC₀parts, hC₀eq⟩
      have hp1 : Fin.castLE h1 p.1 ∈ C₀ := by
        rw [← val_mem_toNatSet, hC₀eq]; exact hp.1.1.1
      have hp2 : Fin.castLE h1 p.2 ∈ C₀ := by
        rw [← val_mem_toNatSet, hC₀eq]; exact hp.1.1.2
      rw [O1.part_eq_of_mem hC₀parts hp1, O1.part_eq_of_mem hC₀parts hp2]
    calc P.card = (P_lt ∪ P_gt).card := by rw [hP_union]
      _ ≤ P_lt.card + P_gt.card := Finset.card_union_le _ _
      _ = 2 * P_lt.card := by omega
      _ ≤ 2 * (diffPairs α τ approx G (i - 1) i (by omega) hi C).card :=
          Nat.mul_le_mul_left 2 (Finset.card_le_card hP_lt_sub)
  rw [← hC'_card]
  omega

/-- **Lemma `lemma:Ti`** (`main.tex:472-479`):
`|𝒯^i| ≤ √6 * ∑_{large C ∈ \widehat{OPT}_{i-1}} γ^{i, i-1}_C`. -/
public theorem lemma_Ti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ) (approx : ApproxOpt α)
    {n : ℕ} (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length) :
    ((T_set α τ approx G hi0 hi).card : ℝ) ≤
      Real.sqrt 6 *
        ∑ C ∈ largeNatParts (hatOptAt α τ approx G (i - 1) (by omega)),
          gamma α τ approx G i (i - 1) hi (by omega) C := by
  classical
  set ε := epsOfAlpha α
  set L := largeNatParts (hatOptAt α τ approx G (i - 1) (by omega))
  set top := topKClusters (Nat.floor (1 / ε ^ 2) - Nat.floor (1 / ε)) L
  set T_cl := top.filter fun C ↦ ∀ D ∈ natParts (optAt α τ approx G i hi), ¬ isHalfContained C D
  have hT_sub_L : T_cl ⊆ L := (Finset.filter_subset _ _).trans (topKClusters_subset _ L)
  have hcard_le : ((T_set α τ approx G hi0 hi).card : ℝ) ≤ ∑ C ∈ T_cl, (C.card : ℝ) := by
    have h1 : (T_set α τ approx G hi0 hi).card ≤ ∑ C ∈ T_cl, C.card := by
      simpa [T_set, T_cl, top, L, ε] using Finset.card_biUnion_le (s := T_cl) (t := id)
    exact_mod_cast h1
  have hterm : ∀ C ∈ T_cl,
      (C.card : ℝ) ≤ Real.sqrt 6 * gamma α τ approx G i (i - 1) hi (by omega) C := by
    intro C hC
    have hCL : C ∈ L := hT_sub_L hC
    have hCopt : C ∈ natParts (optAt α τ approx G (i - 1) (by omega)) :=
      largeNatParts_hatOptAt_subset_optAt hα0 hα1 τ approx G (i - 1) (by omega) hCL
    have hnot : ∀ D ∈ natParts (optAt α τ approx G i hi), ¬ isHalfContained C D :=
      (Finset.mem_filter.1 hC).2
    have hsq_nat :=
      card_sq_le_four_mul_diffPairs_of_not_halfContained α τ approx G hi0 hi hCopt hnot
    have hsq_real : (C.card : ℝ) ^ 2 ≤
        (Real.sqrt 6 * gamma α τ approx G i (i - 1) hi (by omega) C) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), gamma_comm, gamma_sq]
      have h4 : (C.card : ℝ) ^ 2 ≤
          4 * ((diffPairs α τ approx G (i - 1) i (by omega) hi C).card : ℝ) := by
        exact_mod_cast hsq_nat
      have hnn : (0 : ℝ) ≤ ((diffPairs α τ approx G (i - 1) i (by omega) hi C).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt 6 * gamma α τ approx G i (i - 1) hi (by omega) C :=
      mul_nonneg (Real.sqrt_nonneg _) (gamma_nonneg _ _ _ _ _ _ _ _ _)
    nlinarith [sq_nonneg
      ((C.card : ℝ) - Real.sqrt 6 * gamma α τ approx G i (i - 1) hi (by omega) C)]
  calc ((T_set α τ approx G hi0 hi).card : ℝ)
      ≤ ∑ C ∈ T_cl, (C.card : ℝ) := hcard_le
    _ ≤ ∑ C ∈ T_cl, Real.sqrt 6 * gamma α τ approx G i (i - 1) hi (by omega) C :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ C ∈ L, Real.sqrt 6 * gamma α τ approx G i (i - 1) hi (by omega) C :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub_L fun _ _ _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (gamma_nonneg _ _ _ _ _ _ _ _ _)
    _ = Real.sqrt 6 * ∑ C ∈ L, gamma α τ approx G i (i - 1) hi (by omega) C :=
        (Finset.mul_sum _ _ _).symm

/-! ### The Symmetric Difference `δ^i(B)` and Lemma `lemma:inclusion` (`main.tex:491-540`) -/

/-- The clusters of `\widehat{OPT}_{i-1}` that are half-contained in `B`. -/
public noncomputable def halfContainedPrevs (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (B : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact (natParts (hatOptAt α τ approx G (i - 1) (by omega))).filter fun A ↦ isHalfContained A B

/-- The symmetric difference `δ^i(B) = (B ∩ [0, t_{i-1})) Δ ⋃_j A_j` (`main.tex:491-496`),
where `(A_j)_j` are the clusters of `\widehat{OPT}_{i-1}` half-contained in `B`. -/
public noncomputable def delta_set (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (B : Finset ℕ) : Finset ℕ :=
  let B_restr := B.filter (· < (updateTimes α τ approx G)[i - 1]'(by omega))
  symmDiff B_restr ((halfContainedPrevs α τ approx G hi0 hi B).biUnion id)

/-- Membership characterization for `delta_set`. -/
public theorem mem_delta_set_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (B : Finset ℕ) (x : ℕ) :
    x ∈ delta_set α τ approx G hi0 hi B ↔
      ((x ∈ B ∧ x < (updateTimes α τ approx G)[i - 1]'(by omega)) ∧
        ∀ A ∈ natParts (hatOptAt α τ approx G (i - 1) (by omega)),
          isHalfContained A B → x ∉ A) ∨
      ((∃ A ∈ natParts (hatOptAt α τ approx G (i - 1) (by omega)),
          isHalfContained A B ∧ x ∈ A) ∧
        ¬ (x ∈ B ∧ x < (updateTimes α τ approx G)[i - 1]'(by omega))) := by
  classical
  simp only [delta_set, Finset.mem_symmDiff, Finset.mem_filter,
    Finset.mem_biUnion, halfContainedPrevs, id_eq, not_exists, not_and, and_imp]
  tauto

/-- **Lemma `lemma:inclusion`** (`main.tex:498-540`):
Every vertex in `⋃_{C ∈ ℱ_i} (C \ C')` (where `C'` is the extension of `C` to `ℱ_{i-1}`) belongs
to `𝒮^i ∪ 𝒯^i ∪ ⋃_{large B ∈ \widehat{OPT}_i} δ^i(B)`. -/
public theorem lemma_inclusion (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length) :
    ((forestClustering α τ approx G hK i hi).parts.biUnion fun C ↦
      toNatSet (C \ extensionCluster α τ approx G hK hi0 hi C)) ⊆
    S_set α τ approx G hi0 hi ∪ T_set α τ approx G hi0 hi ∪
      (largeNatParts (hatOptAt α τ approx G i hi)).biUnion
        (delta_set α τ approx G hi0 hi) := by
  classical
  intro x hx
  simp only [Finset.mem_biUnion, mem_toNatSet, Finset.mem_sdiff] at hx
  rcases hx with ⟨C, hC, v, ⟨hvC, hvnot⟩, rfl⟩
  have hv_neq : treeRootOf α τ approx G hK (i - 1) (by omega) v ≠
      treeRootOf α τ approx G hK i hi v := by
    intro hEq
    exact hvnot ((mem_extensionCluster_iff α τ approx G hK hi0 hi hC hvC v).2 hEq)
  have hv_lt_prev : v.val < (updateTimes α τ approx G)[i - 1]'(by omega) := by
    by_contra hge
    exact hv_neq (treeRootOf_pred_eq_of_ge α τ approx G hK hi0 hi v (not_lt.1 hge))
  have ht_lt : (updateTimes α τ approx G)[i - 1]'(by omega) <
      (updateTimes α τ approx G)[i]'hi :=
    updateTimes_getElem_lt α τ approx G (by omega) hi (by omega)
  have hv_lt_cur : v.val < (updateTimes α τ approx G)[i]'hi := lt_trans hv_lt_prev ht_lt
  set Hprev := hatOptAt α τ approx G (i - 1) (by omega)
  set Hcur := hatOptAt α τ approx G i hi
  set A := toNatSet (Hprev.part ⟨v.val, hv_lt_prev⟩)
  set B := toNatSet (Hcur.part ⟨v.val, hv_lt_cur⟩)
  have hA_mem : A ∈ natParts Hprev :=
    (toNatSet_mem_natParts Hprev _).2 (Hprev.part_mem.2 (Finset.mem_univ _))
  have hB_mem : B ∈ natParts Hcur :=
    (toNatSet_mem_natParts Hcur _).2 (Hcur.part_mem.2 (Finset.mem_univ _))
  have hvA : v.val ∈ A :=
    (val_mem_toNatSet _ ⟨v.val, hv_lt_prev⟩).2 (Hprev.mem_part_self.2 (Finset.mem_univ _))
  have hvB : v.val ∈ B :=
    (val_mem_toNatSet _ ⟨v.val, hv_lt_cur⟩).2 (Hcur.mem_part_self.2 (Finset.mem_univ _))
  have hnot_hc : ¬ isHalfContained A B := by
    intro hhc
    have hpar : forestParent α τ approx G (i - 1) A = some (i, B) := by
      rw [forestParent_eq_some_iff]
      refine ⟨by omega, by omega, ?_, hhc⟩
      have hidx : i - 1 + 1 = i := by omega
      have : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ < (updateTimes α τ approx G).length)
          (h2 : k₂ < (updateTimes α τ approx G).length),
          B ∈ natParts (hatOptAt α τ approx G k₂ h2) →
          B ∈ natParts (hatOptAt α τ approx G k₁ h1) := by
        intro _ _ hk _ _ h; subst hk; exact h
      exact this hidx _ hi hB_mem
    have h1 := treeRootOf_of_lt α τ approx G hK (by omega) v hv_lt_prev
    have h2 := treeRootOf_of_lt α τ approx G hK hi v hv_lt_cur
    exact hv_neq (h1.trans ((forestRoot_eq_of_parent α τ approx G hpar).trans h2.symm))
  simp only [Finset.mem_union, Finset.mem_biUnion]
  by_cases hBlarge : 2 ≤ B.card
  · -- Case 1: B is large, so v ∈ δ^i(B).
    right
    refine ⟨B, (mem_largeNatParts_iff Hcur B).2 ⟨hB_mem, hBlarge⟩, ?_⟩
    rw [mem_delta_set_iff]
    left
    refine ⟨⟨hvB, hv_lt_prev⟩, fun A' hA' hhc' hvA' ↦ ?_⟩
    have hEq : A' = A := by
      by_contra hne
      exact Finset.disjoint_left.1 (disjoint_natParts Hprev hA' hA_mem hne) hvA' hvA
    exact hnot_hc (hEq ▸ hhc')
  · -- Case 2: B is a singleton {v.val}.
    have hBcard1 : B.card = 1 := by
      have hpos : 0 < B.card := Finset.card_pos.2 ⟨v.val, hvB⟩
      omega
    have hAlarge : 2 ≤ A.card := by
      by_contra hAlt
      have hAcard1 : A.card = 1 := by
        have hpos : 0 < A.card := Finset.card_pos.2 ⟨v.val, hvA⟩
        omega
      have hAsing : A = {v.val} := Finset.card_eq_one.1 hAcard1 |>.elim fun y hy ↦ by
        have : v.val = y := Finset.mem_singleton.1 (hy ▸ hvA)
        rw [hy, this]
      exact hnot_hc (hAsing ▸ (isHalfContained_singleton_iff v.val B).2 hvB)
    have hA_in_L : A ∈ largeNatParts Hprev := (mem_largeNatParts_iff Hprev A).2 ⟨hA_mem, hAlarge⟩
    by_cases hex : ∃ B' ∈ natParts Hcur, isHalfContained A B'
    · -- Subcase 2a: A is half-contained in some B' ∈ natParts Hcur (necessarily B' ≠ B and large).
      rcases hex with ⟨B', hB'_mem, hhc'⟩
      have hB'_ne : B' ≠ B := fun hEq ↦ hnot_hc (hEq ▸ hhc')
      have hB'_large : 2 ≤ B'.card := by
        by_contra hlt
        have hB'pos : 0 < B'.card := by
          rw [isHalfContained_iff] at hhc'
          have : 0 < (A ∩ B').card := by omega
          exact Finset.card_pos.2 (Finset.Nonempty.mono Finset.inter_subset_right
            (Finset.card_pos.1 this))
        exact not_isHalfContained_singleton hAlarge (by omega) hhc'
      have hv_not_B' : v.val ∉ B' :=
        fun hvB' ↦ Finset.disjoint_left.1 (disjoint_natParts Hcur hB'_mem hB_mem hB'_ne) hvB' hvB
      right
      refine ⟨B', (mem_largeNatParts_iff Hcur B').2 ⟨hB'_mem, hB'_large⟩, ?_⟩
      rw [mem_delta_set_iff]
      right
      exact ⟨⟨A, hA_mem, hhc', hvA⟩, fun h ↦ hv_not_B' h.1⟩
    · -- Subcase 2b: A is not half-contained in any cluster of Hcur; hence v ∈ S_set ∪ T_set.
      push Not at hex
      left
      by_cases hAtop : A ∈ topKClusters
          (Nat.floor (1 / (epsOfAlpha α) ^ 2) - Nat.floor (1 / epsOfAlpha α))
          (largeNatParts Hprev)
      · right
        rw [mem_T_set_iff]
        refine ⟨A, hAtop, fun D hD hhcD ↦ ?_, hvA⟩
        rw [mem_natParts] at hD
        rcases hD with ⟨D₀, hD₀parts, rfl⟩
        have hD_in_nat : toNatSet D₀ ∈ natParts Hcur := by
          have hgen : ∀ (j : ℕ) (hj : j < (updateTimes α τ approx G).length),
              j = (i - 1) + 1 →
              ∀ D₁ ∈ (optAt α τ approx G j hj).parts,
                isHalfContained A (toNatSet D₁) →
                toNatSet D₁ ∈ natParts (hatOptAt α τ approx G j hj) := by
            rintro _ hj rfl D₁ hD₁ hhc₁
            have hAtop' : A ∈ topKClusters
                (Nat.floor (1 / (epsOfAlpha α) ^ 2) - Nat.floor (1 / epsOfAlpha α))
                ((natParts (hatOptAt α τ approx G (i - 1) (Nat.lt_of_succ_lt hj))).filter
                  (fun S ↦ 2 ≤ S.card)) := hAtop
            exact (toNatSet_mem_natParts _ D₁).2
              (mem_hatOptAt_succ_of_topPrev α τ approx G hj hAtop' hD₁ hhc₁)
          exact hgen i hi (by omega) D₀ hD₀parts hhcD
        exact hex (toNatSet D₀) hD_in_nat hhcD
      · left
        rw [mem_S_set_iff]
        exact ⟨A, hA_in_L, hAtop, hvA⟩

/-! ### Lemma `lemma:structure_mixed_clusterings` (`main.tex:543-598`) -/

/-- Unified `ℕ` counting bound for `lemma:structure_mixed_clusterings`: for any cluster `B` of
`OPT'_i` and any family `F` of clusters of `OPT'_{i-1}`, twice the number of disagreement pairs in
`diffPairs i (i - 1) B` is at least
`2 * ∑ A ∈ F, |A \ B| * |A ∩ B| + ((∑ A ∈ F, |A ∩ B|) ^ 2 - ∑ A ∈ F, |A ∩ B| ^ 2)`. -/
private theorem two_mul_diffPairs_ge_family (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length)
    {B : Finset ℕ} (hB : B ∈ natParts (optAt α τ approx G i hi))
    {F : Finset (Finset ℕ)} (hF : F ⊆ natParts (optAt α τ approx G (i - 1) (by omega))) :
    2 * (∑ A ∈ F, (A \ B).card * (A ∩ B).card) +
      ((∑ A ∈ F, (A ∩ B).card) ^ 2 - ∑ A ∈ F, (A ∩ B).card ^ 2) ≤
    2 * (diffPairs α τ approx G i (i - 1) hi (by omega) B).card := by
  classical
  set t1 := (updateTimes α τ approx G)[i - 1]'(by omega)
  set t2 := (updateTimes α τ approx G)[i]'hi
  have ht12 : t1 < t2 := updateTimes_getElem_lt α τ approx G (by omega) hi (by omega)
  set tMin := min t2 t1
  have htMin : tMin = t1 := Nat.min_eq_right ht12.le
  set O1 := optAt α τ approx G (i - 1) (by omega)
  set O2 := optAt α τ approx G i hi
  set h2 : tMin ≤ t2 := Nat.min_le_left t2 t1
  set h1 : tMin ≤ t1 := Nat.min_le_right t2 t1
  rcases (mem_natParts O2 B).1 hB with ⟨B₀, hB₀parts, hB₀eq⟩
  -- Helper: any x ∈ A ∈ F satisfies x < tMin.
  have hlt_F : ∀ {A : Finset ℕ}, A ∈ F → ∀ {x : ℕ}, x ∈ A → x < tMin := by
    intro A hA x hx
    rcases (mem_natParts O1 A).1 (hF hA) with ⟨A₀, _, hA₀⟩
    rw [htMin]
    rw [← hA₀] at hx
    exact lt_of_mem_toNatSet hx
  -- Helper: elements in the same A ∈ F share the same O1-part; in distinct A₁ ≠ A₂ ∈ F have
  -- different O1-parts.
  have hO1_same : ∀ {A : Finset ℕ}, A ∈ F → ∀ {u v : Fin tMin}, u.val ∈ A → v.val ∈ A →
      O1.part (Fin.castLE h1 u) = O1.part (Fin.castLE h1 v) := by
    intro A hA u v hu hv
    rcases (mem_natParts O1 A).1 (hF hA) with ⟨A₀, hA₀parts, hA₀eq⟩
    have hu0 : Fin.castLE h1 u ∈ A₀ := by rw [← val_mem_toNatSet, hA₀eq]; exact hu
    have hv0 : Fin.castLE h1 v ∈ A₀ := by rw [← val_mem_toNatSet, hA₀eq]; exact hv
    rw [O1.part_eq_of_mem hA₀parts hu0, O1.part_eq_of_mem hA₀parts hv0]
  have hO1_diff : ∀ {A₁ A₂ : Finset ℕ}, A₁ ∈ F → A₂ ∈ F → A₁ ≠ A₂ →
      ∀ {u v : Fin tMin}, u.val ∈ A₁ → v.val ∈ A₂ →
      O1.part (Fin.castLE h1 u) ≠ O1.part (Fin.castLE h1 v) := by
    intro A₁ A₂ hA₁ hA₂ hne u v hu hv hEq
    rcases (mem_natParts O1 A₁).1 (hF hA₁) with ⟨A₁₀, hA₁p, hA₁eq⟩
    rcases (mem_natParts O1 A₂).1 (hF hA₂) with ⟨A₂₀, hA₂p, hA₂eq⟩
    have hu0 : Fin.castLE h1 u ∈ A₁₀ := by rw [← val_mem_toNatSet, hA₁eq]; exact hu
    have hv0 : Fin.castLE h1 v ∈ A₂₀ := by rw [← val_mem_toNatSet, hA₂eq]; exact hv
    rw [O1.part_eq_of_mem hA₁p hu0, O1.part_eq_of_mem hA₂p hv0] at hEq
    exact hne (by rw [← hA₁eq, ← hA₂eq, hEq])
  -- Helper: O2-part relation with B.
  have hO2_in_B : ∀ {u : Fin tMin}, u.val ∈ B ↔ Fin.castLE h2 u ∈ B₀ := by
    intro u; rw [← val_mem_toNatSet, hB₀eq]; rfl
  -- Partition diffPairs into D1 (one endpoint in B, one outside B) and D2 (both endpoints in B).
  set D := diffPairs α τ approx G i (i - 1) hi (by omega) B
  set D1 := D.filter fun p ↦ ¬ (p.1.val ∈ B ∧ p.2.val ∈ B)
  set D2 := D.filter fun p ↦ p.1.val ∈ B ∧ p.2.val ∈ B
  have hD_split : D1.card + D2.card = D.card := by
    have := card_filter_add_card_filter_not' D (fun p ↦ p.1.val ∈ B ∧ p.2.val ∈ B)
    linarith
  -- Step 1: ∑ A ∈ F, (A \ B).card * (A ∩ B).card ≤ D1.card.
  have hD1_ge : ∑ A ∈ F, (A \ B).card * (A ∩ B).card ≤ D1.card := by
    let T1 : Finset (ℕ × ℕ) := F.biUnion fun A ↦ (A \ B) ×ˢ (A ∩ B)
    have hT1_card : T1.card = ∑ A ∈ F, (A \ B).card * (A ∩ B).card := by
      have hdisj : Set.PairwiseDisjoint (F : Set (Finset ℕ))
          (fun A ↦ (A \ B) ×ˢ (A ∩ B)) := by
        intro A₁ hA₁ A₂ hA₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [Finset.mem_product, Finset.mem_sdiff] at hq₁ hq₂
        exact Finset.disjoint_left.1 (disjoint_natParts O1 (hF hA₁) (hF hA₂) hne)
          hq₁.1.1 hq₂.1.1
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun A _ ↦ Finset.card_product _ _
    rw [← hT1_card]
    let map1 : ℕ × ℕ → Fin tMin × Fin tMin := fun q ↦
      if h : q.1 < tMin ∧ q.2 < tMin then
        if q.1 < q.2 then (⟨q.1, h.1⟩, ⟨q.2, h.2⟩) else (⟨q.2, h.2⟩, ⟨q.1, h.1⟩)
      else (⟨0, by rw [htMin]; exact (updateTimes_mem_large α τ approx G (List.getElem_mem
              (by omega))).1⟩,
            ⟨0, by rw [htMin]; exact (updateTimes_mem_large α τ approx G (List.getElem_mem
              (by omega))).1⟩)
    refine Finset.card_le_card_of_injOn map1 ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, T1, Finset.mem_biUnion, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_inter] at hq
      rcases hq with ⟨A, hAF, ⟨hq1A, hq1nB⟩, ⟨hq2A, hq2B⟩⟩
      have h1lt : q.1 < tMin := hlt_F hAF hq1A
      have h2lt : q.2 < tMin := hlt_F hAF hq2A
      have hne12 : q.1 ≠ q.2 := fun hEq ↦ hq1nB (hEq ▸ hq2B)
      simp only [Finset.mem_coe, D1, D, Finset.mem_filter, mem_diffPairs_iff, map1, h1lt, h2lt,
        and_self, ↓reduceDIte]
      split_ifs with hlt
      · refine ⟨⟨hlt, Or.inr hq2B, ?_⟩, fun h ↦ hq1nB h.1⟩
        intro hiff
        have hsame1 : O1.part (Fin.castLE h1 ⟨q.1, h1lt⟩) =
            O1.part (Fin.castLE h1 ⟨q.2, h2lt⟩) := hO1_same hAF hq1A hq2A
        have hsame2 := hiff.2 hsame1
        have hq2B0 : Fin.castLE h2 ⟨q.2, h2lt⟩ ∈ B₀ := hO2_in_B.1 hq2B
        have hq1B0 : Fin.castLE h2 ⟨q.1, h1lt⟩ ∈ B₀ := by
          rw [← O2.part_eq_of_mem hB₀parts hq2B0, ← hsame2]
          exact O2.mem_part_self.2 (Finset.mem_univ _)
        exact hq1nB (hO2_in_B.2 hq1B0)
      · have hgt : q.2 < q.1 := lt_of_le_of_ne (not_lt.1 hlt) hne12.symm
        refine ⟨⟨hgt, Or.inl hq2B, ?_⟩, fun h ↦ hq1nB h.2⟩
        intro hiff
        have hsame1 : O1.part (Fin.castLE h1 ⟨q.2, h2lt⟩) =
            O1.part (Fin.castLE h1 ⟨q.1, h1lt⟩) := hO1_same hAF hq2A hq1A
        have hsame2 := hiff.2 hsame1
        have hq2B0 : Fin.castLE h2 ⟨q.2, h2lt⟩ ∈ B₀ := hO2_in_B.1 hq2B
        have hq1B0 : Fin.castLE h2 ⟨q.1, h1lt⟩ ∈ B₀ := by
          rw [← O2.part_eq_of_mem hB₀parts hq2B0, hsame2]
          exact O2.mem_part_self.2 (Finset.mem_univ _)
        exact hq1nB (hO2_in_B.2 hq1B0)
    · intro q₁ hq₁ q₂ hq₂ hEq
      simp only [Finset.mem_coe, T1, Finset.mem_biUnion, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_inter] at hq₁ hq₂
      rcases hq₁ with ⟨A₁, hAF₁, ⟨h11A, h11nB⟩, ⟨h12A, h12B⟩⟩
      rcases hq₂ with ⟨A₂, hAF₂, ⟨h21A, h21nB⟩, ⟨h22A, h22B⟩⟩
      have hl11 := hlt_F hAF₁ h11A; have hl12 := hlt_F hAF₁ h12A
      have hl21 := hlt_F hAF₂ h21A; have hl22 := hlt_F hAF₂ h22A
      simp only [map1, hl11, hl12, hl21, hl22, and_self, ↓reduceDIte] at hEq
      split_ifs at hEq with hlt1 hlt2 hlt2
      · simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext hEq.1 hEq.2
      · simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exfalso; exact h11nB (hEq.1 ▸ h22B)
      · simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exfalso; exact h21nB (hEq.1.symm ▸ h12B)
      · simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext hEq.2 hEq.1
  -- Step 2: (∑ A ∈ F, (A ∩ B).card) ^ 2 - ∑ A ∈ F, (A ∩ B).card ^ 2 ≤ 2 * D2.card.
  have hD2_ge : (∑ A ∈ F, (A ∩ B).card) ^ 2 - ∑ A ∈ F, (A ∩ B).card ^ 2 ≤ 2 * D2.card := by
    let U : Finset ℕ := F.biUnion fun A ↦ A ∩ B
    have hdisjU : Set.PairwiseDisjoint (F : Set (Finset ℕ)) (fun A ↦ A ∩ B) := by
      intro A₁ hA₁ A₂ hA₂ hne
      exact (disjoint_natParts O1 (hF hA₁) (hF hA₂) hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hU_card : U.card = ∑ A ∈ F, (A ∩ B).card := Finset.card_biUnion hdisjU
    let diag : Finset (ℕ × ℕ) := F.biUnion fun A ↦ (A ∩ B) ×ˢ (A ∩ B)
    have hdisj_diag : Set.PairwiseDisjoint (F : Set (Finset ℕ))
        (fun A ↦ (A ∩ B) ×ˢ (A ∩ B)) := by
      intro A₁ hA₁ A₂ hA₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [Finset.mem_product] at hq₁ hq₂
      exact Finset.disjoint_left.1 (hdisjU hA₁ hA₂ hne) hq₁.1 hq₂.1
    have hdiag_card : diag.card = ∑ A ∈ F, (A ∩ B).card ^ 2 := by
      rw [Finset.card_biUnion hdisj_diag]
      refine Finset.sum_congr rfl fun A _ ↦ by rw [Finset.card_product, sq]
    have hdiag_sub : diag ⊆ U ×ˢ U := by
      intro q hq
      simp only [diag, Finset.mem_biUnion, Finset.mem_product] at hq
      rcases hq with ⟨A, hAF, h1, h2⟩
      exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨A, hAF, h1⟩,
        Finset.mem_biUnion.2 ⟨A, hAF, h2⟩⟩
    let offDiag := (U ×ˢ U) \ diag
    have hoff_card : offDiag.card =
        (∑ A ∈ F, (A ∩ B).card) ^ 2 - ∑ A ∈ F, (A ∩ B).card ^ 2 := by
      rw [Finset.card_sdiff_of_subset hdiag_sub, Finset.card_product, ← sq, hU_card, hdiag_card]
    rw [← hoff_card]
    -- Split offDiag into q.1 < q.2 and q.2 < q.1; each injects into D2.
    let offLt := offDiag.filter fun q ↦ q.1 < q.2
    let offGt := offDiag.filter fun q ↦ q.2 < q.1
    have hoff_eq : offDiag = offLt ∪ offGt := by
      ext q
      simp only [offLt, offGt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq
        have hne : q.1 ≠ q.2 := by
          intro hEq
          simp only [offDiag, Finset.mem_sdiff, Finset.mem_product, U, diag,
            Finset.mem_biUnion] at hq
          rcases hq.1.1 with ⟨A, hAF, h1⟩
          exact hq.2 ⟨A, hAF, h1, hEq ▸ h1⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hoffGt_eq : offGt.card = offLt.card := by
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        simp only [offGt, offLt, offDiag, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
          diag, Finset.mem_biUnion] at hq ⊢
        refine ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, fun ⟨A, hAF, h2, h1⟩ ↦ hq.1.2 ⟨A, hAF, h1, h2⟩⟩, hq.2⟩
      · intro q₁ _ q₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext hEq.2 hEq.1
      · intro q hq
        refine ⟨(q.2, q.1), ?_, by simp⟩
        simp only [offGt, offLt, offDiag, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
          diag, Finset.mem_biUnion] at hq ⊢
        refine ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, fun ⟨A, hAF, h2, h1⟩ ↦ hq.1.2 ⟨A, hAF, h1, h2⟩⟩, hq.2⟩
    have hoffLt_le : offLt.card ≤ D2.card := by
      let map2 : ℕ × ℕ → Fin tMin × Fin tMin := fun q ↦
        if h : q.1 < tMin ∧ q.2 < tMin then (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)
        else (⟨0, by rw [htMin]; exact (updateTimes_mem_large α τ approx G (List.getElem_mem
                (by omega))).1⟩,
              ⟨0, by rw [htMin]; exact (updateTimes_mem_large α τ approx G (List.getElem_mem
                (by omega))).1⟩)
      refine Finset.card_le_card_of_injOn map2 ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, offLt, offDiag, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_product, U, diag, Finset.mem_biUnion, Finset.mem_inter] at hq
        rcases hq with ⟨⟨⟨⟨A₁, hAF₁, hq1A₁, hq1B⟩, ⟨A₂, hAF₂, hq2A₂, hq2B⟩⟩, hnotd⟩, hlt⟩
        have hA_ne : A₁ ≠ A₂ := fun hEq ↦
          hnotd ⟨A₁, hAF₁, ⟨hq1A₁, hq1B⟩, ⟨hEq ▸ hq2A₂, hq2B⟩⟩
        have h1lt : q.1 < tMin := hlt_F hAF₁ hq1A₁
        have h2lt : q.2 < tMin := hlt_F hAF₂ hq2A₂
        simp only [Finset.mem_coe, D2, D, Finset.mem_filter, mem_diffPairs_iff, map2, h1lt, h2lt,
          and_self, ↓reduceDIte]
        refine ⟨⟨hlt, Or.inl hq1B, ?_⟩, hq1B, hq2B⟩
        intro hiff
        have hsame2 : O2.part (Fin.castLE h2 ⟨q.1, h1lt⟩) =
            O2.part (Fin.castLE h2 ⟨q.2, h2lt⟩) := by
          rw [O2.part_eq_of_mem hB₀parts (hO2_in_B.1 hq1B),
            O2.part_eq_of_mem hB₀parts (hO2_in_B.1 hq2B)]
        exact hO1_diff hAF₁ hAF₂ hA_ne hq1A₁ hq2A₂ (hiff.1 hsame2)
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [Finset.mem_coe, offLt, offDiag, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_product, U, Finset.mem_biUnion, Finset.mem_inter] at hq₁ hq₂
        rcases hq₁.1.1.1 with ⟨A₁₁, hAF₁₁, h11A, _⟩
        rcases hq₁.1.1.2 with ⟨A₁₂, hAF₁₂, h12A, _⟩
        rcases hq₂.1.1.1 with ⟨A₂₁, hAF₂₁, h21A, _⟩
        rcases hq₂.1.1.2 with ⟨A₂₂, hAF₂₂, h22A, _⟩
        have hl11 := hlt_F hAF₁₁ h11A; have hl12 := hlt_F hAF₁₂ h12A
        have hl21 := hlt_F hAF₂₁ h21A; have hl22 := hlt_F hAF₂₂ h22A
        simp only [map2, hl11, hl12, hl21, hl22, and_self, ↓reduceDIte, Prod.mk.injEq,
          Fin.ext_iff] at hEq
        exact Prod.ext hEq.1 hEq.2
    calc offDiag.card = (offLt ∪ offGt).card := by rw [hoff_eq]
      _ ≤ offLt.card + offGt.card := Finset.card_union_le _ _
      _ = 2 * offLt.card := by omega
      _ ≤ 2 * D2.card := Nat.mul_le_mul_left 2 hoffLt_le
  omega

/-- Auxiliary `ℕ` algebra: if `a x ≤ b x` for all `x ∈ F`, then
`(∑ x ∈ F, a x) ^ 2 ≤ 2 * ∑ x ∈ F, a x * b x + ((∑ x ∈ F, b x) ^ 2 - ∑ x ∈ F, b x ^ 2)`. -/
private theorem sq_sum_le_of_le {ι : Type*} (F : Finset ι) (a b : ι → ℕ)
    (hle : ∀ x ∈ F, a x ≤ b x) :
    (∑ x ∈ F, a x) ^ 2 ≤
      2 * (∑ x ∈ F, a x * b x) + ((∑ x ∈ F, b x) ^ 2 - ∑ x ∈ F, b x ^ 2) := by
  classical
  have h1 : ∑ x ∈ F, a x ^ 2 ≤ ∑ x ∈ F, a x * b x :=
    Finset.sum_le_sum fun x hx ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (hle x hx)
  have hsum_sq_eq : ∀ f : ι → ℕ,
      (∑ x ∈ F, f x) ^ 2 = ∑ x ∈ F, f x ^ 2 + ∑ x ∈ F, ∑ y ∈ F.erase x, f x * f y := by
    intro f
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ x ∈ F, f x * ∑ y ∈ F, f y =
        f x ^ 2 + ∑ y ∈ F.erase x, f x * f y := by
      intro x hx
      rw [Finset.mul_sum, ← Finset.add_sum_erase F (fun y ↦ f x * f y) hx, sq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hcross : ∑ x ∈ F, ∑ y ∈ F.erase x, a x * a y ≤
      ∑ x ∈ F, ∑ y ∈ F.erase x, b x * b y :=
    Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
      Nat.mul_le_mul (hle x hx) (hle y (Finset.mem_of_mem_erase hy))
  have ha_eq := hsum_sq_eq a
  have hb_eq := hsum_sq_eq b
  omega

/-- **Lemma `lemma:structure_mixed_clusterings`** (`main.tex:543-598`):
For any large cluster `B` of `\widehat{OPT}_i`, `|δ^i(B)| ≤ 2√2 * γ^{i, i-1}_B`. -/
public theorem lemma_structure_mixed_clusterings {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length) {B : Finset ℕ}
    (hB : B ∈ largeNatParts (hatOptAt α τ approx G i hi)) :
    ((delta_set α τ approx G hi0 hi B).card : ℝ) ≤
      2 * Real.sqrt 2 * gamma α τ approx G i (i - 1) hi (by omega) B := by
  classical
  have hB_opt : B ∈ natParts (optAt α τ approx G i hi) :=
    largeNatParts_hatOptAt_subset_optAt hα0 hα1 τ approx G i hi hB
  set t1 := (updateTimes α τ approx G)[i - 1]'(by omega)
  set Hprev := hatOptAt α τ approx G (i - 1) (by omega)
  set Oprev := optAt α τ approx G (i - 1) (by omega)
  set B_restr := B.filter (· < t1)
  set U := (halfContainedPrevs α τ approx G hi0 hi B).biUnion id
  have hdelta_le : (delta_set α τ approx G hi0 hi B).card ≤
      (U \ B_restr).card + (B_restr \ U).card := by
    have hdef : delta_set α τ approx G hi0 hi B = (B_restr \ U) ∪ (U \ B_restr) := rfl
    rw [hdef]
    linarith [Finset.card_union_le (B_restr \ U) (U \ B_restr)]
  -- Part 1: (U \ B_restr).card ^ 2 ≤ 2 * (diffPairs i (i - 1) B).card.
  have hpart1 : (U \ B_restr).card ^ 2 ≤
      2 * (diffPairs α τ approx G i (i - 1) hi (by omega) B).card := by
    let F₁ := (halfContainedPrevs α τ approx G hi0 hi B).filter fun A ↦ (A \ B).Nonempty
    have hF₁_sub : F₁ ⊆ natParts Oprev := by
      intro A hA
      simp only [F₁, halfContainedPrevs, Finset.mem_filter] at hA
      rcases hA with ⟨⟨hAmem, hhc⟩, hne⟩
      have hcard_sdiff : 1 ≤ (A \ B).card := Finset.card_pos.2 hne
      have hsplit : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
      rw [isHalfContained_iff] at hhc
      have hAlarge : A ∈ largeNatParts Hprev :=
        (mem_largeNatParts_iff Hprev A).2 ⟨hAmem, by omega⟩
      exact largeNatParts_hatOptAt_subset_optAt hα0 hα1 τ approx G (i - 1) (by omega) hAlarge
    have hU_sub : U \ B_restr ⊆ F₁.biUnion fun A ↦ A \ B := by
      intro x hx
      simp only [U, B_restr, halfContainedPrevs, Finset.mem_sdiff, Finset.mem_biUnion,
        Finset.mem_filter, id_eq] at hx
      rcases hx with ⟨⟨A, ⟨hAmem, hhc⟩, hxA⟩, hnot⟩
      have hxlt : x < t1 := by
        rcases (mem_natParts Hprev A).1 hAmem with ⟨A₀, _, rfl⟩
        exact lt_of_mem_toNatSet hxA
      have hxnB : x ∉ B := fun hxB ↦ hnot ⟨hxB, hxlt⟩
      refine Finset.mem_biUnion.2 ⟨A, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hAmem, hhc⟩, ⟨x, Finset.mem_sdiff.2 ⟨hxA, hxnB⟩⟩⟩,
        Finset.mem_sdiff.2 ⟨hxA, hxnB⟩⟩
    have hU_card_le : (U \ B_restr).card ≤ ∑ A ∈ F₁, (A \ B).card :=
      (Finset.card_le_card hU_sub).trans Finset.card_biUnion_le
    have hab : ∀ A ∈ F₁, (A \ B).card ≤ (A ∩ B).card := by
      intro A hA
      simp only [F₁, halfContainedPrevs, Finset.mem_filter] at hA
      have hhc := (isHalfContained_iff A B).1 hA.1.2
      have hsplit := Finset.card_sdiff_add_card_inter A B
      omega
    calc (U \ B_restr).card ^ 2 ≤ (∑ A ∈ F₁, (A \ B).card) ^ 2 := Nat.pow_le_pow_left hU_card_le 2
      _ ≤ 2 * (∑ A ∈ F₁, (A \ B).card * (A ∩ B).card) +
            ((∑ A ∈ F₁, (A ∩ B).card) ^ 2 - ∑ A ∈ F₁, (A ∩ B).card ^ 2) :=
          sq_sum_le_of_le F₁ (fun A ↦ (A \ B).card) (fun A ↦ (A ∩ B).card) hab
      _ ≤ 2 * (diffPairs α τ approx G i (i - 1) hi (by omega) B).card :=
          two_mul_diffPairs_ge_family α τ approx G hi0 hi hB_opt hF₁_sub
  -- Part 2: (B_restr \ U).card ^ 2 ≤ 2 * (diffPairs i (i - 1) B).card.
  have hpart2 : (B_restr \ U).card ^ 2 ≤
      2 * (diffPairs α τ approx G i (i - 1) hi (by omega) B).card := by
    let F₂ := (natParts Hprev).filter fun A ↦ ¬ isHalfContained A B ∧ (A ∩ B).Nonempty
    have hF₂_sub : F₂ ⊆ natParts Oprev := by
      intro A hA
      simp only [F₂, Finset.mem_filter] at hA
      rcases hA with ⟨hAmem, hnhc, ⟨x, hx⟩⟩
      rw [Finset.mem_inter] at hx
      have hAlarge : 2 ≤ A.card := by
        by_contra hlt
        have hpos : 0 < A.card := Finset.card_pos.2 ⟨x, hx.1⟩
        have hA1 : A = {x} := Finset.card_eq_one.1 (show A.card = 1 by omega) |>.elim fun y hy ↦ by
          have : x = y := Finset.mem_singleton.1 (hy ▸ hx.1)
          rw [hy, this]
        exact hnhc (hA1 ▸ (isHalfContained_singleton_iff x B).2 hx.2)
      exact largeNatParts_hatOptAt_subset_optAt hα0 hα1 τ approx G (i - 1) (by omega)
        ((mem_largeNatParts_iff Hprev A).2 ⟨hAmem, hAlarge⟩)
    have hB_sub : B_restr \ U ⊆ F₂.biUnion fun A ↦ A ∩ B := by
      intro x hx
      simp only [B_restr, U, halfContainedPrevs, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_biUnion, id_eq, not_exists, not_and] at hx
      rcases hx with ⟨⟨hxB, hxlt⟩, hnot⟩
      let A := toNatSet (Hprev.part ⟨x, hxlt⟩)
      have hAmem : A ∈ natParts Hprev :=
        (toNatSet_mem_natParts Hprev _).2 (Hprev.part_mem.2 (Finset.mem_univ _))
      have hxA : x ∈ A :=
        (val_mem_toNatSet _ ⟨x, hxlt⟩).2 (Hprev.mem_part_self.2 (Finset.mem_univ _))
      have hnhc : ¬ isHalfContained A B := fun hhc ↦ hnot A ⟨hAmem, hhc⟩ hxA
      refine Finset.mem_biUnion.2 ⟨A, Finset.mem_filter.2
        ⟨hAmem, hnhc, ⟨x, Finset.mem_inter.2 ⟨hxA, hxB⟩⟩⟩, Finset.mem_inter.2 ⟨hxA, hxB⟩⟩
    have hB_card_le : (B_restr \ U).card ≤ ∑ A ∈ F₂, (A ∩ B).card :=
      (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
    have hba : ∀ A ∈ F₂, (A ∩ B).card ≤ (A \ B).card := by
      intro A hA
      simp only [F₂, Finset.mem_filter] at hA
      have hnhc := not_lt.1 ((isHalfContained_iff A B).not.1 hA.2.1)
      have hsplit := Finset.card_sdiff_add_card_inter A B
      omega
    have hsum_sq_ge : (∑ A ∈ F₂, (A ∩ B).card) ^ 2 ≤
        2 * (∑ A ∈ F₂, (A \ B).card * (A ∩ B).card) +
          ((∑ A ∈ F₂, (A ∩ B).card) ^ 2 - ∑ A ∈ F₂, (A ∩ B).card ^ 2) := by
      have h1 : ∑ A ∈ F₂, (A ∩ B).card ^ 2 ≤ ∑ A ∈ F₂, (A \ B).card * (A ∩ B).card :=
        Finset.sum_le_sum fun A hA ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (hba A hA)
      have h2 : ∑ A ∈ F₂, (A ∩ B).card ^ 2 ≤ (∑ A ∈ F₂, (A ∩ B).card) ^ 2 := by
        have := sq_sum_le_of_le F₂ (fun A ↦ (A ∩ B).card) (fun A ↦ (A ∩ B).card) (fun _ _ ↦ le_rfl)
        clear this
        have hsum_sq : ∀ (s : Finset (Finset ℕ)) (f : Finset ℕ → ℕ),
            ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
          intro s f
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
            omega
        exact hsum_sq F₂ (fun A ↦ (A ∩ B).card)
      omega
    calc (B_restr \ U).card ^ 2 ≤ (∑ A ∈ F₂, (A ∩ B).card) ^ 2 := Nat.pow_le_pow_left hB_card_le 2
      _ ≤ 2 * (∑ A ∈ F₂, (A \ B).card * (A ∩ B).card) +
            ((∑ A ∈ F₂, (A ∩ B).card) ^ 2 - ∑ A ∈ F₂, (A ∩ B).card ^ 2) := hsum_sq_ge
      _ ≤ 2 * (diffPairs α τ approx G i (i - 1) hi (by omega) B).card :=
          two_mul_diffPairs_ge_family α τ approx G hi0 hi hB_opt hF₂_sub
  -- Combine Parts 1 and 2 via square root.
  have hsqrt_le : ∀ m : ℕ, m ^ 2 ≤ 2 * (diffPairs α τ approx G i (i - 1) hi (by omega) B).card →
      (m : ℝ) ≤ Real.sqrt 2 * gamma α τ approx G i (i - 1) hi (by omega) B := by
    intro m hm
    have hsq : (m : ℝ) ^ 2 ≤ (Real.sqrt 2 * gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), gamma_sq]
      exact_mod_cast hm
    have hrhs_nn : 0 ≤ Real.sqrt 2 * gamma α τ approx G i (i - 1) hi (by omega) B :=
      mul_nonneg (Real.sqrt_nonneg _) (gamma_nonneg _ _ _ _ _ _ _ _ _)
    nlinarith [sq_nonneg ((m : ℝ) - Real.sqrt 2 * gamma α τ approx G i (i - 1) hi (by omega) B)]
  have h1 := hsqrt_le _ hpart1
  have h2 := hsqrt_le _ hpart2
  have hcast : ((delta_set α τ approx G hi0 hi B).card : ℝ) ≤
      ((U \ B_restr).card : ℝ) + ((B_restr \ U).card : ℝ) := by
    exact_mod_cast hdelta_le
  linarith

/-! ### `ℓ₁`–`ℓ₂` Sum Bound on `γ` and Main Lemma `lemma:delta_cost` (`main.tex:616-668`) -/

/-- For any pairwise-disjoint family `L : Finset (Finset ℕ)`,
`∑ B ∈ L, (γ^{i, i-1}_B) ^ 2 ≤ 2 * (cost(OPT'_{i-1}) + cost(OPT'_i))` (`main.tex:648-650`). -/
private theorem sum_gamma_sq_le (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length)
    {L : Finset (Finset ℕ)} (hdisj : Set.PairwiseDisjoint (L : Set (Finset ℕ)) id) :
    ∑ B ∈ L, (gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 ≤
      2 * ((cost (prefixGraph G ((updateTimes α τ approx G)[i - 1]'(by omega))
              (updateTimes_mem_large α τ approx G
                (List.getElem_mem (n := i - 1) (by omega))).2.choose)
            (optAt α τ approx G (i - 1) (by omega)) : ℝ) +
           (cost (prefixGraph G ((updateTimes α τ approx G)[i]'hi)
              (updateTimes_mem_large α τ approx G (List.getElem_mem hi)).2.choose)
            (optAt α τ approx G i hi) : ℝ)) := by
  classical
  set t1 := (updateTimes α τ approx G)[i - 1]'(by omega)
  set t2 := (updateTimes α τ approx G)[i]'hi
  have ht12 : t1 < t2 := updateTimes_getElem_lt α τ approx G (by omega) hi (by omega)
  set tMin := min t2 t1
  have htMin : tMin = t1 := Nat.min_eq_right ht12.le
  set O1 := optAt α τ approx G (i - 1) (by omega)
  set O2 := optAt α τ approx G i hi
  set h2 : tMin ≤ t2 := Nat.min_le_left t2 t1
  set h1 : tMin ≤ t1 := Nat.min_le_right t2 t1
  set ht1n := (updateTimes_mem_large α τ approx G
    (List.getElem_mem (n := i - 1) (by omega))).2.choose
  set ht2n := (updateTimes_mem_large α τ approx G (List.getElem_mem hi)).2.choose
  set G1 := prefixGraph G t1 ht1n
  set G2 := prefixGraph G t2 ht2n
  -- All unordered pairs on [0, tMin) classified differently by O2 and O1.
  let D_all := (orderedPairs tMin).filter fun p ↦
    ¬ (O2.part (Fin.castLE h2 p.1) = O2.part (Fin.castLE h2 p.2) ↔
       O1.part (Fin.castLE h1 p.1) = O1.part (Fin.castLE h1 p.2))
  -- Step 1: ∑ B ∈ L, (diffPairs B).card ≤ 2 * D_all.card.
  have hsum_nat : ∑ B ∈ L, (diffPairs α τ approx G i (i - 1) hi (by omega) B).card ≤
      2 * D_all.card := by
    have hrew : ∑ B ∈ L, (diffPairs α τ approx G i (i - 1) hi (by omega) B).card =
        ∑ p ∈ D_all, (L.filter fun B ↦ p.1.val ∈ B ∨ p.2.val ∈ B).card := by
      have hlhs : ∀ B ∈ L, (diffPairs α τ approx G i (i - 1) hi (by omega) B).card =
          ∑ p ∈ D_all, if (p.1.val ∈ B ∨ p.2.val ∈ B) then 1 else 0 := by
        intro B _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext p
        simp only [D_all, Finset.mem_filter, mem_diffPairs_iff, mem_orderedPairs]
        tauto
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hrew]
    have hcard_le_one : ∀ x : ℕ, (L.filter fun B ↦ x ∈ B).card ≤ 1 := by
      intro x
      rw [Finset.card_le_one]
      intro B₁ hB₁ B₂ hB₂
      simp only [Finset.mem_filter] at hB₁ hB₂
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hB₁.1 hB₂.1 hne) hB₁.2 hB₂.2
    have hper_p : ∀ p ∈ D_all, (L.filter fun B ↦ p.1.val ∈ B ∨ p.2.val ∈ B).card ≤ 2 := by
      intro p _
      have hsub : L.filter (fun B ↦ p.1.val ∈ B ∨ p.2.val ∈ B) ⊆
          (L.filter fun B ↦ p.1.val ∈ B) ∪ (L.filter fun B ↦ p.2.val ∈ B) := by
        intro B hB
        simp only [Finset.mem_filter, Finset.mem_union] at hB ⊢
        rcases hB.2 with h | h
        · exact Or.inl ⟨hB.1, h⟩
        · exact Or.inr ⟨hB.1, h⟩
      calc (L.filter fun B ↦ p.1.val ∈ B ∨ p.2.val ∈ B).card
          ≤ ((L.filter fun B ↦ p.1.val ∈ B) ∪ (L.filter fun B ↦ p.2.val ∈ B)).card :=
            Finset.card_le_card hsub
        _ ≤ (L.filter fun B ↦ p.1.val ∈ B).card + (L.filter fun B ↦ p.2.val ∈ B).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hcard_le_one _) (hcard_le_one _)
    calc ∑ p ∈ D_all, (L.filter fun B ↦ p.1.val ∈ B ∨ p.2.val ∈ B).card
        ≤ ∑ _p ∈ D_all, 2 := Finset.sum_le_sum hper_p
      _ = 2 * D_all.card := by simp [mul_comm]
  -- Step 2: D_all.card ≤ cost G1 O1 + cost G2 O2.
  have hD_le : D_all.card ≤ cost G1 O1 + cost G2 O2 := by
    let D_e1 := D_all.filter fun p ↦ disagrees G1 O1 (Fin.castLE h1 p.1) (Fin.castLE h1 p.2)
    let D_e2 := D_all.filter fun p ↦ disagrees G2 O2 (Fin.castLE h2 p.1) (Fin.castLE h2 p.2)
    have hcov : D_all ⊆ D_e1 ∪ D_e2 := by
      intro p hp
      simp only [D_e1, D_e2, Finset.mem_union, Finset.mem_filter]
      by_cases hd1 : disagrees G1 O1 (Fin.castLE h1 p.1) (Fin.castLE h1 p.2)
      · exact Or.inl ⟨hp, hd1⟩
      · right
        refine ⟨hp, ?_⟩
        rw [disagrees_iff] at hd1 ⊢
        have hadj : G1.Adj (Fin.castLE h1 p.1) (Fin.castLE h1 p.2) ↔
            G2.Adj (Fin.castLE h2 p.1) (Fin.castLE h2 p.2) := by
          simp only [G1, G2, prefixGraph_adj, Fin.castLE_castLE]
        have hdiff := (Finset.mem_filter.1 hp).2
        tauto
    have h1_le : D_e1.card ≤ cost G1 O1 := by
      rw [cost_eq_card_filter]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ (Fin.castLE h1 p.1, Fin.castLE h1 p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, D_e1, D_all, Finset.mem_filter, mem_orderedPairs] at hp ⊢
        exact ⟨hp.1.1, hp.2⟩
      · intro p₁ _ p₂ _ hEq
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at hEq
        exact Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2)
    have h2_le : D_e2.card ≤ cost G2 O2 := by
      rw [cost_eq_card_filter]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ (Fin.castLE h2 p.1, Fin.castLE h2 p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, D_e2, D_all, Finset.mem_filter, mem_orderedPairs] at hp ⊢
        exact ⟨hp.1.1, hp.2⟩
      · intro p₁ _ p₂ _ hEq
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at hEq
        exact Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2)
    calc D_all.card ≤ (D_e1 ∪ D_e2).card := Finset.card_le_card hcov
      _ ≤ D_e1.card + D_e2.card := Finset.card_union_le _ _
      _ ≤ cost G1 O1 + cost G2 O2 := Nat.add_le_add h1_le h2_le
  have htot : ∑ B ∈ L, (diffPairs α τ approx G i (i - 1) hi (by omega) B).card ≤
      2 * (cost G1 O1 + cost G2 O2) :=
    hsum_nat.trans (Nat.mul_le_mul_left 2 hD_le)
  have hrew_sq : ∑ B ∈ L, (gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 =
      ((∑ B ∈ L, (diffPairs α τ approx G i (i - 1) hi (by omega) B).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun B _ ↦ gamma_sq _ _ _ _ _ _ _ _ _
  rw [hrew_sq]
  exact_mod_cast htot

/-- `ℓ₁` bound on `γ^{i, i-1}_B` over any pairwise-disjoint family `L` of size `≤ 1 / ε ^ 2`:
`∑ B ∈ L, γ^{i, i-1}_B ≤ √2 * ε * t_i` (`main.tex:651-662`). -/
private theorem sum_gamma_le {α : ℝ} (hα0 : 0 < α) (τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length)
    {L : Finset (Finset ℕ)} (hdisj : Set.PairwiseDisjoint (L : Set (Finset ℕ)) id)
    (hLcard : (L.card : ℝ) ≤ 1 / (epsOfAlpha α) ^ 2) :
    ∑ B ∈ L, gamma α τ approx G i (i - 1) hi (by omega) B ≤
      Real.sqrt 2 * epsOfAlpha α * ((updateTimes α τ approx G)[i]'hi : ℝ) := by
  set ε := epsOfAlpha α
  have hε0 : 0 < ε := epsOfAlpha_pos hα0
  have hε4 : ε ^ 4 = α := epsOfAlpha_pow_four hα0.le
  set t1 := (updateTimes α τ approx G)[i - 1]'(by omega)
  set t2 := (updateTimes α τ approx G)[i]'hi
  have ht12 : (t1 : ℝ) ≤ (t2 : ℝ) := by
    exact_mod_cast le_of_lt (updateTimes_getElem_lt α τ approx G (by omega) hi (by omega))
  have hl1 := (updateTimes_mem_large α τ approx G
    (List.getElem_mem (n := i - 1) (by omega))).2.choose_spec
  have hl2 := (updateTimes_mem_large α τ approx G (List.getElem_mem hi)).2.choose_spec
  have hc1 := cost_le_alpha_sq_div_two_of_isLarge hα0.le approx _ hl1
  have hc2 := cost_le_alpha_sq_div_two_of_isLarge hα0.le approx _ hl2
  have hsq_sum := sum_gamma_sq_le α τ approx G hi0 hi hdisj
  have hsum_sq_bound :
      ∑ B ∈ L, (gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 ≤
        2 * α * (t2 : ℝ) ^ 2 := by
    have ht1_sq : (t1 : ℝ) ^ 2 ≤ (t2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) ht12 2
    change ∑ B ∈ L, _ ≤ _ at hsq_sum
    rw [optAt_eq, optAt_eq] at hsq_sum
    have : α * (t1 : ℝ) ^ 2 / 2 ≤ α * (t2 : ℝ) ^ 2 / 2 := by
      nlinarith
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := L)
    (f := fun B ↦ gamma α τ approx G i (i - 1) hi (by omega) B)
  have hsum_sq_nn : 0 ≤ ∑ B ∈ L, (gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_le : (∑ B ∈ L, gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 ≤
      (Real.sqrt 2 * ε * (t2 : ℝ)) ^ 2 := by
    calc (∑ B ∈ L, gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2
        ≤ (L.card : ℝ) * ∑ B ∈ L, (gamma α τ approx G i (i - 1) hi (by omega) B) ^ 2 := hcs
      _ ≤ (1 / ε ^ 2) * (2 * α * (t2 : ℝ) ^ 2) :=
          mul_le_mul hLcard hsum_sq_bound hsum_sq_nn (by positivity)
      _ = (Real.sqrt 2 * ε * (t2 : ℝ)) ^ 2 := by
          rw [← hε4, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hε0.ne']
  have hrhs_nn : 0 ≤ Real.sqrt 2 * ε * (t2 : ℝ) := by positivity
  nlinarith [sq_nonneg ((∑ B ∈ L, gamma α τ approx G i (i - 1) hi (by omega) B) -
    Real.sqrt 2 * ε * (t2 : ℝ))]

/-- **Lemma `lemma:delta_cost` (Main Lemma)** (`main.tex:362-370`, `616-668`):
For any `1 ≤ i < K` (corresponding to `2 ≤ i ≤ K` in 1-indexed notation),
`cost(ℱ_{i-1}) - cost(ℱ_i) ≤ ((4 + 2√3)ε + ε / (1 - ε)) * t_i * t_K`. -/
public theorem lemma_delta_cost {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (hK : 0 < (updateTimes α τ approx G).length) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (updateTimes α τ approx G).length) :
    let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
    let htK : tK ≤ n :=
      (updateTimes_mem_large α τ approx G
        (List.getElem_mem (n := (updateTimes α τ approx G).length - 1) (by omega))).2.choose
    let G_tK := prefixGraph G tK htK
    let ε := epsOfAlpha α
    (cost G_tK (forestClustering α τ approx G hK (i - 1) (by omega)) : ℝ) -
      (cost G_tK (forestClustering α τ approx G hK i hi) : ℝ) ≤
      ((4 + 2 * Real.sqrt 3) * ε + ε / (1 - ε)) *
        ((updateTimes α τ approx G)[i]'hi : ℝ) * (tK : ℝ) := by
  classical
  intro tK htK G_tK ε
  have hε0 : 0 < ε := epsOfAlpha_pos hα0
  have hε1 : ε < 1 := epsOfAlpha_lt_one hα0 hα1
  set Fprev := forestClustering α τ approx G hK (i - 1) (by omega)
  set Fcur := forestClustering α τ approx G hK i hi
  -- Step 1: cost(Fprev) - cost(Fcur) ≤ tK * ∑ C ∈ Fcur.parts, (C \ C').card.
  have hpinj := extensionCluster_partial_inj α τ approx G hK hi0 hi
  have hdiff_int := (cost_diff_le_of_partial_injection G_tK Fprev Fcur
    (extensionCluster α τ approx G hK hi0 hi) hpinj.1 hpinj.2).2
  have hdiff_real : (cost G_tK Fprev : ℝ) - (cost G_tK Fcur : ℝ) ≤
      (tK : ℝ) * ((∑ C ∈ Fcur.parts,
        (C \ extensionCluster α τ approx G hK hi0 hi C).card : ℕ) : ℝ) := by
    exact_mod_cast hdiff_int
  -- Step 2: ∑ C ∈ Fcur.parts, (C \ C').card ≤ |S_set| + |T_set| + ∑_{large B} |δ^i(B)|.
  set Lcur := largeNatParts (hatOptAt α τ approx G i hi)
  set Lprev := largeNatParts (hatOptAt α τ approx G (i - 1) (by omega))
  have hsum_card_le :
      (∑ C ∈ Fcur.parts, (C \ extensionCluster α τ approx G hK hi0 hi C).card) ≤
      (S_set α τ approx G hi0 hi).card + (T_set α τ approx G hi0 hi).card +
        ∑ B ∈ Lcur, (delta_set α τ approx G hi0 hi B).card := by
    have hdisj_diff : Set.PairwiseDisjoint (Fcur.parts : Set (Finset (Fin tK)))
        (fun C ↦ toNatSet (C \ extensionCluster α τ approx G hK hi0 hi C)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      exact disjoint_toNatSet ((Fcur.disjoint hC₁ hC₂ hne).mono
        Finset.sdiff_subset Finset.sdiff_subset)
    have hbiU_eq : (Fcur.parts.biUnion fun C ↦
        toNatSet (C \ extensionCluster α τ approx G hK hi0 hi C)).card =
        ∑ C ∈ Fcur.parts, (C \ extensionCluster α τ approx G hK hi0 hi C).card := by
      rw [Finset.card_biUnion hdisj_diff]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      exact card_toNatSet (C \ extensionCluster α τ approx G hK hi0 hi C)
    rw [← hbiU_eq]
    have hincl := Finset.card_le_card (lemma_inclusion α τ approx G hK hi0 hi)
    calc (Fcur.parts.biUnion fun C ↦
            toNatSet (C \ extensionCluster α τ approx G hK hi0 hi C)).card
        ≤ (S_set α τ approx G hi0 hi ∪ T_set α τ approx G hi0 hi ∪
            Lcur.biUnion (delta_set α τ approx G hi0 hi)).card := hincl
      _ ≤ (S_set α τ approx G hi0 hi ∪ T_set α τ approx G hi0 hi).card +
            (Lcur.biUnion (delta_set α τ approx G hi0 hi)).card := Finset.card_union_le _ _
      _ ≤ ((S_set α τ approx G hi0 hi).card + (T_set α τ approx G hi0 hi).card) +
            ∑ B ∈ Lcur, (delta_set α τ approx G hi0 hi B).card :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  -- Step 3: Bound each of the three pieces in ℝ.
  have hS := lemma_Si hα0 hα1 τ approx G hi0 hi
  have ht_le : ((updateTimes α τ approx G)[i - 1]'(by omega) : ℝ) ≤
      ((updateTimes α τ approx G)[i]'hi : ℝ) := by
    exact_mod_cast le_of_lt (updateTimes_getElem_lt α τ approx G (by omega) hi (by omega))
  have hS' : ((S_set α τ approx G hi0 hi).card : ℝ) ≤
      (ε / (1 - ε)) * ((updateTimes α τ approx G)[i]'hi : ℝ) :=
    hS.trans (mul_le_mul_of_nonneg_left ht_le (div_nonneg hε0.le (by linarith)))
  have hT := lemma_Ti hα0 hα1 τ approx G hi0 hi
  have hdelta_sum :
      ∑ B ∈ Lcur, ((delta_set α τ approx G hi0 hi B).card : ℝ) ≤
        2 * Real.sqrt 2 * ∑ B ∈ Lcur, gamma α τ approx G i (i - 1) hi (by omega) B := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun B hB ↦
      lemma_structure_mixed_clusterings hα0 hα1 τ approx G hi0 hi hB
  -- Step 4: Apply sum_gamma_le to both Lcur and Lprev.
  have hdisj_cur : Set.PairwiseDisjoint (Lcur : Set (Finset ℕ)) id :=
    fun _ h₁ _ h₂ hne ↦
      disjoint_natParts _ (Finset.mem_filter.1 h₁).1 (Finset.mem_filter.1 h₂).1 hne
  have hdisj_prev : Set.PairwiseDisjoint (Lprev : Set (Finset ℕ)) id :=
    fun _ h₁ _ h₂ hne ↦
      disjoint_natParts _ (Finset.mem_filter.1 h₁).1 (Finset.mem_filter.1 h₂).1 hne
  have hcard_cur : (Lcur.card : ℝ) ≤ 1 / ε ^ 2 := by
    rw [card_largeNatParts]; exact (lemma_structure1 hα0 hα1 τ approx G i hi).1
  have hcard_prev : (Lprev.card : ℝ) ≤ 1 / ε ^ 2 := by
    rw [card_largeNatParts]; exact (lemma_structure1 hα0 hα1 τ approx G (i - 1) (by omega)).1
  have hgam_cur := sum_gamma_le hα0 τ approx G hi0 hi hdisj_cur hcard_cur
  have hgam_prev := sum_gamma_le hα0 τ approx G hi0 hi hdisj_prev hcard_prev
  -- Step 5: Combine constants: 2√2 * √2 + √6 * √2 = 4 + 2√3.
  have hsqrt_id1 : 2 * Real.sqrt 2 * Real.sqrt 2 = 4 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hsqrt_id2 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    have h62 : Real.sqrt 6 * Real.sqrt 2 = Real.sqrt (4 * 3) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [h62, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  have htotal_verts :
      ((∑ C ∈ Fcur.parts, (C \ extensionCluster α τ approx G hK hi0 hi C).card : ℕ) : ℝ) ≤
      ((4 + 2 * Real.sqrt 3) * ε + ε / (1 - ε)) *
        ((updateTimes α τ approx G)[i]'hi : ℝ) := by
    have hcast : ((∑ C ∈ Fcur.parts,
          (C \ extensionCluster α τ approx G hK hi0 hi C).card : ℕ) : ℝ) ≤
        ((S_set α τ approx G hi0 hi).card : ℝ) + ((T_set α τ approx G hi0 hi).card : ℝ) +
          ∑ B ∈ Lcur, ((delta_set α τ approx G hi0 hi B).card : ℝ) := by
      exact_mod_cast hsum_card_le
    have hT_bound : ((T_set α τ approx G hi0 hi).card : ℝ) ≤
        2 * Real.sqrt 3 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ) := by
      calc ((T_set α τ approx G hi0 hi).card : ℝ)
          ≤ Real.sqrt 6 * ∑ C ∈ Lprev, gamma α τ approx G i (i - 1) hi (by omega) C := hT
        _ ≤ Real.sqrt 6 * (Real.sqrt 2 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ)) :=
            mul_le_mul_of_nonneg_left hgam_prev (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt 3 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ) := by
            calc Real.sqrt 6 * (Real.sqrt 2 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ))
                = (Real.sqrt 6 * Real.sqrt 2) * ε *
                    ((updateTimes α τ approx G)[i]'hi : ℝ) := by ring
              _ = 2 * Real.sqrt 3 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ) := by
                  rw [hsqrt_id2]
    have hD_bound : ∑ B ∈ Lcur, ((delta_set α τ approx G hi0 hi B).card : ℝ) ≤
        4 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ) := by
      calc ∑ B ∈ Lcur, ((delta_set α τ approx G hi0 hi B).card : ℝ)
          ≤ 2 * Real.sqrt 2 * ∑ B ∈ Lcur, gamma α τ approx G i (i - 1) hi (by omega) B :=
            hdelta_sum
        _ ≤ 2 * Real.sqrt 2 * (Real.sqrt 2 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ)) :=
            mul_le_mul_of_nonneg_left hgam_cur (by positivity)
        _ = 4 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ) := by
            calc 2 * Real.sqrt 2 * (Real.sqrt 2 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ))
                = (2 * Real.sqrt 2 * Real.sqrt 2) * ε *
                    ((updateTimes α τ approx G)[i]'hi : ℝ) := by ring
              _ = 4 * ε * ((updateTimes α τ approx G)[i]'hi : ℝ) := by rw [hsqrt_id1]
    linarith
  calc (cost G_tK Fprev : ℝ) - (cost G_tK Fcur : ℝ)
      ≤ (tK : ℝ) * ((∑ C ∈ Fcur.parts,
          (C \ extensionCluster α τ approx G hK hi0 hi C).card : ℕ) : ℝ) := hdiff_real
    _ ≤ (tK : ℝ) * (((4 + 2 * Real.sqrt 3) * ε + ε / (1 - ε)) *
          ((updateTimes α τ approx G)[i]'hi : ℝ)) :=
        mul_le_mul_of_nonneg_left htotal_verts (Nat.cast_nonneg _)
    _ = ((4 + 2 * Real.sqrt 3) * ε + ε / (1 - ε)) *
          ((updateTimes α τ approx G)[i]'hi : ℝ) * (tK : ℝ) := by ring

end

end Papers.arxiv_1001_0920
