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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1001_0920.Defs
public import Papers.arxiv_1001_0920.Greedy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Correlation Clustering: Algorithm `Dense`, Update Times, and `\widehat{OPT}_i`

Formalization of Section 2.3.1 (`algorithm:dense`, update times, `\widehat{OPT}_i`,
`lemma:structure1`) of Claire Mathieu, Ocan Sankur, and Warren Schudy,
*"Online Correlation Clustering"* (`arXiv:1001.0920`, STACS 2010).

## Main definitions

- `ApproxOpt`: offline `(1 - α / 2)`-approximation oracle `OPT'` for `MaxAgree` (with canonical
  exact instance `exactApproxOpt`).
- `epsOfAlpha`: `ε = α ^ (1 / 4)`.
- `isLarge`, `nextTauExp`, `updateTimes`: update times `t₁ < ... < t_K` (`main.tex:293-299`).
- `isHalfContained`, `largeClusters`, `topKClusters`, `hatOptAt`: near-optimal clusterings
  `\widehat{OPT}_i` (`main.tex:301-312`).
- `denseState`, `denseAlg`: online Algorithm `Dense` (`algorithm:dense`, `main.tex:253-285`).

## Main results

- `sum_updateTimes_le`: `∑_{i=1}^K t_i ≤ ((2 * τ - 1) / (τ - 1)) * t_K` (`main.tex:400-406`).
- `lt_tau_mul_lastUpdateTime`: `n < τ * t_K` whenever `OPT'_n` is large (`main.tex:418`).
- `lemma_structure1` (`lemma:structure1`): `\widehat{OPT}_i` has at most `1 / ε ^ 2` large
  clusters, all of which are clusters of `OPT'_i`.
- `cost_hatOptAt_le`: splitting unmarked clusters of `OPT'_i` adds at most `ε * t_i ^ 2 / 2`.
-/

public section

namespace Papers.arxiv_1001_0920

/-! ### Offline Approximation Oracle and `ε = α^{1/4}` -/

/-- Offline `(1 - α / 2)`-approximation oracle `OPT'` for `MaxAgree` (`main.tex:288-291`). -/
public structure ApproxOpt (α : ℝ) where
  /-- Offline clustering computed on an `n`-vertex instance. -/
  run : ∀ (n : ℕ), SimpleGraph (Fin n) → Clustering n
  /-- Approximation guarantee: `profit G (run n G) ≥ (1 - α / 2) * optProfit G`. -/
  approx_spec : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (1 - α / 2) * (optProfit G : ℝ) ≤ (profit G (run n G) : ℝ)

/-- Canonical exact-optimum instance of `ApproxOpt α` for any `0 ≤ α`. -/
public noncomputable def exactApproxOpt (α : ℝ) (hα : 0 ≤ α) : ApproxOpt α where
  run _ G := exactOpt G
  approx_spec _ G := by
    rw [profit_exactOpt]
    have hnn : (0 : ℝ) ≤ (optProfit G : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Parameter `ε = α ^ (1 / 4 : ℝ)` (`main.tex:302`). -/
public noncomputable def epsOfAlpha (α : ℝ) : ℝ :=
  α ^ (1 / 4 : ℝ)

/-- Defining formula for `epsOfAlpha`. -/
public theorem epsOfAlpha_eq (α : ℝ) : epsOfAlpha α = α ^ (1 / 4 : ℝ) := by
  rfl

/-- `0 < epsOfAlpha α` for `0 < α`. -/
public theorem epsOfAlpha_pos {α : ℝ} (hα : 0 < α) : 0 < epsOfAlpha α :=
  Real.rpow_pos_of_pos hα _

/-- `epsOfAlpha α < 1` for `0 < α < 1`. -/
public theorem epsOfAlpha_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : epsOfAlpha α < 1 := by
  rw [epsOfAlpha_eq]
  exact Real.rpow_lt_one (le_of_lt hα0) hα1 (by norm_num)

/-- `(epsOfAlpha α) ^ 4 = α` for `0 ≤ α`. -/
public theorem epsOfAlpha_pow_four {α : ℝ} (hα : 0 ≤ α) : (epsOfAlpha α) ^ 4 = α := by
  rw [epsOfAlpha_eq, ← Real.rpow_natCast, ← Real.rpow_mul hα]
  norm_num

/-- `OPT'_n` is *large* on `G` if `profit G (approx.run n G) ≥ (1 - α) * n.choose 2`
(`main.tex:293`). -/
public def isLarge (α : ℝ) (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (1 - α) * ((n.choose 2 : ℕ) : ℝ) ≤ (profit G (approx.run n G) : ℝ)

/-- Characterization of `isLarge`. -/
public theorem isLarge_iff (α : ℝ) (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) :
    isLarge α approx G ↔ (1 - α) * ((n.choose 2 : ℕ) : ℝ) ≤ (profit G (approx.run n G) : ℝ) :=
  Iff.rfl

/-- Every 1-vertex graph satisfies `isLarge` trivially since `1.choose 2 = 0`. -/
public theorem isLarge_one (α : ℝ) (approx : ApproxOpt α) (G : SimpleGraph (Fin 1)) :
    isLarge α approx G := by
  rw [isLarge_iff]
  simp

/-- If `optProfit G ≥ (1 - α / 2) * n.choose 2` and `α ∈ (0, 1)`, then `OPT'` is large
(`main.tex:291`). -/
public theorem isLarge_of_optProfit_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (hopt : (1 - α / 2) * ((n.choose 2 : ℕ) : ℝ) ≤ (optProfit G : ℝ)) :
    isLarge α approx G := by
  rw [isLarge_iff]
  have hspec := approx.approx_spec n G
  have hnn : (0 : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (1 - α / 2) * ((1 - α / 2) * ((n.choose 2 : ℕ) : ℝ)) ≤
      (1 - α / 2) * (optProfit G : ℝ) :=
    mul_le_mul_of_nonneg_left hopt (by linarith)
  have h2 : (1 - α) * ((n.choose 2 : ℕ) : ℝ) ≤
      (1 - α / 2) * ((1 - α / 2) * ((n.choose 2 : ℕ) : ℝ)) := by
    nlinarith [sq_nonneg α]
  linarith

/-- If `isLarge α approx G`, then `cost G (approx.run n G) ≤ α * n.choose 2`. -/
public theorem cost_le_alpha_choose_two_of_isLarge {α : ℝ} (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hl : isLarge α approx G) :
    (cost G (approx.run n G) : ℝ) ≤ α * ((n.choose 2 : ℕ) : ℝ) := by
  rw [isLarge_iff] at hl
  have hsum : (cost G (approx.run n G) : ℝ) + (profit G (approx.run n G) : ℝ) =
      ((n.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast cost_add_profit G (approx.run n G)
  linarith

/-- For every `n : ℕ`, `(n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2`. -/
public theorem choose_two_le_sq_div_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have hr : 2 * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hnat
  linarith

/-- If `isLarge α approx G` and `0 ≤ α`, then `cost G (approx.run n G) ≤ α * n ^ 2 / 2`. -/
public theorem cost_le_alpha_sq_div_two_of_isLarge {α : ℝ} (hα : 0 ≤ α) (approx : ApproxOpt α)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hl : isLarge α approx G) :
    (cost G (approx.run n G) : ℝ) ≤ α * (n : ℝ) ^ 2 / 2 := by
  have h1 := cost_le_alpha_choose_two_of_isLarge approx G hl
  have h2 := mul_le_mul_of_nonneg_left (choose_two_le_sq_div_two n) hα
  linarith

/-! ### `Finset ℕ` Embeddings, Half-Containment, Large Clusters, and Top-`k` Selection -/

/-- Embed a vertex subset `A : Finset (Fin m)` into `Finset ℕ` via `Fin.val`. -/
public def toNatSet {m : ℕ} (A : Finset (Fin m)) : Finset ℕ :=
  A.map ⟨Fin.val, Fin.val_injective⟩

/-- Membership in `toNatSet A`. -/
public theorem mem_toNatSet {m : ℕ} (A : Finset (Fin m)) (x : ℕ) :
    x ∈ toNatSet A ↔ ∃ u ∈ A, u.val = x := by
  simp [toNatSet]

/-- Membership of `u.val` in `toNatSet A`. -/
public theorem val_mem_toNatSet {m : ℕ} (A : Finset (Fin m)) (u : Fin m) :
    u.val ∈ toNatSet A ↔ u ∈ A := by
  simp [toNatSet]

/-- `toNatSet` preserves cardinality. -/
public theorem card_toNatSet {m : ℕ} (A : Finset (Fin m)) : (toNatSet A).card = A.card :=
  Finset.card_map _

/-- `toNatSet` is injective on `Finset (Fin m)`. -/
public theorem toNatSet_injective (m : ℕ) : Function.Injective (@toNatSet m) := by
  intro A B h
  ext u
  rw [← val_mem_toNatSet A u, ← val_mem_toNatSet B u, h]

/-- `toNatSet` preserves disjointness. -/
public theorem disjoint_toNatSet {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    Disjoint (toNatSet A) (toNatSet B) :=
  (Finset.disjoint_map _).2 h

/-- Every element of `toNatSet A` is strictly less than `m`. -/
public theorem lt_of_mem_toNatSet {m : ℕ} {A : Finset (Fin m)} {x : ℕ} (hx : x ∈ toNatSet A) :
    x < m := by
  rw [mem_toNatSet] at hx
  rcases hx with ⟨u, _, rfl⟩
  exact u.isLt

/-- All clusters of `C : Clustering m` embedded as subsets of `ℕ`. -/
public def natParts {m : ℕ} (C : Clustering m) : Finset (Finset ℕ) :=
  C.parts.map ⟨toNatSet, toNatSet_injective m⟩

/-- Membership in `natParts C`. -/
public theorem mem_natParts {m : ℕ} (C : Clustering m) (S : Finset ℕ) :
    S ∈ natParts C ↔ ∃ A ∈ C.parts, toNatSet A = S := by
  simp [natParts]

/-- `toNatSet A ∈ natParts C ↔ A ∈ C.parts`. -/
public theorem toNatSet_mem_natParts {m : ℕ} (C : Clustering m) (A : Finset (Fin m)) :
    toNatSet A ∈ natParts C ↔ A ∈ C.parts := by
  rw [mem_natParts]
  constructor
  · rintro ⟨B, hB, hEq⟩; exact toNatSet_injective m hEq ▸ hB
  · intro hA; exact ⟨A, hA, rfl⟩

/-- Distinct elements of `natParts C` are disjoint. -/
public theorem disjoint_natParts {m : ℕ} (C : Clustering m) {S T : Finset ℕ}
    (hS : S ∈ natParts C) (hT : T ∈ natParts C) (hST : S ≠ T) : Disjoint S T := by
  rw [mem_natParts] at hS hT
  rcases hS with ⟨A, hA, rfl⟩
  rcases hT with ⟨B, hB, rfl⟩
  exact disjoint_toNatSet (C.disjoint hA hB (fun h ↦ hST (congrArg toNatSet h)))

/-- A set `A` is *half-contained* in `B` if `|A ∩ B| > |A| / 2` (`main.tex:301`), written in `ℕ`
without floor rounding as `A.card < 2 * (A ∩ B).card`. -/
public def isHalfContained {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A.card < 2 * (A ∩ B).card

/-- Characterization of `isHalfContained`. -/
public theorem isHalfContained_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    isHalfContained A B ↔ A.card < 2 * (A ∩ B).card :=
  Iff.rfl

/-- Decidability of `isHalfContained`. -/
public instance instDecidableIsHalfContained {α : Type*} [DecidableEq α] (A B : Finset α) :
    Decidable (isHalfContained A B) :=
  decidable_of_iff _ (isHalfContained_iff A B).symm

/-- A set `A` can be half-contained in at most one of any two disjoint sets `B₁, B₂`. -/
public theorem not_isHalfContained_both {α : Type*} [DecidableEq α] {A B₁ B₂ : Finset α}
    (hdisj : Disjoint B₁ B₂) (h1 : isHalfContained A B₁) (h2 : isHalfContained A B₂) : False := by
  rw [isHalfContained_iff] at h1 h2
  have hd : Disjoint (A ∩ B₁) (A ∩ B₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsub : (A ∩ B₁) ∪ (A ∩ B₂) ⊆ A :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hle
  omega

/-- Uniqueness of a half-containing cluster in `C.parts`. -/
public theorem isHalfContained_unique_natParts {m : ℕ} (C : Clustering m) {A B₁ B₂ : Finset ℕ}
    (hB₁ : B₁ ∈ natParts C) (hB₂ : B₂ ∈ natParts C)
    (h1 : isHalfContained A B₁) (h2 : isHalfContained A B₂) : B₁ = B₂ := by
  by_contra hne
  exact not_isHalfContained_both (disjoint_natParts C hB₁ hB₂ hne) h1 h2

/-- A non-singleton set (`2 ≤ A.card`) cannot be half-contained in a singleton (`B.card = 1`). -/
public theorem not_isHalfContained_singleton {α : Type*} [DecidableEq α] {A B : Finset α}
    (hA : 2 ≤ A.card) (hB : B.card = 1) : ¬ isHalfContained A B := by
  rw [isHalfContained_iff]
  have hle : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- A singleton `{v}` is half-contained in `B` iff `v ∈ B`. -/
public theorem isHalfContained_singleton_iff {α : Type*} [DecidableEq α] (v : α) (B : Finset α) :
    isHalfContained {v} B ↔ v ∈ B := by
  rw [isHalfContained_iff, Finset.card_singleton]
  by_cases hv : v ∈ B
  · have h : ({v} : Finset α) ∩ B = {v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ hv⟩⟩
    rw [h, Finset.card_singleton]; simp [hv]
  · have h : ({v} : Finset α) ∩ B = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩; exact hv hx
    rw [h, Finset.card_empty]; simp [hv]

/-- Non-singleton (*large*) clusters of a clustering `C` (`main.tex:470`). -/
public def largeClusters {m : ℕ} (C : Clustering m) : Finset (Finset (Fin m)) :=
  C.parts.filter (fun A ↦ 2 ≤ A.card)

/-- Membership in `largeClusters C`. -/
public theorem mem_largeClusters_iff {m : ℕ} (C : Clustering m) (A : Finset (Fin m)) :
    A ∈ largeClusters C ↔ A ∈ C.parts ∧ 2 ≤ A.card := by
  simp [largeClusters]

/-- Existence of a canonical subset of size `min k S.card` consisting of the largest elements of
`S` by cardinality. -/
private theorem exists_topKClusters {α : Type*} (k : ℕ)
    (S : Finset (Finset α)) :
    ∃ T : Finset (Finset α),
      T ⊆ S ∧ T.card = min k S.card ∧
      ∀ A ∈ T, ∀ B ∈ S, B ∉ T → B.card ≤ A.card := by
  classical
  induction k with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    rcases ih with ⟨T, hTS, hTcard, hTmax⟩
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨A₀, hA₀mem, hA₀max⟩ := Finset.exists_max_image (S \ T) Finset.card hne
      rw [Finset.mem_sdiff] at hA₀mem
      refine ⟨insert A₀ T, Finset.insert_subset hA₀mem.1 hTS, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hA₀mem.2, hTcard]
        have hlt : T.card < S.card := by
          have := Finset.card_sdiff_add_card_eq_card hTS
          have hpos : 0 < (S \ T).card := Finset.card_pos.2 hne
          omega
        omega
      · intro A hA B hB hBnot
        rw [Finset.mem_insert] at hA
        have hBsdiff : B ∈ S \ T := Finset.mem_sdiff.2
          ⟨hB, fun hBT ↦ hBnot (Finset.mem_insert_of_mem hBT)⟩
        rcases hA with rfl | hAT
        · exact hA₀max B hBsdiff
        · exact hTmax A hAT B hB (fun hBT ↦ hBnot (Finset.mem_insert_of_mem hBT))
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hTeq : T = S := Finset.Subset.antisymm hTS hne
      refine ⟨T, hTS, ?_, fun _ _ _ hB hBnot ↦ (hBnot (hTeq.symm ▸ hB)).elim⟩
      rw [hTeq] at hTcard ⊢
      omega

/-- Deterministic selection of the `k` largest sets (by cardinality) from a finite family `S`. -/
public noncomputable def topKClusters {α : Type*} (k : ℕ)
    (S : Finset (Finset α)) : Finset (Finset α) :=
  Classical.choose (exists_topKClusters k S)

/-- `topKClusters k S ⊆ S`. -/
public theorem topKClusters_subset {α : Type*} (k : ℕ)
    (S : Finset (Finset α)) : topKClusters k S ⊆ S :=
  (Classical.choose_spec (exists_topKClusters k S)).1

/-- `(topKClusters k S).card = min k S.card`. -/
public theorem card_topKClusters {α : Type*} (k : ℕ)
    (S : Finset (Finset α)) : (topKClusters k S).card = min k S.card :=
  (Classical.choose_spec (exists_topKClusters k S)).2.1

/-- `(topKClusters k S).card ≤ k`. -/
public theorem card_topKClusters_le {α : Type*} (k : ℕ)
    (S : Finset (Finset α)) : (topKClusters k S).card ≤ k := by
  rw [card_topKClusters]; exact min_le_left _ _

/-- Every set in `topKClusters k S` has cardinality at least that of every set in `S` outside
`topKClusters k S`. -/
public theorem le_card_of_mem_topKClusters {α : Type*} (k : ℕ)
    (S : Finset (Finset α)) {A B : Finset α}
    (hA : A ∈ topKClusters k S) (hB : B ∈ S) (hBnot : B ∉ topKClusters k S) :
    B.card ≤ A.card :=
  (Classical.choose_spec (exists_topKClusters k S)).2.2 A hA B hB hBnot

/-- If `S ⊆ C.parts` and `B ∈ S \ topKClusters k S`, then `(k + 1) * B.card ≤ m`. -/
public theorem card_le_of_not_mem_topKClusters {m : ℕ} (C : Clustering m)
    {S : Finset (Finset (Fin m))} (hS : S ⊆ C.parts) (k : ℕ)
    {B : Finset (Fin m)} (hB : B ∈ S) (hBnot : B ∉ topKClusters k S) :
    (k + 1) * B.card ≤ m := by
  have hk_eq : (topKClusters k S).card = k := by
    have hlt : (topKClusters k S).card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨topKClusters_subset k S, fun h ↦ hBnot (h.symm ▸ hB)⟩)
    rw [card_topKClusters] at hlt ⊢
    omega
  have hsub : insert B (topKClusters k S) ⊆ C.parts :=
    Finset.insert_subset (hS hB) ((topKClusters_subset k S).trans hS)
  have hsum_le : ∑ A ∈ insert B (topKClusters k S), A.card ≤ m := by
    calc ∑ A ∈ insert B (topKClusters k S), A.card
        ≤ ∑ A ∈ C.parts, A.card := Finset.sum_le_sum_of_subset hsub
      _ = (Finset.univ : Finset (Fin m)).card := C.sum_card_parts
      _ = m := Fintype.card_fin m
  have hsum_ge : (k + 1) * B.card ≤ ∑ A ∈ insert B (topKClusters k S), A.card := by
    rw [Finset.sum_insert hBnot]
    have htop : k * B.card ≤ ∑ A ∈ topKClusters k S, A.card := by
      calc k * B.card
          = ∑ _A ∈ topKClusters k S, B.card := by rw [Finset.sum_const, hk_eq, smul_eq_mul]
        _ ≤ ∑ A ∈ topKClusters k S, A.card :=
            Finset.sum_le_sum fun A hA ↦ le_card_of_mem_topKClusters k S hA hB hBnot
    linarith
  exact hsum_ge.trans hsum_le

/-- Version of `card_le_of_not_mem_topKClusters` for `S ⊆ natParts C`. -/
public theorem card_le_of_not_mem_topKClusters_nat {m : ℕ} (C : Clustering m)
    {S : Finset (Finset ℕ)} (hS : S ⊆ natParts C) (k : ℕ)
    {B : Finset ℕ} (hB : B ∈ S) (hBnot : B ∉ topKClusters k S) :
    (k + 1) * B.card ≤ m := by
  have hk_eq : (topKClusters k S).card = k := by
    have hlt : (topKClusters k S).card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨topKClusters_subset k S, fun h ↦ hBnot (h.symm ▸ hB)⟩)
    rw [card_topKClusters] at hlt ⊢
    omega
  have hsub : insert B (topKClusters k S) ⊆ natParts C :=
    Finset.insert_subset (hS hB) ((topKClusters_subset k S).trans hS)
  have hsum_nat : ∑ A ∈ natParts C, A.card = m := by
    rw [natParts, Finset.sum_map]
    simp_rw [Function.Embedding.coeFn_mk, card_toNatSet]
    rw [C.sum_card_parts, Finset.card_univ, Fintype.card_fin]
  have hsum_le : ∑ A ∈ insert B (topKClusters k S), A.card ≤ m := by
    rw [← hsum_nat]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_ge : (k + 1) * B.card ≤ ∑ A ∈ insert B (topKClusters k S), A.card := by
    rw [Finset.sum_insert hBnot]
    have htop : k * B.card ≤ ∑ A ∈ topKClusters k S, A.card := by
      calc k * B.card
          = ∑ _A ∈ topKClusters k S, B.card := by rw [Finset.sum_const, hk_eq, smul_eq_mul]
        _ ≤ ∑ A ∈ topKClusters k S, A.card :=
            Finset.sum_le_sum fun A hA ↦ le_card_of_mem_topKClusters k S hA hB hBnot
    linarith
  exact hsum_ge.trans hsum_le

/-! ### Exponent Thresholds, `\widehat{OPT}_i` Step, and Online Algorithm `Dense` -/

/-- For any `τ > 1` and `x : ℝ`, there exists `j : ℕ` with `x < τ ^ j` (via Bernoulli's
inequality). -/
private theorem exists_lt_pow_of_one_lt {τ : ℝ} (hτ : 1 < τ) (x : ℝ) : ∃ j : ℕ, x < τ ^ j := by
  have hδ : 0 < τ - 1 := by linarith
  let j : ℕ := Nat.floor (max x 0 / (τ - 1)) + 1
  refine ⟨j, ?_⟩
  have hbern : 1 + (j : ℝ) * (τ - 1) ≤ (1 + (τ - 1)) ^ j :=
    one_add_mul_le_pow (by linarith) j
  have hτeq : 1 + (τ - 1) = τ := by ring
  rw [hτeq] at hbern
  have hfl : max x 0 / (τ - 1) < (j : ℝ) := by
    have := Nat.lt_floor_add_one (max x 0 / (τ - 1))
    simpa [j] using this
  have hmul : max x 0 < (j : ℝ) * (τ - 1) := (div_lt_iff₀ hδ).1 hfl
  have hx : x ≤ max x 0 := le_max_left x 0
  linarith

/-- For `1 < τ` and `t : ℕ`, the least exponent `j : ℕ` with `(t : ℝ) < τ ^ j` (and `0` if
`τ ≤ 1`). When `1 < τ` and `1 ≤ t`, `1 ≤ j` and `τ ^ (j - 1) ≤ t < τ ^ j` (`main.tex:296`). -/
public noncomputable def nextTauExp (τ : ℝ) (t : ℕ) : ℕ :=
  @dite _ (1 < τ) (Classical.propDecidable _)
    (fun hτ ↦ @Nat.find (fun j ↦ (t : ℝ) < τ ^ j) (fun _ ↦ Classical.propDecidable _)
      (exists_lt_pow_of_one_lt hτ (t : ℝ)))
    (fun _ ↦ 0)

/-- If `1 < τ`, then `(t : ℝ) < τ ^ nextTauExp τ t`. -/
public theorem lt_pow_nextTauExp {τ : ℝ} (hτ : 1 < τ) (t : ℕ) :
    (t : ℝ) < τ ^ nextTauExp τ t := by
  unfold nextTauExp
  simp only [hτ, ↓reduceDIte]
  exact @Nat.find_spec (fun j ↦ (t : ℝ) < τ ^ j) (fun _ ↦ Classical.propDecidable _)
    (exists_lt_pow_of_one_lt hτ (t : ℝ))

/-- If `1 < τ` and `1 ≤ t`, then `1 ≤ nextTauExp τ t`. -/
public theorem nextTauExp_pos {τ : ℝ} (hτ : 1 < τ) {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ nextTauExp τ t := by
  by_contra h0
  have hEq : nextTauExp τ t = 0 := by omega
  have hlt := lt_pow_nextTauExp hτ t
  rw [hEq, pow_zero] at hlt
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

/-- If `1 < τ` and `1 ≤ t`, then `τ ^ (nextTauExp τ t - 1) ≤ (t : ℝ)`. -/
public theorem pow_pred_nextTauExp_le {τ : ℝ} (hτ : 1 < τ) {t : ℕ} (ht : 1 ≤ t) :
    τ ^ (nextTauExp τ t - 1) ≤ (t : ℝ) := by
  have hpos := nextTauExp_pos hτ ht
  have hlt : nextTauExp τ t - 1 < nextTauExp τ t := by omega
  unfold nextTauExp at hlt ⊢
  simp only [hτ, ↓reduceDIte] at hlt ⊢
  have hmin := @Nat.find_min (fun j ↦ (t : ℝ) < τ ^ j) (fun _ ↦ Classical.propDecidable _)
    (exists_lt_pow_of_one_lt hτ (t : ℝ))
    (@Nat.find (fun j ↦ (t : ℝ) < τ ^ j) (fun _ ↦ Classical.propDecidable _)
      (exists_lt_pow_of_one_lt hτ (t : ℝ)) - 1) hlt
  linarith

/-- Monotonicity of `nextTauExp`: if `τ ^ nextTauExp τ t₁ ≤ t₂`, then
`nextTauExp τ t₁ < nextTauExp τ t₂`. -/
public theorem nextTauExp_lt_of_pow_le {τ : ℝ} (hτ : 1 < τ) {t₁ t₂ : ℕ}
    (hle : τ ^ nextTauExp τ t₁ ≤ (t₂ : ℝ)) :
    nextTauExp τ t₁ < nextTauExp τ t₂ := by
  by_contra hge
  push Not at hge
  have hpow : τ ^ nextTauExp τ t₂ ≤ τ ^ nextTauExp τ t₁ :=
    pow_le_pow_right₀ (le_of_lt hτ) hge
  have hlt := lt_pow_nextTauExp hτ t₂
  linarith

/-- Base step for `\widehat{OPT}_1` (`main.tex:304-307`): keep the `⌊1 / ε ^ 2⌋` largest clusters
of `opt1` and split all other clusters into singletons. -/
public noncomputable def hatOptBase (ε : ℝ) {t : ℕ} (opt1 : Clustering t) : Clustering t :=
  splitExcept opt1 (topKClusters (Nat.floor (1 / ε ^ 2)) opt1.parts)

/-- Marked clusters of `optCur` in the inductive step from `\widehat{OPT}_{i-1}` (represented by
its `Finset ℕ` parts `prevParts`) to `\widehat{OPT}_i` (`main.tex:307-311`). -/
public noncomputable def markedClusters (ε : ℝ) {t : ℕ} (prevParts : Finset (Finset ℕ))
    (optCur : Clustering t) : Finset (Finset (Fin t)) := by
  classical
  let M₁ := Nat.floor (1 / ε)
  let M₂ := Nat.floor (1 / ε ^ 2)
  let topPrev := topKClusters (M₂ - M₁) (prevParts.filter (fun A ↦ 2 ≤ A.card))
  let topCur := topKClusters M₁ optCur.parts
  exact optCur.parts.filter
    (fun D ↦ D ∈ topCur ∨ ∃ A ∈ topPrev, isHalfContained A (toNatSet D))

/-- Inductive step for `\widehat{OPT}_i` (`main.tex:307-311`): keep all marked clusters of
`optCur` and split the remaining vertices into singletons. -/
public noncomputable def hatOptStep (ε : ℝ) {t : ℕ} (prevParts : Finset (Finset ℕ))
    (optCur : Clustering t) : Clustering t :=
  splitExcept optCur (markedClusters ε prevParts optCur)

/-- Every large (non-singleton) cluster of `splitExcept C K` belongs to `K`. -/
public theorem mem_of_large_splitExcept {m : ℕ} (C : Clustering m)
    {K : Finset (Finset (Fin m))} {A : Finset (Fin m)}
    (hA : A ∈ largeClusters (splitExcept C K)) : A ∈ K := by
  rw [mem_largeClusters_iff] at hA
  obtain ⟨u, hu⟩ := (splitExcept C K).nonempty_of_mem_parts hA.1
  have hpart : (splitExcept C K).part u = A := (splitExcept C K).part_eq_of_mem hA.1 hu
  by_cases huK : C.part u ∈ K
  · have hEq : A = C.part u := by
      rw [← hpart]
      ext v
      rw [(splitExcept C K).mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
        part_splitExcept_eq_iff,
        C.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)]
      constructor
      · rintro (rfl | ⟨hEq', _⟩)
        · rfl
        · exact hEq'
      · intro hEq'; exact Or.inr ⟨hEq', hEq'.symm ▸ huK⟩
    exact hEq ▸ huK
  · exfalso
    have hsing : A = {u} := by
      rw [← hpart]
      ext v
      rw [(splitExcept C K).mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
        part_splitExcept_eq_iff, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hEq', hmem⟩)
        · rfl
        · exact (huK (hEq' ▸ hmem)).elim
      · rintro rfl; exact Or.inl rfl
    have hcard := hA.2
    rw [hsing, Finset.card_singleton] at hcard
    omega

/-- Every cluster `D ∈ K ⊆ C.parts` remains a cluster of `splitExcept C K`. -/
public theorem mem_parts_splitExcept_of_mem {m : ℕ} (C : Clustering m)
    {K : Finset (Finset (Fin m))} (hK : K ⊆ C.parts) {D : Finset (Fin m)} (hD : D ∈ K) :
    D ∈ (splitExcept C K).parts := by
  obtain ⟨u, hu⟩ := C.nonempty_of_mem_parts (hK hD)
  have huD : C.part u = D := C.part_eq_of_mem (hK hD) hu
  have hpart : (splitExcept C K).part u = D := by
    ext v
    rw [(splitExcept C K).mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
      part_splitExcept_eq_iff, ← huD,
      C.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)]
    constructor
    · rintro (rfl | ⟨hEq, _⟩)
      · rfl
      · exact hEq
    · intro hEq; exact Or.inr ⟨hEq, hEq.symm ▸ (huD.symm ▸ hD)⟩
  rw [← hpart]
  exact (splitExcept C K).part_mem.2 (Finset.mem_univ u)

/-- Cardinality bound on `markedClusters`: for `0 < ε < 1`,
`(markedClusters ε prevParts optCur).card ≤ ⌊1 / ε ^ 2⌋`. -/
public theorem card_markedClusters_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ}
    (prevParts : Finset (Finset ℕ)) (optCur : Clustering t) :
    (markedClusters ε prevParts optCur).card ≤ Nat.floor (1 / ε ^ 2) := by
  classical
  let M₁ := Nat.floor (1 / ε)
  let M₂ := Nat.floor (1 / ε ^ 2)
  have hM12 : M₁ ≤ M₂ := by
    apply Nat.floor_mono
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hε0) hsq
  let topPrev := topKClusters (M₂ - M₁) (prevParts.filter (fun A ↦ 2 ≤ A.card))
  let topCur := topKClusters M₁ optCur.parts
  let H := optCur.parts.filter (fun D ↦ ∃ A ∈ topPrev, isHalfContained A (toNatSet D))
  have hsub : markedClusters ε prevParts optCur ⊆ topCur ∪ H := by
    intro D hD
    unfold markedClusters at hD
    rw [Finset.mem_filter] at hD
    rw [Finset.mem_union]
    rcases hD.2 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_filter.2 ⟨hD.1, h2⟩)
  have hHcard : H.card ≤ topPrev.card := by
    have hex : ∀ D ∈ H, ∃ A ∈ topPrev, isHalfContained A (toNatSet D) := fun D hD ↦
      (Finset.mem_filter.1 hD).2
    refine Finset.card_le_card_of_injOn
      (fun D ↦ if h : D ∈ H then Classical.choose (hex D h) else ∅) ?_ ?_
    · intro D hD
      rw [Finset.mem_coe] at hD ⊢
      simp only [hD, ↓reduceDIte]
      exact (Classical.choose_spec (hex D hD)).1
    · intro D₁ hD₁ D₂ hD₂ hEq
      rw [Finset.mem_coe] at hD₁ hD₂
      simp only [hD₁, hD₂, ↓reduceDIte] at hEq
      have h1 := (Classical.choose_spec (hex D₁ hD₁)).2
      have h2 := (Classical.choose_spec (hex D₂ hD₂)).2
      rw [hEq] at h1
      have hnat := isHalfContained_unique_natParts optCur
        ((toNatSet_mem_natParts optCur D₁).2 (Finset.mem_filter.1 hD₁).1)
        ((toNatSet_mem_natParts optCur D₂).2 (Finset.mem_filter.1 hD₂).1) h1 h2
      exact toNatSet_injective t hnat
  calc (markedClusters ε prevParts optCur).card
      ≤ (topCur ∪ H).card := Finset.card_le_card hsub
    _ ≤ topCur.card + H.card := Finset.card_union_le _ _
    _ ≤ M₁ + topPrev.card := Nat.add_le_add (card_topKClusters_le _ _) hHcard
    _ ≤ M₁ + (M₂ - M₁) := Nat.add_le_add_left (card_topKClusters_le _ _) _
    _ = M₂ := by omega

/-- Online state maintained by Algorithm `Dense` (`algorithm:dense`, `main.tex:253-285`) after
observing the first `n` vertices. -/
public structure DenseState (n : ℕ) where
  /-- Current online clustering `𝒞` of `Fin n`. -/
  clustering : Clustering n
  /-- Strictly increasing list of update times `t₁ < ... < t_k ≤ n` observed so far. -/
  times : List ℕ
  /-- Last update time `t_k ≤ n` (`0` if `times = []`). -/
  lastT : ℕ
  /-- Proof that `lastT ≤ n`. -/
  hlast : lastT ≤ n
  /-- The `Finset ℕ` clusters of `\widehat{OPT}_k` at the last update time (`∅` if none). -/
  lastHatParts : Finset (Finset ℕ)
  /-- Representative `repr_k(C) ∈ \widehat{OPT}_k` for each vertex's current cluster (`none` if
  undefined). -/
  repr : Fin n → Option (Finset ℕ)

/-- Unique cluster `D ∈ natParts hatCur` in which `A` is half-contained, if one exists. -/
public noncomputable def findHalfContainer {t : ℕ} (hatCur : Clustering t) (A : Finset ℕ) :
    Option (Finset ℕ) :=
  @dite _ (∃ D ∈ natParts hatCur, isHalfContained A D) (Classical.propDecidable _)
    (fun h ↦ some (Classical.choose h))
    (fun _ ↦ none)

/-- Characterization of `findHalfContainer hatCur A = some D`. -/
public theorem findHalfContainer_eq_some_iff {t : ℕ} (hatCur : Clustering t) (A D : Finset ℕ) :
    findHalfContainer hatCur A = some D ↔ D ∈ natParts hatCur ∧ isHalfContained A D := by
  unfold findHalfContainer
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec h
    · intro hD
      exact isHalfContained_unique_natParts hatCur (Classical.choose_spec h).1 hD.1
        (Classical.choose_spec h).2 hD.2
  · simp only [false_iff]
    exact fun hD ↦ h ⟨D, hD⟩

/-- Characterization of `findHalfContainer hatCur A = none`. -/
public theorem findHalfContainer_eq_none_iff {t : ℕ} (hatCur : Clustering t) (A : Finset ℕ) :
    findHalfContainer hatCur A = none ↔ ∀ D ∈ natParts hatCur, ¬ isHalfContained A D := by
  unfold findHalfContainer
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    rcases h with ⟨D, hD, hhc⟩
    exact ⟨D, hD, hhc⟩
  · simp only [true_iff]
    intro D hD hhc; exact h ⟨D, hD, hhc⟩

/-- Single online step of Algorithm `Dense` (`algorithm:dense`, `main.tex:257-284`) upon arrival
of the `(m + 1)`-st vertex. -/
public noncomputable def denseStep (α τ : ℝ) (approx : ApproxOpt α) {m : ℕ}
    (G : SimpleGraph (Fin (m + 1))) (st : DenseState m) : DenseState (m + 1) :=
  let cond : Prop :=
    isLarge α approx G ∧ (st.lastT = 0 ∨ τ ^ nextTauExp τ st.lastT ≤ (m + 1 : ℝ))
  @dite _ cond (Classical.propDecidable _)
    (fun _ ↦
      let optCur := approx.run (m + 1) G
      let hatCur :=
        if st.lastT = 0 then hatOptBase (epsOfAlpha α) optCur
        else hatOptStep (epsOfAlpha α) st.lastHatParts optCur
      if st.lastT = 0 then
        { clustering := hatCur
          times := st.times ++ [m + 1]
          lastT := m + 1
          hlast := le_refl _
          lastHatParts := natParts hatCur
          repr := fun v ↦ some (toNatSet (hatCur.part v)) }
      else
        let lbl : Fin (m + 1) → Finset ℕ ⊕ Finset (Fin m) := fun v ↦
          if hv : v.val < st.lastT then
            match st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
            | some A =>
              match findHalfContainer hatCur A with
              | some D => Sum.inl D
              | none => Sum.inr (st.clustering.part ⟨v.val, lt_of_lt_of_le hv st.hlast⟩)
            | none => Sum.inr (st.clustering.part ⟨v.val, lt_of_lt_of_le hv st.hlast⟩)
          else Sum.inl (toNatSet (hatCur.part v))
        let repr' : Fin (m + 1) → Option (Finset ℕ) := fun v ↦
          if hv : v.val < st.lastT then
            match st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
            | some A => findHalfContainer hatCur A
            | none => none
          else some (toNatSet (hatCur.part v))
        { clustering := clusteringOfLabel lbl
          times := st.times ++ [m + 1]
          lastT := m + 1
          hlast := le_refl _
          lastHatParts := natParts hatCur
          repr := repr' })
    (fun _ ↦
      { clustering := extendSingleton st.clustering
        times := st.times
        lastT := st.lastT
        hlast := st.hlast.trans (Nat.le_succ m)
        lastHatParts := st.lastHatParts
        repr := fun v ↦ if hv : v.val < m then st.repr ⟨v.val, hv⟩ else none })

/-- Online execution of Algorithm `Dense` on an `n`-vertex graph `G`, returning its full
`DenseState n`. -/
public noncomputable def denseState (α τ : ℝ) (approx : ApproxOpt α) :
    ∀ {n : ℕ}, SimpleGraph (Fin n) → DenseState n
  | 0, _ =>
    { clustering := ⊥
      times := []
      lastT := 0
      hlast := le_refl 0
      lastHatParts := ∅
      repr := Fin.elim0 }
  | m + 1, G =>
    denseStep α τ approx G (denseState α τ approx (prefixGraph G m (Nat.le_succ m)))

/-- Basic structural invariants of `denseState`: vertices at or after `lastT` are singletons with
`repr = none`, and `repr` is constant on clusters before `lastT`. -/
public theorem denseState_invariants (α τ : ℝ) (approx : ApproxOpt α) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      let st := denseState α τ approx G
      (∀ v : Fin n, st.lastT ≤ v.val → st.clustering.part v = {v} ∧ st.repr v = none) ∧
      (∀ u v : Fin n, u.val < st.lastT → v.val < st.lastT →
        st.clustering.part u = st.clustering.part v → st.repr u = st.repr v) := by
  intro n
  induction n with
  | zero =>
    intro G; exact ⟨fun v ↦ Fin.elim0 v, fun u ↦ Fin.elim0 u⟩
  | succ m ih =>
    intro G
    let Gprev := prefixGraph G m (Nat.le_succ m)
    let st := denseState α τ approx Gprev
    obtain ⟨hsing, hconst⟩ := ih Gprev
    have hdef : denseState α τ approx G = denseStep α τ approx G st := rfl
    rw [hdef]
    dsimp only [denseStep]
    split_ifs with hcond hzero
    · -- First update time: lastT' = m + 1
      refine ⟨fun v hv ↦ by dsimp only at hv; omega, fun u v _ _ huv ↦ ?_⟩
      simp only [huv]
    · -- Subsequent update time: lastT' = m + 1
      refine ⟨fun v hv ↦ by dsimp only at hv; omega, fun u v _ _ huv ↦ ?_⟩
      let hatCur := hatOptStep (epsOfAlpha α) st.lastHatParts (approx.run (m + 1) G)
      rw [part_clusteringOfLabel_eq_iff] at huv
      dsimp only at huv ⊢
      by_cases hu : u.val < st.lastT <;> by_cases hv : v.val < st.lastT
      · simp only [hu, hv, ↓reduceDIte] at huv ⊢
        cases hru : st.repr ⟨u.val, lt_of_lt_of_le hu st.hlast⟩ with
        | none =>
          cases hrv : st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
          | none => rfl
          | some B =>
            simp only [hru, hrv] at huv
            cases hfb : findHalfContainer hatCur B with
            | none => exact hfb.symm
            | some D =>
              change Sum.inr _ = (match findHalfContainer hatCur B with
                | some D => Sum.inl D | none => Sum.inr _) at huv
              rw [hfb] at huv; simp at huv
        | some A =>
          cases hrv : st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
          | none =>
            simp only [hru, hrv] at huv
            cases hfa : findHalfContainer hatCur A with
            | none => exact hfa
            | some D =>
              change (match findHalfContainer hatCur A with
                | some D => Sum.inl D | none => Sum.inr _) = Sum.inr _ at huv
              rw [hfa] at huv; simp at huv
          | some B =>
            simp only [hru, hrv] at huv
            cases hfa : findHalfContainer hatCur A with
            | none =>
              cases hfb : findHalfContainer hatCur B with
              | none => exact hfa.trans hfb.symm
              | some D =>
                change (match findHalfContainer hatCur A with
                  | some D => Sum.inl D | none => Sum.inr _) =
                  (match findHalfContainer hatCur B with
                  | some D => Sum.inl D | none => Sum.inr _) at huv
                rw [hfa, hfb] at huv; simp at huv
            | some D₁ =>
              cases hfb : findHalfContainer hatCur B with
              | none =>
                change (match findHalfContainer hatCur A with
                  | some D => Sum.inl D | none => Sum.inr _) =
                  (match findHalfContainer hatCur B with
                  | some D => Sum.inl D | none => Sum.inr _) at huv
                rw [hfa, hfb] at huv; simp at huv
              | some D₂ =>
                change (match findHalfContainer hatCur A with
                  | some D => Sum.inl D | none => Sum.inr _) =
                  (match findHalfContainer hatCur B with
                  | some D => Sum.inl D | none => Sum.inr _) at huv
                rw [hfa, hfb] at huv
                simp only [Sum.inl.injEq] at huv
                change findHalfContainer hatCur A = findHalfContainer hatCur B
                rw [hfa, hfb, huv]
      · simp only [hu, hv, ↓reduceDIte] at huv ⊢
        cases hru : st.repr ⟨u.val, lt_of_lt_of_le hu st.hlast⟩ with
        | none => simp [hru] at huv
        | some A =>
          simp only [hru] at huv
          cases hfa : findHalfContainer hatCur A with
          | none =>
            change (match findHalfContainer hatCur A with
              | some D => Sum.inl D | none => Sum.inr _) = Sum.inl _ at huv
            rw [hfa] at huv; simp at huv
          | some D =>
            change (match findHalfContainer hatCur A with
              | some D => Sum.inl D | none => Sum.inr _) = Sum.inl _ at huv
            rw [hfa] at huv
            simp only [Sum.inl.injEq] at huv
            change findHalfContainer hatCur A = some _
            rw [hfa, huv]
      · simp only [hu, hv, ↓reduceDIte] at huv ⊢
        cases hrv : st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
        | none => simp [hrv] at huv
        | some B =>
          simp only [hrv] at huv
          cases hfb : findHalfContainer hatCur B with
          | none =>
            change Sum.inl _ = (match findHalfContainer hatCur B with
              | some D => Sum.inl D | none => Sum.inr _) at huv
            rw [hfb] at huv; simp at huv
          | some D =>
            change Sum.inl _ = (match findHalfContainer hatCur B with
              | some D => Sum.inl D | none => Sum.inr _) at huv
            rw [hfb] at huv
            simp only [Sum.inl.injEq] at huv
            change some _ = findHalfContainer hatCur B
            rw [hfb, huv]
      · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq] at huv ⊢
        rw [huv]
    · -- Non-update step: extendSingleton
      refine ⟨fun v hv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
      · by_cases hvm : v.val < m
        · have hprev := hsing ⟨v.val, hvm⟩ hv
          refine ⟨?_, by simp only [hvm, ↓reduceDIte]; exact hprev.2⟩
          ext x
          rw [(extendSingleton st.clustering).mem_part_iff_part_eq_part
            (Finset.mem_univ x) (Finset.mem_univ v), Finset.mem_singleton]
          by_cases hxm : x.val < m
          · have hcast : (⟨x.val, hxm⟩ : Fin m).castSucc = x := Fin.ext rfl
            have hvcast : (⟨v.val, hvm⟩ : Fin m).castSucc = v := Fin.ext rfl
            rw [← hcast, ← hvcast, part_extendSingleton_castSucc_eq_iff, hprev.1]
            constructor
            · intro hEq
              have hxmem : ⟨x.val, hxm⟩ ∈ ({⟨v.val, hvm⟩} : Finset (Fin m)) := by
                rw [← hEq]; exact st.clustering.mem_part_self.2 (Finset.mem_univ _)
              rw [Finset.mem_singleton] at hxmem
              exact congrArg Fin.castSucc hxmem
            · intro hEq; rw [Fin.castSucc_injective m hEq]; exact hprev.1
          · have hxlast : x = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
            have hne : x ≠ v := by intro h; rw [h] at hxm; exact hxm hvm
            simp only [hne, iff_false]
            intro hEq
            have hpart_last : (extendSingleton st.clustering).part (Fin.last m) = {Fin.last m} := by
              refine Finpartition.part_eq_of_mem _ ?_ (Finset.mem_singleton_self _)
              rw [mem_parts_extendSingleton]; exact Or.inl rfl
            rw [hxlast, hpart_last] at hEq
            have hvmem : v ∈ ({Fin.last m} : Finset (Fin (m + 1))) := by
              rw [hEq]; exact (extendSingleton st.clustering).mem_part_self.2 (Finset.mem_univ _)
            rw [Finset.mem_singleton] at hvmem
            exact hne (hxlast.trans hvmem.symm)
        · have hvlast : v = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          refine ⟨?_, by simp [hvm]⟩
          rw [hvlast]
          refine Finpartition.part_eq_of_mem _ ?_ (Finset.mem_singleton_self _)
          rw [mem_parts_extendSingleton]; exact Or.inl rfl
      · have hum : u.val < m := lt_of_lt_of_le hu st.hlast
        have hvm : v.val < m := lt_of_lt_of_le hv st.hlast
        simp only [hum, hvm, ↓reduceDIte]
        have hcastu : (⟨u.val, hum⟩ : Fin m).castSucc = u := Fin.ext rfl
        have hcastv : (⟨v.val, hvm⟩ : Fin m).castSucc = v := Fin.ext rfl
        rw [← hcastu, ← hcastv, part_extendSingleton_castSucc_eq_iff] at huv
        exact hconst ⟨u.val, hum⟩ ⟨v.val, hvm⟩ hu hv huv

/-- Algorithm `Dense` (`algorithm:dense`, `main.tex:253-285`) as a genuine deterministic online
algorithm `DetOnlineAlg`. -/
public noncomputable def denseAlg (α τ : ℝ) (approx : ApproxOpt α) : DetOnlineAlg where
  run _ G := (denseState α τ approx G).clustering
  no_split := by
    intro m G u v huv
    let Gprev := prefixGraph G m (Nat.le_succ m)
    let st := denseState α τ approx Gprev
    obtain ⟨hsing, hconst⟩ := denseState_invariants α τ approx Gprev
    change (denseStep α τ approx G st).clustering.part u.castSucc =
      (denseStep α τ approx G st).clustering.part v.castSucc
    dsimp only [denseStep]
    split_ifs with hcond hzero
    · -- First update time: st.lastT = 0, so u and v were in singleton clusters!
      have hu := (hsing u (hzero.symm ▸ Nat.zero_le u.val)).1
      have hmem : v ∈ ({u} : Finset (Fin m)) := by
        rw [← hu, huv]; exact st.clustering.mem_part_self.2 (Finset.mem_univ v)
      rw [Finset.mem_singleton] at hmem
      rw [hmem]
    · -- Subsequent update time: u, v either ≥ st.lastT (singletons ⇒ u = v) or < st.lastT!
      rw [part_clusteringOfLabel_eq_iff]
      dsimp only [Fin.val_castSucc]
      by_cases hu : u.val < st.lastT
      · by_cases hv : v.val < st.lastT
        · simp only [hu, hv, ↓reduceDIte]
          have hreq := hconst u v hu hv huv
          have hfinu : (⟨u.val, lt_of_lt_of_le hu st.hlast⟩ : Fin m) = u := Fin.ext rfl
          have hfinv : (⟨v.val, lt_of_lt_of_le hv st.hlast⟩ : Fin m) = v := Fin.ext rfl
          rw [hfinu, hfinv, hreq, huv]
        · have hvge : st.lastT ≤ v.val := by omega
          have hvsing := (hsing v hvge).1
          have humem : u ∈ ({v} : Finset (Fin m)) := by
            rw [← hvsing, ← huv]; exact st.clustering.mem_part_self.2 (Finset.mem_univ u)
          rw [Finset.mem_singleton] at humem
          exact (hv (humem ▸ hu)).elim
      · have huge : st.lastT ≤ u.val := by omega
        have husing := (hsing u huge).1
        have hvmem : v ∈ ({u} : Finset (Fin m)) := by
          rw [← husing, huv]; exact st.clustering.mem_part_self.2 (Finset.mem_univ v)
        rw [Finset.mem_singleton] at hvmem
        rw [hvmem]
    · exact (part_extendSingleton_castSucc_eq_iff st.clustering u v).2 huv

/-- Defining formula for `denseAlg.run`. -/
public theorem denseAlg_run (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) :
    (denseAlg α τ approx).run n G = (denseState α τ approx G).clustering := by
  rfl

/-! ### Update Times Properties & Geometric Sum Bound (`main.tex:293-299`, `400-406`, `418`) -/

/-- The list of update times `t₁ < ... < t_K` for graph `G` (`main.tex:293-299`). -/
public noncomputable def updateTimes (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) : List ℕ :=
  (denseState α τ approx G).times

/-- `denseState` properties on `times` and `lastT`:
1. `times` is strictly increasing;
2. every `t ∈ times` satisfies `1 ≤ t ≤ n` and `isLarge α approx (prefixGraph G t ht)`;
3. `lastT` equals the last element of `times` (or `0` if `times = []`);
4. consecutive elements `t_i, t_{i+1}` satisfy `τ ^ nextTauExp τ t_i ≤ t_{i+1}`;
5. if `1 ≤ n`, then `times` is nonempty;
6. if `isLarge α approx G` and `1 < τ` and `1 ≤ n`, then `(n : ℝ) < τ * (lastT : ℝ)`. -/
public theorem updateTimes_props (α τ : ℝ) (approx : ApproxOpt α) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      let st := denseState α τ approx G
      List.Pairwise (· < ·) st.times ∧
      (∀ t ∈ st.times, 1 ≤ t ∧ ∃ ht : t ≤ n, isLarge α approx (prefixGraph G t ht)) ∧
      (st.times.getLast?.getD 0 = st.lastT) ∧
      (∀ (i : ℕ) (h1 : i + 1 < st.times.length),
        τ ^ nextTauExp τ (st.times[i]'(Nat.lt_of_succ_lt h1)) ≤ (st.times[i + 1]'h1 : ℝ)) ∧
      (1 ≤ n → st.times ≠ []) ∧
      (1 < τ → 1 ≤ n → isLarge α approx G → (n : ℝ) < τ * (st.lastT : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro G
    refine ⟨List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim, rfl,
      fun _ h ↦ by simp [denseState] at h, fun h ↦ by omega, fun _ h ↦ by omega⟩
  | succ m ih =>
    intro G
    let Gprev := prefixGraph G m (Nat.le_succ m)
    let st := denseState α τ approx Gprev
    obtain ⟨hpw, hmem, hlast, hstep, hne, hlt⟩ := ih Gprev
    have hprev_lt : ∀ t ∈ st.times, t ≤ m := fun t ht ↦ by
      rcases (hmem t ht).2 with ⟨h1, _⟩; exact h1
    have hprefix_eq : ∀ {t : ℕ} (ht : t ≤ m),
        prefixGraph Gprev t ht = prefixGraph G t (ht.trans (Nat.le_succ m)) := by
      intro t ht; ext u v; simp [Gprev, prefixGraph_adj]
    have hdef : denseState α τ approx G = denseStep α τ approx G st := rfl
    rw [hdef]
    dsimp only [denseStep]
    split_ifs with hcond hzero
    · -- First update time: m + 1 appended, st.lastT = 0
      have hts_empty : st.times = [] := by
        cases hts : st.times with
        | nil => rfl
        | cons x xs =>
          exfalso
          have hmem_last : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ st.times := by
            rw [hts]; exact List.getLast_mem _
          have hge1 := (hmem _ hmem_last).1
          rw [hts, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs),
            Option.getD_some] at hlast
          change _ = st.lastT at hlast
          omega
      have hts_eq : st.times ++ [m + 1] = [m + 1] := by rw [hts_empty]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hts_eq]; exact List.pairwise_singleton _ _
      · intro t ht
        rw [hts_eq, List.mem_singleton] at ht; subst ht
        refine ⟨by omega, le_refl _, ?_⟩
        have hG : prefixGraph G (m + 1) (le_refl _) = G := by ext u v; simp [prefixGraph_adj]
        rw [hG]; exact hcond.1
      · rw [hts_eq]; rfl
      · intro i h1; rw [hts_eq] at h1; simp at h1
      · intro _; rw [hts_eq]; exact List.cons_ne_nil _ _
      · intro hτ _ _
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith
    · -- Subsequent update time: m + 1 appended, st.lastT > 0
      have hts_ne : st.times ≠ [] := by
        intro hemp; rw [hemp] at hlast; simp at hlast; exact hzero hlast.symm
      have hlast_eq : st.times.getLast hts_ne = st.lastT := by
        rw [List.getLast?_eq_some_getLast hts_ne] at hlast
        exact hlast
      have hcond_tau : τ ^ nextTauExp τ st.lastT ≤ (m + 1 : ℝ) := hcond.2.resolve_left hzero
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        have := hprev_lt a ha; omega
      · intro t ht
        rw [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · obtain ⟨h1, ht', hl⟩ := hmem t ht
          exact ⟨h1, ht'.trans (Nat.le_succ m), hprefix_eq ht' ▸ hl⟩
        · refine ⟨by omega, le_refl _, ?_⟩
          have hG : prefixGraph G (m + 1) (le_refl _) = G := by ext u v; simp [prefixGraph_adj]
          rw [hG]; exact hcond.1
      · simp
      · intro i h1
        rw [List.length_append, List.length_singleton] at h1
        by_cases hi : i + 1 < st.times.length
        · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi), List.getElem_append_left hi]
          exact hstep i hi
        · have hi_eq : i = st.times.length - 1 := by omega
          have hget_i : (st.times ++ [m + 1])[i]'(Nat.lt_of_succ_lt (by simpa using h1)) =
              st.lastT := by
            rw [List.getElem_append_left (by omega)]
            rw [← hlast_eq, List.getLast_eq_getElem]
            congr 1
          have hget_next : (st.times ++ [m + 1])[i + 1]'(by simpa using h1) = m + 1 := by
            rw [List.getElem_append_right (by omega)]
            have h0 : i + 1 - st.times.length = 0 := by omega
            simp [h0]
          rw [hget_i, hget_next]
          push_cast
          exact hcond_tau
      · intro _; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · intro hτ _ _
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith
    · -- Non-update step: st.times unchanged
      refine ⟨hpw, ?_, hlast, hstep, ?_, ?_⟩
      · intro t ht
        obtain ⟨h1, ht', hl⟩ := hmem t ht
        exact ⟨h1, ht'.trans (Nat.le_succ m), hprefix_eq ht' ▸ hl⟩
      · intro _
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exfalso
          exact hcond ⟨isLarge_one α approx G, Or.inl rfl⟩
        · exact hne hmpos
      · intro hτ _ hlG
        have hnot_or : ¬ (st.lastT = 0 ∨ τ ^ nextTauExp τ st.lastT ≤ (m + 1 : ℝ)) :=
          fun h ↦ hcond ⟨hlG, h⟩
        push Not at hnot_or
        have hlast_pos : 1 ≤ st.lastT := by omega
        have hpow_le := pow_pred_nextTauExp_le hτ hlast_pos
        have hexp_pos := nextTauExp_pos hτ hlast_pos
        have hpow_eq : τ ^ nextTauExp τ st.lastT = τ * τ ^ (nextTauExp τ st.lastT - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hexp_pos]
        have hmul : τ * τ ^ (nextTauExp τ st.lastT - 1) ≤ τ * (st.lastT : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith)
        have hlt_m : ((m + 1 : ℕ) : ℝ) < τ ^ nextTauExp τ st.lastT := by
          push_cast; exact hnot_or.2
        linarith

/-- `updateTimes` is strictly increasing. -/
public theorem updateTimes_pairwise_lt (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) : List.Pairwise (· < ·) (updateTimes α τ approx G) :=
  (updateTimes_props α τ approx G).1

/-- `updateTimes` indexing is strictly monotone. -/
public theorem updateTimes_getElem_lt (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {i j : ℕ} (hi : i < (updateTimes α τ approx G).length)
    (hj : j < (updateTimes α τ approx G).length) (hij : i < j) :
    (updateTimes α τ approx G)[i]'hi < (updateTimes α τ approx G)[j]'hj :=
  List.pairwise_iff_getElem.1 (updateTimes_pairwise_lt α τ approx G) i j hi hj hij

/-- `updateTimes` is nonempty whenever `1 ≤ n`. -/
public theorem updateTimes_length_pos (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) : 0 < (updateTimes α τ approx G).length :=
  List.length_pos_of_ne_nil ((updateTimes_props α τ approx G).2.2.2.2.1 hn)

/-- Every update time `t` satisfies `1 ≤ t ≤ n` and `isLarge` on `prefixGraph G t`. -/
public theorem updateTimes_mem_large (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {t : ℕ} (ht : t ∈ updateTimes α τ approx G) :
    1 ≤ t ∧ ∃ htn : t ≤ n, isLarge α approx (prefixGraph G t htn) :=
  (updateTimes_props α τ approx G).2.1 t ht

/-- The last update time `t_K` equals `(denseState α τ approx G).lastT`. -/
public theorem lastUpdateTime_eq_lastT (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length) :
    (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega) =
      (denseState α τ approx G).lastT := by
  have hne : updateTimes α τ approx G ≠ [] := List.ne_nil_of_length_pos hK
  have h := (updateTimes_props α τ approx G).2.2.1
  rw [show (denseState α τ approx G).times = updateTimes α τ approx G from rfl,
    List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_eq_getElem] at h
  exact h

/-- `n < τ * t_K` whenever `1 < τ`, `1 ≤ n`, and `isLarge α approx G` (`main.tex:418`). -/
public theorem lt_tau_mul_lastUpdateTime {α τ : ℝ} (hτ : 1 < τ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) (hl : isLarge α approx G) :
    (n : ℝ) < τ * (((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by
      have := updateTimes_length_pos α τ approx G hn; omega) : ℕ) : ℝ) := by
  rw [lastUpdateTime_eq_lastT α τ approx G (updateTimes_length_pos α τ approx G hn)]
  exact (updateTimes_props α τ approx G).2.2.2.2.2 hτ hn hl

/-- **Geometric sum bound on update times** (`main.tex:400-406`):
`∑_{i=1}^K t_i ≤ ((2 * τ - 1) / (τ - 1)) * t_K` for any `1 < τ` and nonempty `updateTimes`. -/
public theorem sum_updateTimes_le {α τ : ℝ} (hτ : 1 < τ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length) :
    let ts := updateTimes α τ approx G
    ∑ i : Fin ts.length, (ts[i.val] : ℝ) ≤
      ((2 * τ - 1) / (τ - 1)) * (ts[ts.length - 1]'(by change 0 < ts.length at hK; omega) : ℝ) := by
  intro ts
  let K := ts.length
  have hK' : 0 < K := hK
  have hstep := (updateTimes_props α τ approx G).2.2.2.1
  have hmem := (updateTimes_props α τ approx G).2.1
  let e : Fin K → ℕ := fun i ↦ nextTauExp τ ts[i.val]
  have he_lt : ∀ i j : Fin K, i < j → e i < e j := by
    intro i j hij
    have hmono : ∀ a b : ℕ, (hb : b < K) → (hab : a < b) →
        nextTauExp τ (ts[a]'(Nat.lt_trans hab hb)) < nextTauExp τ (ts[b]'hb) := by
      intro a b hb hab
      induction b with
      | zero => omega
      | succ b ih =>
        have hlast_step : nextTauExp τ (ts[b]'(Nat.lt_of_succ_lt hb)) <
            nextTauExp τ (ts[b + 1]'hb) :=
          nextTauExp_lt_of_pow_le hτ (hstep b hb)
        by_cases hEq : a = b
        · subst hEq; exact hlast_step
        · exact lt_trans (ih (Nat.lt_of_succ_lt hb) (by omega)) hlast_step
    exact hmono i.val j.val j.isLt hij
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  let L : ℕ := e lastIdx - 1
  have heLast_pos : 1 ≤ e lastIdx :=
    nextTauExp_pos hτ (hmem _ (List.getElem_mem _)).1
  have hpowL_le : τ ^ L ≤ (ts[K - 1]'(by omega) : ℝ) :=
    pow_pred_nextTauExp_le hτ (hmem _ (List.getElem_mem _)).1
  -- Split the sum into i < K - 1 and i = K - 1!
  let initSet : Finset (Fin K) := Finset.univ.erase lastIdx
  have hsplit : ∑ i : Fin K, (ts[i.val] : ℝ) =
      (∑ i ∈ initSet, (ts[i.val] : ℝ)) + (ts[K - 1]'(by omega) : ℝ) := by
    rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ (fun i : Fin K ↦ (ts[i.val] : ℝ))
      (Finset.mem_univ lastIdx)).symm
  -- Bound ∑_{i ∈ initSet} t_i ≤ ∑_{j ∈ Finset.Icc 1 L} τ^j ≤ (τ / (τ - 1)) * τ^L!
  have hinit_le : ∑ i ∈ initSet, (ts[i.val] : ℝ) ≤ (τ / (τ - 1)) * τ ^ L := by
    have hterm : ∑ i ∈ initSet, (ts[i.val] : ℝ) ≤ ∑ i ∈ initSet, τ ^ (e i) :=
      Finset.sum_le_sum fun i _ ↦ le_of_lt (lt_pow_nextTauExp hτ ts[i.val])
    have hinj : Set.InjOn e (initSet : Set (Fin K)) := by
      intro i _ j _ hEq
      rcases lt_trichotomy i j with h | h | h
      · exact (ne_of_lt (he_lt i j h) hEq).elim
      · exact h
      · exact (ne_of_gt (he_lt j i h) hEq).elim
    have hmap : ∑ i ∈ initSet, τ ^ (e i) = ∑ j ∈ initSet.image e, τ ^ j :=
      (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
    have hsub : initSet.image e ⊆ Finset.Icc 1 L := by
      intro j hj
      rw [Finset.mem_image] at hj
      rcases hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc]
      have hne : i ≠ lastIdx := (Finset.mem_erase.1 hi).1
      have hilt : i < lastIdx := Fin.lt_def.2 (by
        have hne' : i.val ≠ K - 1 := fun h ↦ hne (Fin.ext h)
        dsimp only [lastIdx]
        omega)
      have he1 : 1 ≤ e i := nextTauExp_pos hτ (hmem _ (List.getElem_mem _)).1
      have heL : e i < e lastIdx := he_lt i lastIdx hilt
      exact ⟨he1, by omega⟩
    have hgeom : ∑ j ∈ Finset.Icc 1 L, τ ^ j ≤ (τ / (τ - 1)) * τ ^ L := by
      have hsum_Ico : ∑ j ∈ Finset.Icc 1 L, τ ^ j ≤ ∑ j ∈ Finset.range (L + 1), τ ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg (by linarith) _)
        intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      have hgeo := geom_sum_eq (ne_of_gt hτ) (L + 1)
      have hτpos : 0 < τ - 1 := by linarith
      have hle1 : (τ ^ (L + 1) - 1) / (τ - 1) ≤ τ ^ (L + 1) / (τ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hτpos)
      calc ∑ j ∈ Finset.Icc 1 L, τ ^ j
          ≤ ∑ j ∈ Finset.range (L + 1), τ ^ j := hsum_Ico
        _ = (τ ^ (L + 1) - 1) / (τ - 1) := hgeo
        _ ≤ τ ^ (L + 1) / (τ - 1) := hle1
        _ = (τ / (τ - 1)) * τ ^ L := by rw [pow_succ']; ring
    calc ∑ i ∈ initSet, (ts[i.val] : ℝ)
        ≤ ∑ i ∈ initSet, τ ^ (e i) := hterm
      _ = ∑ j ∈ initSet.image e, τ ^ j := hmap
      _ ≤ ∑ j ∈ Finset.Icc 1 L, τ ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ pow_nonneg (by linarith) _)
      _ ≤ (τ / (τ - 1)) * τ ^ L := hgeom
  have hτ_div : 0 ≤ τ / (τ - 1) := div_nonneg (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hpowL_le hτ_div
  have hcoeff : τ / (τ - 1) + 1 = (2 * τ - 1) / (τ - 1) := by
    have hne : τ - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hsplit]
  calc (∑ i ∈ initSet, (ts[i.val] : ℝ)) + (ts[K - 1]'(by omega) : ℝ)
      ≤ (τ / (τ - 1)) * (ts[K - 1]'(by omega) : ℝ) + (ts[K - 1]'(by omega) : ℝ) := by linarith
    _ = (τ / (τ - 1) + 1) * (ts[K - 1]'(by omega) : ℝ) := by ring
    _ = ((2 * τ - 1) / (τ - 1)) * (ts[K - 1]'(by omega) : ℝ) := by rw [hcoeff]

/-! ### Prefix-Consistency, `\widehat{OPT}_i`, and `lemma:structure1` -/

/-- The offline approximation `OPT'_k` at the `k`-th update time (`0`-indexed, corresponding to
paper index `k + 1`). -/
public noncomputable def optAt (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k < (updateTimes α τ approx G).length) :
    Clustering ((updateTimes α τ approx G)[k]'hk) :=
  approx.run ((updateTimes α τ approx G)[k]'hk)
    (prefixGraph G _ (updateTimes_mem_large α τ approx G (List.getElem_mem hk)).2.choose)

/-- The near-optimal clustering `\widehat{OPT}_k` at the `k`-th update time (`0`-indexed,
corresponding to paper index `k + 1`, `main.tex:304-312`). -/
public noncomputable def hatOptAt (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (hk : k < (updateTimes α τ approx G).length),
      Clustering ((updateTimes α τ approx G)[k]'hk)
  | 0, hk => hatOptBase (epsOfAlpha α) (optAt α τ approx G 0 hk)
  | k + 1, hk =>
    hatOptStep (epsOfAlpha α)
      (natParts (hatOptAt α τ approx G k (Nat.lt_of_succ_lt hk)))
      (optAt α τ approx G (k + 1) hk)

/-- **Lemma `lemma:structure1`** (`main.tex:600-611`):
For `0 < α < 1` and every update index `k`, `\widehat{OPT}_k` has at most `⌊1 / ε ^ 2⌋ ≤ 1 / ε ^ 2`
large (non-singleton) clusters, and every large cluster of `\widehat{OPT}_k` is a cluster of
`OPT'_k`. -/
public theorem lemma_structure1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) (hk : k < (updateTimes α τ approx G).length) :
    ((largeClusters (hatOptAt α τ approx G k hk)).card : ℝ) ≤ 1 / (epsOfAlpha α) ^ 2 ∧
    (largeClusters (hatOptAt α τ approx G k hk)).card ≤ Nat.floor (1 / (epsOfAlpha α) ^ 2) ∧
    ∀ A ∈ largeClusters (hatOptAt α τ approx G k hk),
      A ∈ (optAt α τ approx G k hk).parts := by
  have hε0 : 0 < epsOfAlpha α := epsOfAlpha_pos hα0
  have hε1 : epsOfAlpha α < 1 := epsOfAlpha_lt_one hα0 hα1
  have hfloor_le : (Nat.floor (1 / (epsOfAlpha α) ^ 2) : ℝ) ≤ 1 / (epsOfAlpha α) ^ 2 :=
    Nat.floor_le (by positivity)
  cases k with
  | zero =>
    have hKsub : topKClusters (Nat.floor (1 / (epsOfAlpha α) ^ 2))
        (optAt α τ approx G 0 hk).parts ⊆ (optAt α τ approx G 0 hk).parts :=
      topKClusters_subset _ _
    have hsub : largeClusters (hatOptAt α τ approx G 0 hk) ⊆
        topKClusters (Nat.floor (1 / (epsOfAlpha α) ^ 2)) (optAt α τ approx G 0 hk).parts :=
      fun A hA ↦ mem_of_large_splitExcept _ hA
    have hcard : (largeClusters (hatOptAt α τ approx G 0 hk)).card ≤
        Nat.floor (1 / (epsOfAlpha α) ^ 2) :=
      (Finset.card_le_card hsub).trans (card_topKClusters_le _ _)
    refine ⟨(Nat.cast_le.2 hcard).trans hfloor_le, hcard, fun A hA ↦ hKsub (hsub hA)⟩
  | succ k' =>
    have hKsub : markedClusters (epsOfAlpha α)
        (natParts (hatOptAt α τ approx G k' (Nat.lt_of_succ_lt hk)))
        (optAt α τ approx G (k' + 1) hk) ⊆ (optAt α τ approx G (k' + 1) hk).parts :=
      Finset.filter_subset _ _
    have hsub : largeClusters (hatOptAt α τ approx G (k' + 1) hk) ⊆
        markedClusters (epsOfAlpha α)
          (natParts (hatOptAt α τ approx G k' (Nat.lt_of_succ_lt hk)))
          (optAt α τ approx G (k' + 1) hk) :=
      fun A hA ↦ mem_of_large_splitExcept _ hA
    have hcard : (largeClusters (hatOptAt α τ approx G (k' + 1) hk)).card ≤
        Nat.floor (1 / (epsOfAlpha α) ^ 2) :=
      (Finset.card_le_card hsub).trans (card_markedClusters_le hε0 hε1 _ _)
    refine ⟨(Nat.cast_le.2 hcard).trans hfloor_le, hcard, fun A hA ↦ hKsub (hsub hA)⟩

/-- Cost bound for `\widehat{OPT}_k`: splitting unmarked clusters of `OPT'_k` increases cost by
at most `ε * t_k ^ 2 / 2` (`main.tex:392-395`). -/
public theorem cost_hatOptAt_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) (hk : k < (updateTimes α τ approx G).length) :
    let t := (updateTimes α τ approx G)[k]'hk
    let ht : t ≤ n := (updateTimes_mem_large α τ approx G (List.getElem_mem hk)).2.choose
    (cost (prefixGraph G t ht) (hatOptAt α τ approx G k hk) : ℝ) ≤
      (cost (prefixGraph G t ht) (optAt α τ approx G k hk) : ℝ) +
      epsOfAlpha α * (t : ℝ) ^ 2 / 2 := by
  intro t ht
  have hε0 : 0 < epsOfAlpha α := epsOfAlpha_pos hα0
  have hε1 : epsOfAlpha α < 1 := epsOfAlpha_lt_one hα0 hα1
  cases k with
  | zero =>
    unfold hatOptAt hatOptBase
    refine cost_splitExcept_le _ _ _ (le_of_lt hε0) fun A hA hnot ↦ ?_
    have hnat := card_le_of_not_mem_topKClusters _ (Finset.Subset.refl _) _ hA hnot
    have hgt : 1 / epsOfAlpha α < ((Nat.floor (1 / (epsOfAlpha α) ^ 2) + 1 : ℕ) : ℝ) := by
      have h1 : 1 / epsOfAlpha α ≤ 1 / (epsOfAlpha α) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hε0) (by nlinarith)
      have h2 : 1 / (epsOfAlpha α) ^ 2 < (Nat.floor (1 / (epsOfAlpha α) ^ 2) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast; linarith
    have hr : ((Nat.floor (1 / (epsOfAlpha α) ^ 2) + 1 : ℕ) : ℝ) * (A.card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast hnat
    have hmul : (1 / epsOfAlpha α) * (A.card : ℝ) ≤ (t : ℝ) := by
      calc (1 / epsOfAlpha α) * (A.card : ℝ)
          ≤ ((Nat.floor (1 / (epsOfAlpha α) ^ 2) + 1 : ℕ) : ℝ) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right (le_of_lt hgt) (Nat.cast_nonneg _)
        _ ≤ (t : ℝ) := hr
    have h1 := mul_le_mul_of_nonneg_left hmul (le_of_lt hε0)
    have hcancel : epsOfAlpha α * ((1 / epsOfAlpha α) * (A.card : ℝ)) = (A.card : ℝ) := by
      field_simp
    linarith
  | succ k' =>
    unfold hatOptAt hatOptStep
    refine cost_splitExcept_le _ _ _ (le_of_lt hε0) fun A hA hnot ↦ ?_
    have hnot_top : A ∉ topKClusters (Nat.floor (1 / epsOfAlpha α))
        (optAt α τ approx G (k' + 1) hk).parts := by
      intro hmem
      exact hnot (by
        unfold markedClusters
        exact Finset.mem_filter.2 ⟨hA, Or.inl hmem⟩)
    have hnat := card_le_of_not_mem_topKClusters _ (Finset.Subset.refl _) _ hA hnot_top
    have hgt : 1 / epsOfAlpha α < ((Nat.floor (1 / epsOfAlpha α) + 1 : ℕ) : ℝ) := by
      have h2 := Nat.lt_floor_add_one (1 / epsOfAlpha α)
      push_cast; exact h2
    have hr : ((Nat.floor (1 / epsOfAlpha α) + 1 : ℕ) : ℝ) * (A.card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast hnat
    have hmul : (1 / epsOfAlpha α) * (A.card : ℝ) ≤ (t : ℝ) := by
      calc (1 / epsOfAlpha α) * (A.card : ℝ)
          ≤ ((Nat.floor (1 / epsOfAlpha α) + 1 : ℕ) : ℝ) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right (le_of_lt hgt) (Nat.cast_nonneg _)
        _ ≤ (t : ℝ) := hr
    have h1 := mul_le_mul_of_nonneg_left hmul (le_of_lt hε0)
    have hcancel : epsOfAlpha α * ((1 / epsOfAlpha α) * (A.card : ℝ)) = (A.card : ℝ) := by
      field_simp
    linarith

/-- If `A` is among the `⌊1 / ε ^ 2⌋ - ⌊1 / ε⌋` largest non-singleton clusters of
`\widehat{OPT}_k` and `A` is half-contained in a cluster `D` of `OPT'_{k+1}`, then `D` is kept as
a cluster of `\widehat{OPT}_{k+1}` (`main.tex:308-311`, used in `lemma:inclusion`). -/
public theorem mem_hatOptAt_succ_of_topPrev (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {k : ℕ} (hk1 : k + 1 < (updateTimes α τ approx G).length)
    {A : Finset ℕ}
    (hA : A ∈ topKClusters
      (Nat.floor (1 / (epsOfAlpha α) ^ 2) - Nat.floor (1 / epsOfAlpha α))
      ((natParts (hatOptAt α τ approx G k (Nat.lt_of_succ_lt hk1))).filter (fun S ↦ 2 ≤ S.card)))
    {D : Finset (Fin ((updateTimes α τ approx G)[k + 1]'hk1))}
    (hD : D ∈ (optAt α τ approx G (k + 1) hk1).parts)
    (hhc : isHalfContained A (toNatSet D)) :
    D ∈ (hatOptAt α τ approx G (k + 1) hk1).parts := by
  unfold hatOptAt hatOptStep
  refine mem_parts_splitExcept_of_mem _ (Finset.filter_subset _ _) ?_
  exact Finset.mem_filter.2 ⟨hD, Or.inr ⟨A, hA, hhc⟩⟩

/-- When `t_k < 1 / ε`, `OPT'_k` has at most `t_k ≤ ⌊1 / ε⌋` clusters, so every cluster of `OPT'_k`
is kept unsplit in `\widehat{OPT}_k`, i.e., `\widehat{OPT}_k = OPT'_k`. -/
public theorem hatOptAt_eq_optAt_of_lt_inv_eps {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (τ : ℝ)
    (approx : ApproxOpt α) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (hk : k < (updateTimes α τ approx G).length)
    (hlt : ((updateTimes α τ approx G)[k]'hk : ℝ) < 1 / epsOfAlpha α) :
    hatOptAt α τ approx G k hk = optAt α τ approx G k hk := by
  have hε0 : 0 < epsOfAlpha α := epsOfAlpha_pos hα0
  have hε1 : epsOfAlpha α < 1 := epsOfAlpha_lt_one hα0 hα1
  set C := optAt α τ approx G k hk
  have hparts_le : C.parts.card ≤ (updateTimes α τ approx G)[k]'hk := by
    calc C.parts.card = ∑ _A ∈ C.parts, 1 := by simp
      _ ≤ ∑ A ∈ C.parts, A.card :=
          Finset.sum_le_sum fun A hA ↦ Finset.card_pos.2 (C.nonempty_of_mem_parts hA)
      _ = (updateTimes α τ approx G)[k]'hk := by simpa using C.sum_card_parts
  have hle_fl1 : C.parts.card ≤ Nat.floor (1 / epsOfAlpha α) :=
    hparts_le.trans (Nat.le_floor (le_of_lt hlt))
  have hsplit_all : ∀ K : Finset (Finset (Fin ((updateTimes α τ approx G)[k]'hk))),
      K = C.parts → splitExcept C K = C := by
    rintro K rfl
    have hpart_eq : ∀ u, (splitExcept C C.parts).part u = C.part u := fun u ↦ by
      ext v
      rw [(splitExcept C C.parts).mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
        C.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
        part_splitExcept_eq_iff]
      exact ⟨fun h ↦ h.elim (fun e ↦ congrArg C.part e) And.left,
        fun h ↦ Or.inr ⟨h, C.part_mem.2 (Finset.mem_univ v)⟩⟩
    apply Finpartition.ext; ext A; constructor
    · intro hA; obtain ⟨u, hu⟩ := (splitExcept C C.parts).nonempty_of_mem_parts hA
      rw [← (splitExcept C C.parts).part_eq_of_mem hA hu, hpart_eq]
      exact C.part_mem.2 (Finset.mem_univ u)
    · intro hA; obtain ⟨u, hu⟩ := C.nonempty_of_mem_parts hA
      rw [← C.part_eq_of_mem hA hu, ← hpart_eq]
      exact (splitExcept C C.parts).part_mem.2 (Finset.mem_univ u)
  cases k with
  | zero =>
    unfold hatOptAt hatOptBase; apply hsplit_all
    change topKClusters _ (optAt α τ approx G 0 hk).parts = (optAt α τ approx G 0 hk).parts
    change (optAt α τ approx G 0 hk).parts.card ≤ _ at hle_fl1
    have hfl12 : Nat.floor (1 / epsOfAlpha α) ≤ Nat.floor (1 / (epsOfAlpha α) ^ 2) :=
      Nat.floor_mono (one_div_le_one_div_of_le (sq_pos_of_pos hε0) (by nlinarith))
    exact Finset.eq_of_subset_of_card_le (topKClusters_subset _ (optAt α τ approx G 0 hk).parts)
      (by rw [card_topKClusters]; omega)
  | succ k' =>
    unfold hatOptAt hatOptStep; apply hsplit_all
    change markedClusters _ _ (optAt α τ approx G (k' + 1) hk) =
      (optAt α τ approx G (k' + 1) hk).parts
    change (optAt α τ approx G (k' + 1) hk).parts.card ≤ _ at hle_fl1
    have htop : topKClusters (Nat.floor (1 / epsOfAlpha α)) (optAt α τ approx G (k' + 1) hk).parts =
        (optAt α τ approx G (k' + 1) hk).parts :=
      Finset.eq_of_subset_of_card_le (topKClusters_subset _ _)
        (by rw [card_topKClusters]; omega)
    exact Finset.Subset.antisymm (Finset.filter_subset _ _) fun A hA ↦
      Finset.mem_filter.2 ⟨hA, Or.inl (htop.symm ▸ hA)⟩

/-! ### Module-Boundary Characterization Lemmas for Downstream Forest & Analysis Modules -/

/-- `updateTimes` equals `(denseState α τ approx G).times`. -/
public theorem updateTimes_eq_times (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    updateTimes α τ approx G = (denseState α τ approx G).times := by
  rfl

/-- `updateTimes` on an empty graph is empty. -/
public theorem updateTimes_zero (α τ : ℝ) (approx : ApproxOpt α) (G : SimpleGraph (Fin 0)) :
    updateTimes α τ approx G = [] := by
  rfl

/-- `optAt` definition lemma for downstream modules. -/
public theorem optAt_eq (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k < (updateTimes α τ approx G).length) :
    optAt α τ approx G k hk =
      approx.run ((updateTimes α τ approx G)[k]'hk)
        (prefixGraph G _ (updateTimes_mem_large α τ approx G (List.getElem_mem hk)).2.choose) := by
  rfl

/-- Base equation for `hatOptAt` at `k = 0`. -/
public theorem hatOptAt_zero (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (h0 : 0 < (updateTimes α τ approx G).length) :
    hatOptAt α τ approx G 0 h0 =
      hatOptBase (epsOfAlpha α) (optAt α τ approx G 0 h0) := by
  rfl

/-- Recursive equation for `hatOptAt` at `k + 1`. -/
public theorem hatOptAt_succ (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k + 1 < (updateTimes α τ approx G).length) :
    hatOptAt α τ approx G (k + 1) hk =
      hatOptStep (epsOfAlpha α)
        (natParts (hatOptAt α τ approx G k (Nat.lt_of_succ_lt hk)))
        (optAt α τ approx G (k + 1) hk) := by
  rfl

/-- Prefix relation for `updateTimes`: adding one vertex either leaves `updateTimes` unchanged or
appends `m + 1`. -/
public theorem updateTimes_isPrefix_succ (α τ : ℝ) (approx : ApproxOpt α) {m : ℕ}
    (G : SimpleGraph (Fin (m + 1))) :
    List.IsPrefix (updateTimes α τ approx (prefixGraph G m (Nat.le_succ m)))
      (updateTimes α τ approx G) := by
  unfold updateTimes
  have hdef : denseState α τ approx G =
      denseStep α τ approx G (denseState α τ approx (prefixGraph G m (Nat.le_succ m))) := rfl
  rw [hdef]; dsimp only [denseStep]
  split_ifs <;> simp [List.prefix_append]

/-- Three-way characterization of the online step `denseState` from `m` to `m + 1` (exposes all
fields of `denseStep` to `DenseForest.lean` without exposing `denseStep`'s definition). -/
public theorem denseState_succ_cases (α τ : ℝ) (approx : ApproxOpt α) {m : ℕ}
    (G : SimpleGraph (Fin (m + 1))) :
    let st := denseState α τ approx (prefixGraph G m (Nat.le_succ m))
    let st' := denseState α τ approx G
    let optCur := approx.run (m + 1) G
    (st.lastT = 0 ∧
      st'.times = st.times ++ [m + 1] ∧
      st'.lastT = m + 1 ∧
      st'.clustering = hatOptBase (epsOfAlpha α) optCur ∧
      st'.lastHatParts = natParts (hatOptBase (epsOfAlpha α) optCur) ∧
      ∀ v, st'.repr v = some (toNatSet ((hatOptBase (epsOfAlpha α) optCur).part v))) ∨
    (st.lastT ≠ 0 ∧
      let hatCur := hatOptStep (epsOfAlpha α) st.lastHatParts optCur
      let lbl : Fin (m + 1) → Finset ℕ ⊕ Finset (Fin m) := fun v ↦
        if hv : v.val < st.lastT then
          match st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
          | some A =>
            match findHalfContainer hatCur A with
            | some D => Sum.inl D
            | none => Sum.inr (st.clustering.part ⟨v.val, lt_of_lt_of_le hv st.hlast⟩)
          | none => Sum.inr (st.clustering.part ⟨v.val, lt_of_lt_of_le hv st.hlast⟩)
        else Sum.inl (toNatSet (hatCur.part v))
      st'.times = st.times ++ [m + 1] ∧
      st'.lastT = m + 1 ∧
      st'.clustering = clusteringOfLabel lbl ∧
      st'.lastHatParts = natParts hatCur ∧
      ∀ v, st'.repr v =
        if hv : v.val < st.lastT then
          match st.repr ⟨v.val, lt_of_lt_of_le hv st.hlast⟩ with
          | some A => findHalfContainer hatCur A
          | none => none
        else some (toNatSet (hatCur.part v))) ∨
    (st'.times = st.times ∧
      st'.lastT = st.lastT ∧
      st'.clustering = extendSingleton st.clustering ∧
      st'.lastHatParts = st.lastHatParts ∧
      ∀ v, st'.repr v = if hv : v.val < m then st.repr ⟨v.val, hv⟩ else none) := by
  intro st st' optCur
  have hdef : st' = denseStep α τ approx G st := rfl
  rw [hdef]; dsimp only [denseStep]
  split_ifs with hcond hzero
  · left
    exact ⟨hzero, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  · right; left
    exact ⟨hzero, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  · right; right
    exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩

end Papers.arxiv_1001_0920
