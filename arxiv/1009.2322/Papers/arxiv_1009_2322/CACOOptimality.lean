module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Wun-Tat Chan, Francis Y. L. Chin,
   Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang, "Deterministic Online Call Control in
   Cellular Networks and Triangle-Free Cellular Networks", arXiv:1009.2322,
   https://arxiv.org/abs/1009.2322. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2322.CACO

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 2: Optimality of CACO Among Symmetric Color-Partition + Shared-Pool Algorithms

Formalization of the optimality proof in Section 2 of *Deterministic Online Call Control in
Cellular Networks and Triangle-Free Cellular Networks* (`arXiv:1009.2322`, `main.tex:495-528`,
Figure 2): among all online algorithms that partition the `ω` frequencies into three symmetric
color-dedicated pools `F_R, F_G, F_B` of size `p` and one shared pool `F_S` of size `q`
(`3p + q = ω`), CACO (`p : q = 2 : 1`) is best possible and no algorithm in this class achieves
competitive ratio better than `7/3`.

## Main definitions

- `gadgetCenter`, `gadgetLeaf`: pairwise non-adjacent copies of the 4-cell star gadget
  (Figure 2) embedded in `triGrid`.
- `cacoOptSeq1`, `cacoOptSeq2`: the two adversarial request sequences on `M` disjoint copies of
  the gadget.

## Main results

- `colorPoolAlg_lower_bound_single`: single-gadget lower bound (`M = 1`, `main.tex:504-522`).
- `colorPoolAlg_asymptoticCompetitiveRatio_ge`: asymptotic lower bound `7 / 3 ≤ R_{A(p,q)}^∞`
  for every symmetric color-partition + shared-pool algorithm with `3p + q > 0`.
-/

public section

namespace Papers.arxiv_1009_2322

open scoped BigOperators ENNReal

/-- Center cell of the `m`-th disjoint copy of the 4-cell star gadget (`main.tex:505-528`,
Figure 2) in `triGrid`. -/
def gadgetCenter (m : ℕ) : ℤ × ℤ := (4 * (m : ℤ), 0)

/-- The three pairwise non-adjacent neighbors of `gadgetCenter m`, all sharing color
`(triColor (gadgetCenter m)).next`. -/
def gadgetLeaf (m : ℕ) : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (4 * (m : ℤ) + 1, 0)
  | ⟨1, _⟩ => (4 * (m : ℤ) - 1, 1)
  | ⟨2, _⟩ => (4 * (m : ℤ), -1)

/-- Each leaf of copy `m` is adjacent to the center of copy `m`. -/
theorem gadgetCenter_adj_leaf (m : ℕ) (j : Fin 3) :
    triGrid.Adj (gadgetCenter m) (gadgetLeaf m j) := by
  fin_cases j <;> (rw [triGrid_adj_iff, triAdj_iff]; dsimp [gadgetCenter, gadgetLeaf]; omega)

/-- Leaves of the same or different copies are pairwise distinct whenever `(m₁, j₁) ≠ (m₂, j₂)`. -/
theorem gadgetLeaf_ne {m₁ m₂ : ℕ} {j₁ j₂ : Fin 3} (h : m₁ ≠ m₂ ∨ j₁ ≠ j₂) :
    gadgetLeaf m₁ j₁ ≠ gadgetLeaf m₂ j₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> intro heq <;>
    simp only [gadgetLeaf, Prod.mk.injEq] at heq <;> omega

/-- Leaves across all copies form an independent set in `triGrid`. -/
theorem gadgetLeaf_not_adj (m₁ m₂ : ℕ) (j₁ j₂ : Fin 3) :
    ¬ triGrid.Adj (gadgetLeaf m₁ j₁) (gadgetLeaf m₂ j₂) := by
  fin_cases j₁ <;> fin_cases j₂ <;>
    (rw [triGrid_adj_iff, triAdj_iff]; dsimp [gadgetLeaf]; omega)

/-- Centers of distinct (or equal) copies are non-adjacent. -/
theorem gadgetCenter_not_adj {m₁ m₂ : ℕ} :
    ¬ triGrid.Adj (gadgetCenter m₁) (gadgetCenter m₂) := by
  rw [triGrid_adj_iff, triAdj_iff]
  dsimp [gadgetCenter]
  omega

/-- No center of copy `m₁` is adjacent to a leaf of a distinct copy `m₂`. -/
theorem gadgetCenter_not_adj_leaf_of_ne {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (j : Fin 3) :
    ¬ triGrid.Adj (gadgetCenter m₁) (gadgetLeaf m₂ j) := by
  fin_cases j <;> (rw [triGrid_adj_iff, triAdj_iff]; dsimp [gadgetCenter, gadgetLeaf]; omega)

/-- Centers and leaves are always distinct cells. -/
theorem gadgetCenter_ne_leaf (m₁ m₂ : ℕ) (j : Fin 3) :
    gadgetCenter m₁ ≠ gadgetLeaf m₂ j := by
  fin_cases j <;> intro heq <;> simp only [gadgetCenter, gadgetLeaf, Prod.mk.injEq] at heq <;> omega

/-- Step-1 request sequence on `M` disjoint copies: `ω` requests at each `gadgetCenter m`
(`m < M`). -/
def cacoOptSeq1 (ω M : ℕ) : List (ℤ × ℤ) :=
  (List.range M).flatMap fun m ↦ List.replicate ω (gadgetCenter m)

/-- Step-2 request suffix on `M` disjoint copies: `ω` requests at each of the 3 leaves of each
copy `m < M`. -/
def cacoOptSeq2Suffix (ω M : ℕ) : List (ℤ × ℤ) :=
  (List.range M).flatMap fun m ↦
    List.replicate ω (gadgetLeaf m 0) ++
    List.replicate ω (gadgetLeaf m 1) ++
    List.replicate ω (gadgetLeaf m 2)

/-- Combined Step-1 + Step-2 request sequence on `M` disjoint copies (`main.tex:506-515`). -/
def cacoOptSeq2 (ω M : ℕ) : List (ℤ × ℤ) :=
  cacoOptSeq1 ω M ++ cacoOptSeq2Suffix ω M

/-- Monotonicity of `optCount` under prepending requests (rejecting the prefix preserves any
valid offline assignment on the suffix). -/
theorem optCount_le_optCount_append_left {V : Type*} (G : SimpleGraph V) (ω : ℕ)
    (σ₁ σ₂ : List V) :
    optCount G ω σ₂ ≤ optCount G ω (σ₁ ++ σ₂) := by
  rcases exists_opt_assignment G ω σ₂ with ⟨f, hf, hf_eq⟩
  rw [← hf_eq]
  let f2 : Fin (σ₁ ++ σ₂).length → Option (Fin ω) := fun i ↦
    if h : i.val < σ₁.length then
      none
    else
      f ⟨i.val - σ₁.length, by
        have hi : i.val < σ₁.length + σ₂.length := by simpa [List.length_append] using i.isLt
        omega⟩
  have hvalid : IsValidAssignment G ω (σ₁ ++ σ₂) f2 := by
    rw [isValidAssignment_iff]
    intro i j c hi hj hrel
    have hi_ge : ¬ i.val < σ₁.length := by intro hlt; simp [f2, hlt] at hi
    have hj_ge : ¬ j.val < σ₁.length := by intro hlt; simp [f2, hlt] at hj
    simp only [f2, hi_ge, hj_ge, ↓reduceDIte] at hi hj
    have hi_lt : i.val - σ₁.length < σ₂.length := by
      have : i.val < σ₁.length + σ₂.length := by simpa [List.length_append] using i.isLt
      omega
    have hj_lt : j.val - σ₁.length < σ₂.length := by
      have : j.val < σ₁.length + σ₂.length := by simpa [List.length_append] using j.isLt
      omega
    let i' : Fin σ₂.length := ⟨i.val - σ₁.length, hi_lt⟩
    let j' : Fin σ₂.length := ⟨j.val - σ₁.length, hj_lt⟩
    have hi_get : (σ₁ ++ σ₂)[i] = σ₂[i'] := by
      change (σ₁ ++ σ₂)[i.val] = σ₂[i.val - σ₁.length]'hi_lt
      exact List.getElem_append_right (Nat.le_of_not_lt hi_ge)
    have hj_get : (σ₁ ++ σ₂)[j] = σ₂[j'] := by
      change (σ₁ ++ σ₂)[j.val] = σ₂[j.val - σ₁.length]'hj_lt
      exact List.getElem_append_right (Nat.le_of_not_lt hj_ge)
    rw [hi_get, hj_get] at hrel
    have heq := (isValidAssignment_iff.mp hf) i' j' c hi hj hrel
    have hval : i.val - σ₁.length = j.val - σ₁.length := congrArg Fin.val heq
    exact Fin.ext (by omega)
  have hacc : acceptedCount f2 = acceptedCount f := by
    rw [acceptedCount_eq_card, acceptedCount_eq_card]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.val - σ₁.length, by
        have hge : ¬ i.val < σ₁.length := by
          intro hlt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f2, hlt, ↓reduceDIte,
            Option.isSome_none, Bool.false_eq_true] at hi
        have hlen : i.val < σ₁.length + σ₂.length := by simpa [List.length_append] using i.isLt
        omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hge : ¬ i.val < σ₁.length := by intro hlt; simp [f2, hlt] at hi
      simpa [f2, hge] using hi
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 : ¬ i₁.val < σ₁.length := by intro hlt; simp [f2, hlt] at hi₁
      have h2 : ¬ i₂.val < σ₁.length := by intro hlt; simp [f2, hlt] at hi₂
      have hval : i₁.val - σ₁.length = i₂.val - σ₁.length := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨σ₁.length + k.val, by simp [List.length_append, k.isLt]⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬ σ₁.length + k.val < σ₁.length := by omega
        simpa [f2, hnot] using hk
      · exact Fin.ext (by simp)
  rw [← hacc]
  exact acceptedCount_le_optCount hvalid

private theorem requestCount_flatMap_replicate {V : Type*} [DecidableEq V] {n ω : ℕ}
    (f : ℕ → V) (hf : ∀ i < n, ∀ j < n, f i = f j → i = j) (i : ℕ) (hi : i < n) :
    cellRequestCount ((List.range n).flatMap fun m ↦ List.replicate ω (f m)) (f i) = ω := by
  have hsum : ∀ l : List ℕ,
      cellRequestCount (l.flatMap fun m ↦ List.replicate ω (f m)) (f i) =
        (l.map fun m ↦ cellRequestCount (List.replicate ω (f m)) (f i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t iht =>
      rw [List.flatMap_cons, cellRequestCount_append, iht, List.map_cons, List.sum_cons]
  rw [hsum]
  have hsub : ∀ l : List ℕ, l.Nodup → (∀ m ∈ l, m < n) →
      (l.map fun m ↦ cellRequestCount (List.replicate ω (f m)) (f i)).sum =
        if i ∈ l then ω else 0 := by
    intro l hnd hlt
    induction l with
    | nil => simp
    | cons a t iht =>
      rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
      rw [List.map_cons, List.sum_cons, iht hndt (fun m hm ↦ hlt m (List.mem_cons_of_mem a hm)),
        cellRequestCount_replicate]
      by_cases hai : a = i
      · subst hai
        simp [hat]
      · have hne : f a ≠ f i := fun h ↦ hai (hf a (hlt a List.mem_cons_self) i hi h)
        simp [hne, Ne.symm hai]
  rw [hsub (List.range n) List.nodup_range (fun m hm ↦ List.mem_range.mp hm)]
  simp [List.mem_range.mpr hi]

/-- Exact optimal offline count on `cacoOptSeq1 ω M`: `optCount = M * ω`. -/
theorem optCount_cacoOptSeq1 (ω M : ℕ) :
    optCount triGrid ω (cacoOptSeq1 ω M) = M * ω := by
  have hle : optCount triGrid ω (cacoOptSeq1 ω M) ≤ M * ω := by
    have hlen : (cacoOptSeq1 ω M).length = M * ω := by
      simp [cacoOptSeq1, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [← hlen]
    exact optCount_le_length triGrid ω (cacoOptSeq1 ω M)
  have hge : M * ω ≤ optCount triGrid ω (cacoOptSeq1 ω M) := by
    let cells := (List.range M).map gadgetCenter
    have hnd : cells.Nodup := by
      refine List.Nodup.map ?_ List.nodup_range
      intro a b hab
      simp only [gadgetCenter, Prod.mk.injEq] at hab
      omega
    have hind : ∀ u ∈ cells, ∀ v ∈ cells, ¬ triGrid.Adj u v := by
      intro u hu v hv
      rcases List.mem_map.mp hu with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨b, _, rfl⟩
      exact gadgetCenter_not_adj
    have hseq : cacoOptSeq1 ω M = cells.flatMap fun v ↦ List.replicate ω v := by
      simp [cacoOptSeq1, cells, List.flatMap_map]
    rcases exists_valid_on_indep_cells triGrid ω cells hnd hind with ⟨f, hf, hacc⟩
    have hacc' : acceptedCount f = M * ω := by
      simpa [cells] using hacc
    rw [← hacc', hseq]
    exact acceptedCount_le_optCount hf
  omega

/-- Lower bound on optimal offline count on `cacoOptSeq2 ω M`: `3 * M * ω ≤ optCount`. -/
theorem le_optCount_cacoOptSeq2 (ω M : ℕ) :
    3 * M * ω ≤ optCount triGrid ω (cacoOptSeq2 ω M) := by
  let leafCells : List (ℤ × ℤ) :=
    (List.range M).flatMap fun m ↦ [gadgetLeaf m 0, gadgetLeaf m 1, gadgetLeaf m 2]
  have hnd : leafCells.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro m _
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      exact ⟨⟨gadgetLeaf_ne (Or.inr (by decide)), gadgetLeaf_ne (Or.inr (by decide))⟩,
        gadgetLeaf_ne (Or.inr (by decide))⟩
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro m₁ m₂ hne x hx₁ hx₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;>
        exact gadgetLeaf_ne (Or.inl hne) h
  have hind : ∀ u ∈ leafCells, ∀ v ∈ leafCells, ¬ triGrid.Adj u v := by
    intro u hu v hv
    rcases List.mem_flatMap.mp hu with ⟨m₁, _, hu'⟩
    rcases List.mem_flatMap.mp hv with ⟨m₂, _, hv'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' hv'
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      exact gadgetLeaf_not_adj _ _ _ _
  have hsuf : cacoOptSeq2Suffix ω M = leafCells.flatMap fun v ↦ List.replicate ω v := by
    have hflat : ∀ l : List ℕ,
        (l.flatMap fun m ↦
          List.replicate ω (gadgetLeaf m 0) ++ List.replicate ω (gadgetLeaf m 1) ++
            List.replicate ω (gadgetLeaf m 2)) =
        (l.flatMap fun m ↦ [gadgetLeaf m 0, gadgetLeaf m 1, gadgetLeaf m 2]).flatMap
          fun v ↦ List.replicate ω v := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← iht]
        simp only [List.append_assoc]
    exact hflat (List.range M)
  rcases exists_valid_on_indep_cells triGrid ω leafCells hnd hind with ⟨f, hf, hacc⟩
  have hllen : leafCells.length = 3 * M := by
    simp [leafCells, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.mul_comm]
  have hsuf_opt : 3 * M * ω ≤ optCount triGrid ω (cacoOptSeq2Suffix ω M) := by
    rw [hsuf, ← hllen, ← hacc]
    exact acceptedCount_le_optCount hf
  exact le_trans hsuf_opt (optCount_le_optCount_append_left triGrid ω _ _)

/-- Upper bound on `colorPoolAlg` accepted count on `cacoOptSeq1`: at most `M * (p + q)`. -/
theorem colorPoolAlg_accepted_cacoOptSeq1_le (p q M : ℕ) :
    (colorPoolAlg triGrid triColor (3 * p + q) p q).accepted (cacoOptSeq1 (3 * p + q) M) ≤
      M * (p + q) := by
  let ω := 3 * p + q
  let A := colorPoolAlg triGrid triColor ω p q
  let U : Finset (ℤ × ℤ) := (Finset.range M).image gadgetCenter
  have hU : ∀ v ∈ cacoOptSeq1 ω M, v ∈ U := by
    intro v hv
    rcases List.mem_flatMap.mp hv with ⟨m, hm, hrep⟩
    rw [List.eq_of_mem_replicate hrep]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm), rfl⟩
  change A.accepted (cacoOptSeq1 ω M) ≤ M * (p + q)
  rw [← A.sum_cellAccepted (cacoOptSeq1 ω M) U hU]
  have hcell : ∀ v ∈ U, A.cellAccepted (cacoOptSeq1 ω M) v ≤ p + q := by
    intro v _
    have hadd := colorPoolAlg_cellAccepted_eq_add triGrid triColor ω p q (cacoOptSeq1 ω M) v
    have hcc := colorPoolCellColorCount_le triGrid triColor (ω := ω) (p := p) (q := q)
      (by omega) (cacoOptSeq1 ω M) v
    have hsh := colorPoolCellSharedCount_le triGrid triColor (ω := ω) (p := p) (q := q)
      (by omega) (cacoOptSeq1 ω M) v
    change (colorPoolAlg triGrid triColor ω p q).cellAccepted (cacoOptSeq1 ω M) v ≤ p + q
    omega
  calc
    ∑ v ∈ U, A.cellAccepted (cacoOptSeq1 ω M) v ≤ ∑ _v ∈ U, (p + q) := Finset.sum_le_sum hcell
    _ = U.card * (p + q) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M * (p + q) := by
      have hcard : U.card ≤ M := le_trans Finset.card_image_le (by simp)
      exact Nat.mul_le_mul_right _ hcard

/-- After Step 1 (`cacoOptSeq1 (3 * p + q) M`), every center `gadgetCenter m` (`m < M`) holds
every frequency in the shared pool `F_S`. -/
theorem colorPoolAlg_cacoOptSeq1_uses_all_shared (p q M : ℕ) {m : ℕ} (hm : m < M) :
    sharedPoolFreq (3 * p + q) p q ⊆
      (colorPoolAlg triGrid triColor (3 * p + q) p q).cellFreqs (cacoOptSeq1 (3 * p + q) M)
        (gadgetCenter m) := by
  let ω := 3 * p + q
  let A := colorPoolAlg triGrid triColor ω p q
  let σ₁ := cacoOptSeq1 ω M
  intro f hf
  by_contra hnot
  have hcnt : cellRequestCount σ₁ (gadgetCenter m) = ω :=
    requestCount_flatMap_replicate gadgetCenter (fun i _ j _ h ↦ by
      simp only [gadgetCenter, Prod.mk.injEq] at h; omega) m hm
  have hadd := colorPoolAlg_cellAccepted_eq_add triGrid triColor ω p q σ₁ (gadgetCenter m)
  have hcc := colorPoolCellColorCount_le triGrid triColor (ω := ω) (p := p) (q := q)
    (by omega) σ₁ (gadgetCenter m)
  have hsh_lt := colorPoolCellSharedCount_lt_of_notMem triGrid triColor (ω := ω) (p := p) (q := q)
    (by omega) σ₁ (gadgetCenter m) hf hnot
  have hrej : A.cellAccepted σ₁ (gadgetCenter m) < cellRequestCount σ₁ (gadgetCenter m) := by
    change (colorPoolAlg triGrid triColor ω p q).cellAccepted σ₁ (gadgetCenter m) < _
    omega
  have hspec := colorPoolAlg_rejected_spec triGrid triColor ω p q σ₁ (gadgetCenter m) hrej
  rcases hspec.2 f hf with hv | ⟨u, huv, hu⟩
  · exact hnot hv
  · have hu_mem : u ∈ σ₁ := by
      by_contra hnu
      have h0 : A.cellAccepted σ₁ u = 0 := A.cellAccepted_eq_zero_of_notMem hnu
      have hcard : (A.cellFreqs σ₁ u).card = 0 := by
        rw [A.card_cellFreqs_eq_cellAccepted σ₁ u, h0]
      exact Finset.notMem_empty f ((Finset.card_eq_zero.mp hcard) ▸ hu)
    rcases List.mem_flatMap.mp hu_mem with ⟨m', _, hrep⟩
    rw [List.eq_of_mem_replicate hrep] at huv
    exact gadgetCenter_not_adj huv

/-- Upper bound on `colorPoolAlg` accepted count on `cacoOptSeq2`: at most `M * (4 * p + q)`
(all shared frequencies are blocked at every leaf by its adjacent center). -/
theorem colorPoolAlg_accepted_cacoOptSeq2_le (p q M : ℕ) :
    (colorPoolAlg triGrid triColor (3 * p + q) p q).accepted (cacoOptSeq2 (3 * p + q) M) ≤
      M * (4 * p + q) := by
  let ω := 3 * p + q
  let A := colorPoolAlg triGrid triColor ω p q
  let σ₂ := cacoOptSeq2 ω M
  let UC : Finset (ℤ × ℤ) := (Finset.range M).image gadgetCenter
  let UL : Finset (ℤ × ℤ) :=
    (Finset.range M).biUnion fun m ↦ {gadgetLeaf m 0, gadgetLeaf m 1, gadgetLeaf m 2}
  have hdisj : Disjoint UC UL := by
    rw [Finset.disjoint_left]
    intro x hxC hxL
    rcases Finset.mem_image.mp hxC with ⟨m₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp hxL with ⟨m₂, _, hxL'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL'
    rcases hxL' with h | h | h
    · exact gadgetCenter_ne_leaf m₁ m₂ 0 h
    · exact gadgetCenter_ne_leaf m₁ m₂ 1 h
    · exact gadgetCenter_ne_leaf m₁ m₂ 2 h
  have hU : ∀ v ∈ σ₂, v ∈ UC ∪ UL := by
    intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · rcases List.mem_flatMap.mp hv1 with ⟨m, hm, hrep⟩
      rw [List.eq_of_mem_replicate hrep]
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm), rfl⟩)
    · rcases List.mem_flatMap.mp hv2 with ⟨m, hm, hmem⟩
      refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm), ?_⟩)
      simp only [List.mem_append] at hmem
      rcases hmem with (h | h) | h
      · rw [List.eq_of_mem_replicate h]; simp
      · rw [List.eq_of_mem_replicate h]; simp
      · rw [List.eq_of_mem_replicate h]; simp
  change A.accepted σ₂ ≤ M * (4 * p + q)
  rw [← A.sum_cellAccepted σ₂ (UC ∪ UL) hU, Finset.sum_union hdisj]
  have hC : ∀ v ∈ UC, A.cellAccepted σ₂ v ≤ p + q := by
    intro v _
    have hadd := colorPoolAlg_cellAccepted_eq_add triGrid triColor ω p q σ₂ v
    have hcc := colorPoolCellColorCount_le triGrid triColor (ω := ω) (p := p) (q := q)
      (by omega) σ₂ v
    have hsh := colorPoolCellSharedCount_le triGrid triColor (ω := ω) (p := p) (q := q)
      (by omega) σ₂ v
    change (colorPoolAlg triGrid triColor ω p q).cellAccepted σ₂ v ≤ p + q
    omega
  have hL : ∀ v ∈ UL, A.cellAccepted σ₂ v ≤ p := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨m, hm, hvm⟩
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hadj : triGrid.Adj (gadgetCenter m) v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with rfl | rfl | rfl
      · exact gadgetCenter_adj_leaf m 0
      · exact gadgetCenter_adj_leaf m 1
      · exact gadgetCenter_adj_leaf m 2
    have hsh_center : sharedPoolFreq ω p q ⊆ A.cellFreqs σ₂ (gadgetCenter m) :=
      Finset.Subset.trans (colorPoolAlg_cacoOptSeq1_uses_all_shared p q M hm_lt)
        (A.cellFreqs_subset_append (cacoOptSeq1 ω M) (cacoOptSeq2Suffix ω M) (gadgetCenter m))
    have hdisj_cv : Disjoint (A.cellFreqs σ₂ (gadgetCenter m)) (A.cellFreqs σ₂ v) :=
      A.disjoint_cellFreqs_of_adj σ₂ hadj
    have hdisj_sh : Disjoint (A.cellFreqs σ₂ v) (sharedPoolFreq ω p q) := by
      rw [Finset.disjoint_left]
      intro f hfv hfsh
      exact Finset.disjoint_left.mp hdisj_cv (hsh_center hfsh) hfv
    have hsh0 := colorPoolCellSharedCount_eq_zero_of_disjoint triGrid triColor ω p q σ₂ v hdisj_sh
    have hadd := colorPoolAlg_cellAccepted_eq_add triGrid triColor ω p q σ₂ v
    have hcc := colorPoolCellColorCount_le triGrid triColor (ω := ω) (p := p) (q := q)
      (by omega) σ₂ v
    change (colorPoolAlg triGrid triColor ω p q).cellAccepted σ₂ v ≤ p
    omega
  have hUC_card : UC.card ≤ M := le_trans Finset.card_image_le (by simp)
  have hUL_card : UL.card ≤ 3 * M := by
    calc
      UL.card ≤ ∑ _m ∈ Finset.range M, ({gadgetLeaf _m 0, gadgetLeaf _m 1, gadgetLeaf _m 2} :
          Finset (ℤ × ℤ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range M, 3 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        calc
          ({gadgetLeaf m 0, gadgetLeaf m 1, gadgetLeaf m 2} : Finset (ℤ × ℤ)).card
              ≤ ({gadgetLeaf m 1, gadgetLeaf m 2} : Finset (ℤ × ℤ)).card + 1 :=
            Finset.card_insert_le _ _
          _ ≤ ({gadgetLeaf m 2} : Finset (ℤ × ℤ)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      _ = 3 * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  calc
    ∑ v ∈ UC, A.cellAccepted σ₂ v + ∑ v ∈ UL, A.cellAccepted σ₂ v
        ≤ ∑ _v ∈ UC, (p + q) + ∑ _v ∈ UL, p :=
      Nat.add_le_add (Finset.sum_le_sum hC) (Finset.sum_le_sum hL)
    _ = UC.card * (p + q) + UL.card * p := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ M * (p + q) + (3 * M) * p :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hUC_card) (Nat.mul_le_mul_right _ hUL_card)
    _ = M * (4 * p + q) := by ring

/-- **Optimality of CACO (single 4-cell star, Fig. 2, `main.tex:495-528`)**:
For any symmetric color-partition + shared-pool algorithm with `|F_R| = |F_G| = |F_B| = p` and
`|F_S| = q` (`ω = 3p + q > 0`), there exists a request sequence `σ` with `0 < O(σ)` and
`7 * A(σ) ≤ 3 * O(σ)`. -/
theorem colorPoolAlg_lower_bound_single {p q : ℕ} (hω : 0 < 3 * p + q) :
    ∃ σ : List (ℤ × ℤ),
      0 < optCount triGrid (3 * p + q) σ ∧
      7 * (colorPoolAlg triGrid triColor (3 * p + q) p q).accepted σ ≤
        3 * optCount triGrid (3 * p + q) σ := by
  by_cases h : 2 * q ≤ p
  · refine ⟨cacoOptSeq1 (3 * p + q) 1, ?_, ?_⟩
    · rw [optCount_cacoOptSeq1]; omega
    · rw [optCount_cacoOptSeq1]
      have hA := colorPoolAlg_accepted_cacoOptSeq1_le p q 1
      omega
  · refine ⟨cacoOptSeq2 (3 * p + q) 1, ?_, ?_⟩
    · have hO := le_optCount_cacoOptSeq2 (3 * p + q) 1
      omega
    · have hO := le_optCount_cacoOptSeq2 (3 * p + q) 1
      have hA := colorPoolAlg_accepted_cacoOptSeq2_le p q 1
      omega

/-- **Optimality of CACO (asymptotic competitive ratio, `main.tex:495-528`)**:
Every symmetric color-partition + shared-pool algorithm `A(p, q)` (`3p + q > 0`) on the cellular
network has asymptotic competitive ratio at least `7 / 3`. -/
theorem colorPoolAlg_asymptoticCompetitiveRatio_ge {p q : ℕ} (hω : 0 < 3 * p + q) :
    (7 : ℝ≥0∞) / 3 ≤
      asymptoticCompetitiveRatio triGrid (3 * p + q)
        (colorPoolAlg triGrid triColor (3 * p + q) p q) := by
  refine le_asymptoticCompetitiveRatio_of_unbounded (p := 3) (q := 7) (by omega) ?_
  intro N
  let M := N + 1
  by_cases h : 2 * q ≤ p
  · refine ⟨cacoOptSeq1 (3 * p + q) M, ?_, ?_, ?_⟩
    · rw [optCount_cacoOptSeq1]
      have : M * 1 ≤ M * (3 * p + q) := Nat.mul_le_mul_left M hω
      omega
    · rw [optCount_cacoOptSeq1]
      exact Nat.mul_pos (Nat.succ_pos N) hω
    · rw [optCount_cacoOptSeq1]
      have hA := colorPoolAlg_accepted_cacoOptSeq1_le p q M
      calc
        7 * (colorPoolAlg triGrid triColor (3 * p + q) p q).accepted
              (cacoOptSeq1 (3 * p + q) M)
            ≤ 7 * (M * (p + q)) := Nat.mul_le_mul_left 7 hA
        _ = M * (7 * p + 7 * q) := by ring
        _ ≤ M * (9 * p + 3 * q) := Nat.mul_le_mul_left M (by omega)
        _ = 3 * (M * (3 * p + q)) := by ring
  · refine ⟨cacoOptSeq2 (3 * p + q) M, ?_, ?_, ?_⟩
    · have hO := le_optCount_cacoOptSeq2 (3 * p + q) M
      have : 3 * M * 1 ≤ 3 * M * (3 * p + q) := Nat.mul_le_mul_left (3 * M) hω
      omega
    · have hO := le_optCount_cacoOptSeq2 (3 * p + q) M
      have hpos : 0 < 3 * M * (3 * p + q) := Nat.mul_pos (by omega) hω
      omega
    · have hO := le_optCount_cacoOptSeq2 (3 * p + q) M
      have hA := colorPoolAlg_accepted_cacoOptSeq2_le p q M
      calc
        7 * (colorPoolAlg triGrid triColor (3 * p + q) p q).accepted
              (cacoOptSeq2 (3 * p + q) M)
            ≤ 7 * (M * (4 * p + q)) := Nat.mul_le_mul_left 7 hA
        _ = M * (28 * p + 7 * q) := by ring
        _ ≤ M * (27 * p + 9 * q) := Nat.mul_le_mul_left M (by omega)
        _ = 3 * (3 * M * (3 * p + q)) := by ring
        _ ≤ 3 * optCount triGrid (3 * p + q) (cacoOptSeq2 (3 * p + q) M) :=
          Nat.mul_le_mul_left 3 hO

/-- Combining Theorem 6 and the Section 2 optimality lower bound, the exact asymptotic competitive
ratio of Algorithm **CACO** on `triGrid` for every bandwidth `ω = 7 * k` (`k ≥ 1`) is `7 / 3`. -/
theorem cacoCellular_asymptoticCompetitiveRatio_eq {k : ℕ} (hk : 0 < k) :
    asymptoticCompetitiveRatio triGrid (7 * k) (cacoCellularAlg (7 * k)) = (7 : ℝ≥0∞) / 3 := by
  have hle := cacoCellular_asymptoticCompetitiveRatio_le hk
  have hge : (7 : ℝ≥0∞) / 3 ≤
      asymptoticCompetitiveRatio triGrid (7 * k) (cacoCellularAlg (7 * k)) := by
    rw [cacoCellularAlg_eq_colorPoolAlg (7 * k)]
    have hdiv : 7 * k / 7 = k := Nat.mul_div_right k (by omega)
    rw [hdiv]
    have h7 : 3 * (2 * k) + k = 7 * k := by omega
    have h := colorPoolAlg_asymptoticCompetitiveRatio_ge (p := 2 * k) (q := k) (by omega)
    exact h7 ▸ h
  exact le_antisymm hle hge

end Papers.arxiv_1009_2322

end
