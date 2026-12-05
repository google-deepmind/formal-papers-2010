module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.AlgDomGrow
public import Papers.arxiv_1011_0620.DominationGrowth
public import Papers.arxiv_1011_0620.TarjanBridges

/-!
# Combined Coloring and Ear-Cover Invariant for Algorithm 1

This module constructs the linear-time coloring combiner and proves the ear-coloring and
tree-prefix invariants along operational traces `AlgDomGrowTrace` of `algDomGrow` (inside
`namespace Papers.arxiv_1011_0620`):

1. **Computable combined coloring (`encodeEarPoolColor`, `algDomGrowCombinedEdge`,
   `algDomGrowCombineTable`, `algDomGrowLabeling`)**:
   - Encodes pool `A` (`k + 1` colors) and pool `B` (`k` colors) into `Fin (2 * k + 1)`, combines
     them with any `Fin c₀`-coloring of `G.induce Dk` into `Fin (c₀ + (2 * k + 1))`, and
     constructs the explicit `Fin n → Fin n → Fin (c₀ + (2 * k + 1))` edge-coloring table in
     `∑ v, (A.adj v).length` steps.
2. **Ear-coloring and tree-prefix invariant (`algDomGrow_dk_subset_dNext`,
   `algDomGrow_dNext_connected`, `algDomGrow_ear_cover`, `algDomGrow_pec_dNext`)**:
   - Proves by operational trace induction on `AlgDomGrowTrace` that `parentEdgeColour` never
     conflicts along shared tree prefixes, `earCol` is symmetric and evenly colors every `Dk`-ear
     in `dNext \ Dk` via `evenEarColor` (with `P.length = depth m + 1 + depth (m + 1)`), and
     `G.induce dNext` remains connected.

## Main declarations

- `encodeEarPoolColor`, `algDomGrowCombinedEdge`, `algDomGrowCombinedSym2`,
  `algDomGrowCombineRow`, `algDomGrowCombineLoop`, `algDomGrowCombineTable`, `baseEdgeLabeling`,
  `algDomGrowLabeling`, `algDomGrowLabeling_apply`, `algDomGrowLabeling_mk`,
  `algDomGrow_combineTable_spec`
- `algDomGrow_dk_subset_dNext`, `algDomGrow_dNext_visited`, `algDomGrow_dNext_connected`,
  `algDomGrow_earCol_symm`, `algDomGrow_earCol_adj_dNext`, `algDomGrow_pec_dNext`,
  `algDomGrow_ear_cover`

## Source correspondence

Corresponds to `main.tex` (Section 3.1.2 and Algorithm 1).
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Computable Fresh-Color Encoding and $O(m)$ Coloring Combiner -/

section CombinedColoring

/-- Encode two-pool ear color `c : ℕ ⊕ ℕ` into `Fin (2 * k + 1)`: pool `A` (`Sum.inl a`) maps to
`0 .. k` (`k + 1` colors) and pool `B` (`Sum.inr b`) maps to `k + 1 .. 2 * k` (`k` colors). -/
@[expose]
def encodeEarPoolColor (k : ℕ) : ℕ ⊕ ℕ → Fin (2 * k + 1)
  | Sum.inl a =>
    if h : a < k + 1 then
      ⟨a, Nat.lt_of_lt_of_le h (Nat.succ_le_succ
        (Nat.le_trans (Nat.le_add_left k k) (Nat.le_of_eq (Nat.two_mul k).symm)))⟩
    else ⟨0, Nat.succ_pos (2 * k)⟩
  | Sum.inr b =>
    if h : b < k then
      ⟨(k + 1) + b, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left h (k + 1))
        ((Nat.add_right_comm k 1 k).trans (congrArg (· + 1) (Nat.two_mul k).symm))⟩
    else ⟨0, Nat.succ_pos (2 * k)⟩

lemma encodeEarPoolColor_def (k : ℕ) (c : ℕ ⊕ ℕ) :
    encodeEarPoolColor k c = match c with
      | Sum.inl a =>
        if h : a < k + 1 then
          ⟨a, Nat.lt_of_lt_of_le h (Nat.succ_le_succ
            (Nat.le_trans (Nat.le_add_left k k) (Nat.le_of_eq (Nat.two_mul k).symm)))⟩
        else ⟨0, Nat.succ_pos (2 * k)⟩
      | Sum.inr b =>
        if h : b < k then
          ⟨(k + 1) + b, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left h (k + 1))
            ((Nat.add_right_comm k 1 k).trans (congrArg (· + 1) (Nat.two_mul k).symm))⟩
        else ⟨0, Nat.succ_pos (2 * k)⟩ := by
  cases c <;> rfl

private lemma encodeEarPoolColor_inj_of_budget {k : ℕ} {c₁ c₂ : ℕ ⊕ ℕ}
    (hc₁ : match c₁ with | Sum.inl a => a < k + 1 | Sum.inr b => b < k)
    (hc₂ : match c₂ with | Sum.inl a => a < k + 1 | Sum.inr b => b < k)
    (heq : encodeEarPoolColor k c₁ = encodeEarPoolColor k c₂) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp only [encodeEarPoolColor, hc₁, hc₂] at heq
  · exact congrArg Sum.inl (Fin.mk.inj heq)
  · have := Fin.mk.inj heq; omega
  · have := Fin.mk.inj heq; omega
  · have := Fin.mk.inj heq; exact congrArg Sum.inr (by omega)

/-- Computable symmetric combined edge color on `Fin n` taking values in `Fin (c₀ + (2 * k + 1))`.
Edges inside `Dk` use `baseCol`; edges outside `Dk` use `earCol` shifted by `c₀`. -/
@[expose]
def algDomGrowCombinedEdge {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (u v : Fin n) : Fin (c₀ + (2 * k + 1)) :=
  if u ∈ Dk ∧ v ∈ Dk then
    match (if u ≤ v then baseCol u v else baseCol v u) with
    | some c => c.castAdd (2 * k + 1)
    | none => Fin.natAdd c₀ ⟨0, Nat.succ_pos (2 * k)⟩
  else
    let col := match earCol u v with
      | some c => encodeEarPoolColor k c
      | none => ⟨0, Nat.succ_pos (2 * k)⟩
    Fin.natAdd c₀ col

lemma algDomGrowCombinedEdge_def {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (u v : Fin n) :
    algDomGrowCombinedEdge Dk baseCol k earCol u v =
      (if u ∈ Dk ∧ v ∈ Dk then
        match (if u ≤ v then baseCol u v else baseCol v u) with
        | some c => c.castAdd (2 * k + 1)
        | none => Fin.natAdd c₀ ⟨0, Nat.succ_pos (2 * k)⟩
      else
        let col := match earCol u v with
          | some c => encodeEarPoolColor k c
          | none => ⟨0, Nat.succ_pos (2 * k)⟩
        Fin.natAdd c₀ col) := rfl

lemma algDomGrowCombinedEdge_of_mem {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) {u v : Fin n} (hu : u ∈ Dk) (hv : v ∈ Dk) :
    algDomGrowCombinedEdge Dk baseCol k earCol u v =
      match (if u ≤ v then baseCol u v else baseCol v u) with
      | some c => c.castAdd (2 * k + 1)
      | none => Fin.natAdd c₀ ⟨0, Nat.succ_pos (2 * k)⟩ := by
  simp [algDomGrowCombinedEdge, hu, hv]

lemma algDomGrowCombinedEdge_of_not_mem {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) {u v : Fin n}
    (hnot : ¬ (u ∈ Dk ∧ v ∈ Dk)) :
    algDomGrowCombinedEdge Dk baseCol k earCol u v =
      Fin.natAdd c₀ (match earCol u v with
        | some c => encodeEarPoolColor k c
        | none => ⟨0, Nat.succ_pos (2 * k)⟩) := by
  simp [algDomGrowCombinedEdge, hnot]

private lemma sym_min_ite {n : ℕ} {α : Type*} (f : Fin n → Fin n → α) (u v : Fin n) :
    (if u ≤ v then f u v else f v u) = (if v ≤ u then f v u else f u v) := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h.le, not_le_of_gt h]
  · simp
  · simp [h.le, not_le_of_gt h]

/-- Computable unordered-pair (`Sym2`) combined edge coloring derived from
`algDomGrowCombinedEdge` when `earCol` is symmetric. -/
@[expose]
def algDomGrowCombinedSym2 {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ u v, earCol u v = earCol v u) :
    Sym2 (Fin n) → Fin (c₀ + (2 * k + 1)) :=
  Sym2.lift ⟨algDomGrowCombinedEdge Dk baseCol k earCol, fun u v ↦ by
    simp only [algDomGrowCombinedEdge, and_comm (a := u ∈ Dk), sym_min_ite baseCol u v, hsym u v]⟩

lemma algDomGrowCombinedSym2_mk {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ u v, earCol u v = earCol v u)
    (u v : Fin n) :
    algDomGrowCombinedSym2 Dk baseCol k earCol hsym s(u, v) =
      algDomGrowCombinedEdge Dk baseCol k earCol u v := rfl

/-- Scan neighbors `rem` of vertex `u`, writing combined edge colors symmetrically into table
`tbl` and incrementing `steps`. -/
@[expose]
def algDomGrowCombineRow {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (u : Fin n) :
    List (Fin n) → (Fin n → Fin n → Fin (c₀ + (2 * k + 1))) → ℕ →
    (Fin n → Fin n → Fin (c₀ + (2 * k + 1))) × ℕ
  | [], tbl, steps => (tbl, steps)
  | v :: rem, tbl, steps =>
    let col := algDomGrowCombinedEdge Dk baseCol k earCol u v
    let tbl' := fun a b ↦ if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then col else tbl a b
    algDomGrowCombineRow Dk baseCol k earCol u rem tbl' (steps + 1)

/-- Outer loop of the computable $O(m)$ coloring-combiner pass over vertices `vs`. -/
@[expose]
def algDomGrowCombineLoop {n c₀ : ℕ} (A : AdjListGraph n) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) :
    List (Fin n) → (Fin n → Fin n → Fin (c₀ + (2 * k + 1))) → ℕ →
    (Fin n → Fin n → Fin (c₀ + (2 * k + 1))) × ℕ
  | [], tbl, steps => (tbl, steps)
  | u :: rest, tbl, steps =>
    let res := algDomGrowCombineRow Dk baseCol k earCol u (A.adj u) tbl steps
    algDomGrowCombineLoop A Dk baseCol k earCol rest res.1 res.2

/-- Computable $O(m)$-step coloring combiner returning `(table, combineSteps)` on `Fin n` edges. -/
@[expose]
def algDomGrowCombineTable {n c₀ : ℕ} (A : AdjListGraph n) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) :
    (Fin n → Fin n → Fin (c₀ + (2 * k + 1))) × ℕ :=
  algDomGrowCombineLoop A Dk baseCol k earCol (List.finRange n)
    (fun _ _ ↦ Fin.natAdd c₀ ⟨0, Nat.succ_pos (2 * k)⟩) 0

lemma algDomGrowCombineTable_def {n c₀ : ℕ} (A : AdjListGraph n) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) :
    algDomGrowCombineTable A Dk baseCol k earCol =
      algDomGrowCombineLoop A Dk baseCol k earCol (List.finRange n)
        (fun _ _ ↦ Fin.natAdd c₀ ⟨0, Nat.succ_pos (2 * k)⟩) 0 :=
  rfl

/-- Induced-subgraph `EdgeLabeling (Fin c₀)` on `G.induce Dk` extracted from a partial table
`baseCol : Fin n → Fin n → Option (Fin c₀)` covering all edges inside `Dk`. -/
@[expose]
def baseEdgeLabeling {n c₀ : ℕ} (G : SimpleGraph (Fin n)) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀))
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then baseCol u v else baseCol v u).isSome) :
    (G.induce (Dk : Set (Fin n))).EdgeLabeling (Fin c₀) :=
  fun e ↦
    let s := Sym2.lift ⟨fun u v ↦ if u ≤ v then baseCol u v else baseCol v u,
      fun u v ↦ by
        rcases lt_trichotomy u v with h | rfl | h
        · simp [h.le, not_le_of_gt h]
        · simp
        · simp [h.le, not_le_of_gt h]⟩ (Sym2.map Subtype.val e.1)
    have hs : s.isSome := by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with | _ u v => exact hbase u.1 v.1 u.2 v.2 he'
    s.get hs

lemma baseEdgeLabeling_mk {n c₀ : ℕ} {G : SimpleGraph (Fin n)} {Dk : Finset (Fin n)}
    {baseCol : Fin n → Fin n → Option (Fin c₀)}
    (hbase : ∀ u v, u ∈ Dk → v ∈ Dk → G.Adj u v →
      (if u ≤ v then baseCol u v else baseCol v u).isSome)
    {u v : Fin n} (hu : u ∈ Dk) (hv : v ∈ Dk) (huv : G.Adj u v) :
    some (baseEdgeLabeling G Dk baseCol hbase ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩) =
      if u ≤ v then baseCol u v else baseCol v u := by
  simp [baseEdgeLabeling, Option.some_get]

/-- Induced-subgraph `EdgeLabeling (Fin (c₀ + (2 * k + 1)))` on `G.induce (dNext : Set (Fin n))`
obtained from `algDomGrowCombinedSym2`. -/
@[expose]
def algDomGrowLabeling {n c₀ : ℕ} (G : SimpleGraph (Fin n)) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ u v, earCol u v = earCol v u)
    (dNext : Finset (Fin n)) :
    (G.induce (dNext : Set (Fin n))).EdgeLabeling (Fin (c₀ + (2 * k + 1))) :=
  EdgeLabeling.ofSym2 _ (algDomGrowCombinedSym2 Dk baseCol k earCol hsym ∘ Sym2.map Subtype.val)

lemma algDomGrowLabeling_apply {n c₀ : ℕ} (G : SimpleGraph (Fin n)) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ u v, earCol u v = earCol v u)
    (dNext : Finset (Fin n)) (e : (G.induce (dNext : Set (Fin n))).edgeSet) :
    algDomGrowLabeling G Dk baseCol k earCol hsym dNext e =
      algDomGrowCombinedSym2 Dk baseCol k earCol hsym (Sym2.map Subtype.val e.1) := rfl

lemma algDomGrowLabeling_mk {n c₀ : ℕ} (G : SimpleGraph (Fin n)) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ u v, earCol u v = earCol v u)
    (dNext : Finset (Fin n)) {u v : Fin n} (hu : u ∈ dNext) (hv : v ∈ dNext)
    (huv : G.Adj u v) :
    algDomGrowLabeling G Dk baseCol k earCol hsym dNext ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩ =
      algDomGrowCombinedEdge Dk baseCol k earCol u v := rfl

private lemma algDomGrowCombineRow_preserve {n c₀ : ℕ} (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ a b, earCol a b = earCol b a)
    (u : Fin n) : ∀ (rem : List (Fin n)) (tbl : Fin n → Fin n → Fin (c₀ + (2 * k + 1))) (steps : ℕ),
    (∀ a b, tbl a b = algDomGrowCombinedEdge Dk baseCol k earCol a b →
      (algDomGrowCombineRow Dk baseCol k earCol u rem tbl steps).1 a b =
        algDomGrowCombinedEdge Dk baseCol k earCol a b) ∧
    (∀ v ∈ rem, (algDomGrowCombineRow Dk baseCol k earCol u rem tbl steps).1 u v =
      algDomGrowCombinedEdge Dk baseCol k earCol u v) ∧
    (algDomGrowCombineRow Dk baseCol k earCol u rem tbl steps).2 = steps + rem.length := by
  intro rem; induction rem with
  | nil => exact fun _ _ ↦ ⟨fun _ _ h ↦ h, fun _ h ↦ by simp at h, by simp [algDomGrowCombineRow]⟩
  | cons v rem ih =>
    intro tbl steps; dsimp only [algDomGrowCombineRow]
    let col := algDomGrowCombinedEdge Dk baseCol k earCol u v
    let tbl' := fun a b ↦ if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then col else tbl a b
    have hih := ih tbl' (steps + 1)
    have hsym_col : col = algDomGrowCombinedEdge Dk baseCol k earCol v u := by
      simp only [col, algDomGrowCombinedEdge, and_comm (a := u ∈ Dk), sym_min_ite baseCol u v,
        hsym u v]
    refine ⟨fun a b hab ↦ hih.1 a b ?_, fun w hw ↦ ?_, by rw [hih.2.2, List.length_cons]; omega⟩
    · dsimp only [tbl']; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, hsym_col]
      · exact hab
    · rcases List.mem_cons.mp hw with rfl | hrem
      · exact hih.1 u w (by simp [tbl', col])
      · exact hih.2.1 w hrem

private lemma algDomGrowCombineLoop_spec {n c₀ : ℕ} (A : AdjListGraph n) (Dk : Finset (Fin n))
    (baseCol : Fin n → Fin n → Option (Fin c₀)) (k : ℕ)
    (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (hsym : ∀ a b, earCol a b = earCol b a) :
    ∀ (vs : List (Fin n)) (tbl : Fin n → Fin n → Fin (c₀ + (2 * k + 1))) (steps : ℕ),
      (∀ a b, tbl a b = algDomGrowCombinedEdge Dk baseCol k earCol a b →
        (algDomGrowCombineLoop A Dk baseCol k earCol vs tbl steps).1 a b =
          algDomGrowCombinedEdge Dk baseCol k earCol a b) ∧
      (∀ u ∈ vs, ∀ v ∈ A.adj u,
        (algDomGrowCombineLoop A Dk baseCol k earCol vs tbl steps).1 u v =
          algDomGrowCombinedEdge Dk baseCol k earCol u v) ∧
      (algDomGrowCombineLoop A Dk baseCol k earCol vs tbl steps).2 =
        steps + (vs.map fun u ↦ (A.adj u).length).sum := by
  intro vs; induction vs with
  | nil => exact fun _ _ ↦ ⟨fun _ _ h ↦ h, fun _ h ↦ by simp at h, by simp [algDomGrowCombineLoop]⟩
  | cons u rest ih =>
    intro tbl steps; dsimp only [algDomGrowCombineLoop]
    have hrow := algDomGrowCombineRow_preserve Dk baseCol k earCol hsym u (A.adj u) tbl steps
    let res := algDomGrowCombineRow Dk baseCol k earCol u (A.adj u) tbl steps
    have hih := ih res.1 res.2
    refine ⟨fun a b hab ↦ hih.1 a b (hrow.1 a b hab), fun x hx v hv ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hrest
      · exact hih.1 x v (hrow.2.1 v hv)
      · exact hih.2.1 x hrest v hv
    · rw [hih.2.2, hrow.2.2, List.map_cons, List.sum_cons]; omega

/-- Correctness and linear $O(m)$ step count of `algDomGrowCombineTable`. -/
theorem algDomGrow_combineTable_spec {n c₀ : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) (baseCol : Fin n → Fin n → Option (Fin c₀))
    (k : ℕ) (earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ))
    (hsym : ∀ a b, earCol a b = earCol b a) :
    let res := algDomGrowCombineTable A Dk baseCol k earCol
    (∀ u v, G.Adj u v → res.1 u v = algDomGrowCombinedEdge Dk baseCol k earCol u v) ∧
      res.2 = ∑ u : Fin n, (A.adj u).length := by
  have hspec := algDomGrowCombineLoop_spec A Dk baseCol k earCol hsym (List.finRange n)
    (fun _ _ ↦ Fin.natAdd c₀ ⟨0, Nat.succ_pos (2 * k)⟩) 0
  refine ⟨fun u v huv ↦ hspec.2.1 u (List.mem_finRange u) v ((hA.mem_adj_iff u v).mpr huv), ?_⟩
  rw [algDomGrowCombineTable_def, hspec.2.2, zero_add]
  simpa using (Fin.sum_univ_def fun u : Fin n ↦ (A.adj u).length).symm

end CombinedColoring

/-! ### 2. Ear-Coloring and Tree-Prefix Invariant along `AlgDomGrowTrace` -/

section EarColorInvariant

private def poolCol (isA : Bool) (j : ℕ) : ℕ ⊕ ℕ := if isA then Sum.inl j else Sum.inr j

@[simp] private lemma poolCol_true (j : ℕ) : poolCol true j = Sum.inl j := rfl
@[simp] private lemma poolCol_false (j : ℕ) : poolCol false j = Sum.inr j := rfl

private lemma earTargetCol_eq_poolCol_left {du p : ℕ} (hdu : du ≤ p / 2)
    (fwd : Bool) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ du) :
    earTargetCol p fwd (d - 1) = poolCol fwd (d - 1) := by
  cases fwd <;> simp only [earTargetCol_def, poolCol, Bool.false_eq_true, ↓reduceIte]
  · rw [evenEarColor_ge (by omega)]; congr 1; omega
  · exact evenEarColor_lt (by omega)

private lemma earTargetCol_eq_poolCol_right {du dv p : ℕ} (hp : p = du + 1 + dv)
    (hdv : dv ≤ p / 2) (fwd : Bool) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ dv) :
    earTargetCol p fwd (p - d) = poolCol (!fwd) (d - 1) := by
  cases fwd <;> simp only [earTargetCol_def, poolCol, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  · rw [show p - 1 - (p - d) = d - 1 by omega, evenEarColor_lt (by omega)]; rfl
  · rw [evenEarColor_ge (by omega)]; congr 1; omega

private structure ColorAncSpec {n : ℕ} {G : SimpleGraph (Fin n)} {x₀ x : Fin n}
    (parent : Fin n → Option (Fin n)) (foot : Fin n → Option (Fin n × Fin n))
    (inDk : Fin n → Bool) (depth : Fin n → ℕ) (isA : Bool) (w : G.Walk x₀ x)
    (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
    (dNext : Finset (Fin n))
    (r : (Fin n → Option (ℕ ⊕ ℕ)) × (Fin n → Fin n → Option (ℕ ⊕ ℕ)) × Finset (Fin n) × ℕ) :
    Prop where
  pec_pres : ∀ z, (pec z).isSome → r.1 z = pec z
  pec_diff : ∀ z, r.1 z ≠ pec z → ∃ i < w.length, z = w.getVert (i + 1) ∧ (r.1 z).isSome
  pec_not_dk : ∀ z, (r.1 z).isSome → inDk z = false ∧ (foot z).isSome
  pec_anc : ∀ z pz, parent z = some pz → (r.1 z).isSome → inDk pz = false → (r.1 pz).isSome
  pec_dNext : ∀ z, (r.1 z).isSome → z ∈ r.2.2.1
  ec_symm : ∀ a b, r.2.1 a b = r.2.1 b a
  ec_pres : ∀ a b col, ec a b = some col → r.2.1 a b = some col
  ec_diff : ∀ a b, r.2.1 a b ≠ ec a b →
    ∃ i < w.length, ((a = w.getVert i ∧ b = w.getVert (i + 1)) ∨
      (a = w.getVert (i + 1) ∧ b = w.getVert i)) ∧ (r.1 (w.getVert (i + 1))).isSome
  ec_adj : ∀ a b col, r.2.1 a b = some col → G.Adj a b ∧ a ∈ r.2.2.1 ∧ b ∈ r.2.2.1
  dNext_sub : dNext ⊆ r.2.2.1
  walk_sub : ∀ z ∈ w.support, z ∈ r.2.2.1
  dNext_mem : ∀ z ∈ r.2.2.1, z ∈ dNext ∨ z ∈ w.support
  walk_col : ∀ i < w.length, r.1 (w.getVert (i + 1)) = some (poolCol isA i) ∧
    r.2.1 (w.getVert i) (w.getVert (i + 1)) = some (poolCol isA i)

private lemma colorAncestors_spec {n : ℕ} {G : SimpleGraph (Fin n)} (inDk : Fin n → Bool)
    (parent : Fin n → Option (Fin n)) (foot : Fin n → Option (Fin n × Fin n))
    (depth : Fin n → ℕ)
    (hdk : ∀ w, inDk w = true → foot w = none ∧ parent w = none ∧ depth w = 0)
    (hfoot_par : ∀ w, (foot w).isSome ↔ (parent w).isSome)
    (hpar : ∀ w pw, parent w = some pw → G.Adj pw w ∧ (inDk pw = true ∨ (foot pw).isSome) ∧
      depth w = depth pw + 1 ∧
      foot w = match foot pw with | none => some (w, pw) | some f => some f)
    (targetCol : ℕ → ℕ ⊕ ℕ) (isLeft : Bool) (pLen : ℕ) (isA : Bool) :
    ∀ (fuel : ℕ) (x x₀ x₁ : Fin n) (w : G.Walk x₀ x),
      depth x = fuel → w.length = fuel → inDk x₀ = true →
      (1 ≤ fuel → foot x = some (x₁, x₀) ∧ w.getVert 1 = x₁) →
      (∀ i < w.length, parent (w.getVert (i + 1)) = some (w.getVert i) ∧
        depth (w.getVert (i + 1)) = i + 1 ∧ inDk (w.getVert (i + 1)) = false ∧
        foot (w.getVert (i + 1)) = some (x₁, x₀)) →
      (∀ d, 1 ≤ d → d ≤ fuel →
        targetCol (if isLeft then d - 1 else pLen - d) = poolCol isA (d - 1)) →
      ∀ (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
        (dNext : Finset (Fin n)) (steps : ℕ),
      x₀ ∈ dNext → (∀ z, (pec z).isSome → inDk z = false ∧ (foot z).isSome) →
      (∀ z pz, parent z = some pz → (pec z).isSome → inDk pz = false → (pec pz).isSome ∨ pz = x) →
      (∀ z, (pec z).isSome → z ∈ dNext) →
      (∀ i < w.length, pec (w.getVert (i + 1)) = none →
        ec (w.getVert i) (w.getVert (i + 1)) = none) →
      (∀ i < w.length, (pec (w.getVert (i + 1))).isSome →
        pec (w.getVert (i + 1)) = some (poolCol isA i) ∧
        ec (w.getVert i) (w.getVert (i + 1)) = some (poolCol isA i)) →
      (∀ a b, ec a b = ec b a) →
      (∀ a b col, ec a b = some col → G.Adj a b ∧ a ∈ dNext ∧ b ∈ dNext) →
      ColorAncSpec parent foot inDk depth isA w pec ec dNext
        (colorAncestors targetCol parent depth isLeft pLen fuel x pec ec dNext steps) := by
  intro fuel; induction fuel with
  | zero =>
    intro x x₀ x₁ w hdx hwl _ _ _ _ pec ec dNext steps hx0_d hnot hanc_or hpd _ _ hsym hadj
    rw [colorAncestors_zero]
    have hpar_none : parent x = none := by
      cases h : parent x with | none => rfl | some px => have := (hpar x px h).2.2.1; omega
    have hanc : ∀ z pz, parent z = some pz → (pec z).isSome → inDk pz = false →
        (pec pz).isSome := fun z pz hpz hz hpz_dk ↦
      (hanc_or z pz hpz hz hpz_dk).elim id fun heq ↦ by
        subst heq
        have hfs := (hfoot_par pz).mp ((hpar z pz hpz).2.1.resolve_left (by simp [hpz_dk]))
        rw [hpar_none] at hfs; simp at hfs
    refine ⟨fun _ _ ↦ rfl, fun _ h ↦ absurd rfl h, hnot, hanc, hpd, hsym, fun _ _ _ h ↦ h,
      fun _ _ h ↦ absurd rfl h, hadj, le_rfl, fun z hz ↦ ?_, fun _ h ↦ .inl h, fun _ hi ↦ by omega⟩
    obtain ⟨j, hj_eq, hj_le⟩ := w.mem_support_iff_exists_getVert.mp hz
    obtain rfl : j = 0 := by omega
    rw [Walk.getVert_zero] at hj_eq; exact hj_eq ▸ hx0_d
  | succ fuel ih =>
    intro x x₀ x₁ w hdx hwl hx0 hx1_h hw_step htarg pec ec dNext steps hx0_d hnot hanc_or hpd hpe
      hpw hsym hadj
    rw [colorAncestors_succ]
    have hstep_last := hw_step fuel (by omega)
    have hlast_eq : w.getVert (fuel + 1) = x := by rw [← hwl, Walk.getVert_length]
    rw [hlast_eq] at hstep_last
    set px := w.getVert fuel
    have hpx_eq : parent x = some px := hstep_last.1
    rw [hpx_eq]
    have hanc_some : (pec x).isSome → ∀ z pz, parent z = some pz → (pec z).isSome →
        inDk pz = false → (pec pz).isSome := fun hx_s z pz hpz hz hpz_dk ↦
      (hanc_or z pz hpz hz hpz_dk).elim id (fun heq ↦ heq ▸ hx_s)
    have hwalk_some : (pec x).isSome → ∀ i < w.length, (pec (w.getVert (i + 1))).isSome := by
      intro hx_s i hi
      have hind : ∀ k ≤ fuel - i, (pec (w.getVert (fuel + 1 - k))).isSome := by
        intro k; induction k with
        | zero => intro _; rw [Nat.sub_zero, hlast_eq]; exact hx_s
        | succ k ihk =>
          intro hk; have hmid := hw_step (fuel - k - 1) (by omega)
          rw [show fuel - k - 1 + 1 = fuel - k by omega] at hmid
          have hpk : parent (w.getVert (fuel + 1 - k)) = some (w.getVert (fuel - k)) := by
            rw [show fuel + 1 - k = fuel - k + 1 by omega]; exact (hw_step (fuel - k) (by omega)).1
          have hs := hanc_some hx_s _ _ hpk (ihk (by omega)) hmid.2.2.1
          rwa [show fuel + 1 - (k + 1) = fuel - k by omega]
      have h := hind (fuel - i) le_rfl; rwa [show fuel + 1 - (fuel - i) = i + 1 by omega] at h
    cases hpec_x : pec x with
    | some _ =>
      have hx_s : (pec x).isSome := by simp [hpec_x]
      refine ⟨fun _ _ ↦ rfl, fun _ h ↦ absurd rfl h, hnot, hanc_some hx_s, hpd, hsym,
        fun _ _ _ h ↦ h, fun _ _ h ↦ absurd rfl h, hadj, le_rfl, fun z hz ↦ ?_,
        fun _ h ↦ .inl h, fun i hi ↦ hpw i hi (hwalk_some hx_s i hi)⟩
      obtain ⟨j, hj_eq, hj_le⟩ := w.mem_support_iff_exists_getVert.mp hz
      rcases j with _ | j'
      · rw [Walk.getVert_zero] at hj_eq; exact hj_eq ▸ hx0_d
      · exact hj_eq ▸ hpd _ (hwalk_some hx_s j' (by omega))
    | none =>
      dsimp only
      rw [show targetCol (if isLeft then depth x - 1 else pLen - depth x) = poolCol isA fuel by
        rw [hdx, Nat.add_sub_cancel]; exact htarg (fuel + 1) (by omega) (by omega)]
      let col := poolCol isA fuel; let pec' := Function.update pec x (some col)
      let ec' := setEdgeCol ec px x col; let dNext' := insert x (insert px dNext)
      let w' : G.Walk x₀ px := w.take fuel
      have hw'_len : w'.length = fuel := by rw [Walk.take_length]; omega
      have hw'_gv : ∀ j ≤ fuel, w'.getVert j = w.getVert j := fun j hj ↦ by
        rw [Walk.take_getVert, min_eq_right hj]
      have hdx_px : depth px = fuel := by
        rcases fuel with _ | f'
        · have h0 : px = x₀ := Walk.getVert_zero w; rw [h0]; exact (hdk x₀ hx0).2.2
        · exact (hw_step f' (by omega)).2.1
      have hx_not_le : ∀ j ≤ fuel, w.getVert j ≠ x := fun j hj heq ↦ by
        rcases j with _ | j'
        · rw [Walk.getVert_zero] at heq; have := (hdk x₀ hx0).2.2; rw [heq, hdx] at this; omega
        · have := (hw_step j' (by omega)).2.1; rw [heq, hdx] at this; omega
      have hec_px_x : ec px x = none := by
        simpa [px, hlast_eq] using hpe fuel (by omega) (by simpa [hlast_eq] using hpec_x)
      have hnot' : ∀ z, (pec' z).isSome → inDk z = false ∧ (foot z).isSome := fun z hz ↦ by
        by_cases hzx : z = x
        · subst z; exact ⟨hstep_last.2.2.1, by simp [hstep_last.2.2.2]⟩
        · simp only [pec', Function.update_of_ne hzx] at hz; exact hnot z hz
      have hanc' : ∀ z pz, parent z = some pz → (pec' z).isSome → inDk pz = false →
          (pec' pz).isSome ∨ pz = px := fun z pz hpz hz hpz_dk ↦ by
        by_cases hzx : z = x
        · subst z; rw [hpx_eq, Option.some.injEq] at hpz; exact .inr hpz.symm
        · simp only [pec', Function.update_of_ne hzx] at hz
          rcases hanc_or z pz hpz hz hpz_dk with h | rfl
          · by_cases hpzx : pz = x <;> simp [pec', hpzx, h]
          · exact .inl (by simp [pec'])
      have hpd' : ∀ z, (pec' z).isSome → z ∈ dNext' := fun z hz ↦ by
        by_cases hzx : z = x
        · subst z; simp [dNext']
        · simp only [pec', Function.update_of_ne hzx] at hz
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpd z hz))
      have hpe' : ∀ i < w'.length, pec' (w'.getVert (i + 1)) = none →
          ec' (w'.getVert i) (w'.getVert (i + 1)) = none := fun i hi hn ↦ by
        have h1 := hx_not_le (i + 1) (by omega); have h0 := hx_not_le i (by omega)
        rw [hw'_gv (i + 1) (by omega)] at hn; rw [hw'_gv i (by omega), hw'_gv (i + 1) (by omega)]
        simp only [pec', Function.update_of_ne h1] at hn
        simp only [ec', setEdgeCol_apply, h1, h0, and_false]; exact hpe i (by omega) hn
      have hpw' : ∀ i < w'.length, (pec' (w'.getVert (i + 1))).isSome →
          pec' (w'.getVert (i + 1)) = some (poolCol isA i) ∧
          ec' (w'.getVert i) (w'.getVert (i + 1)) = some (poolCol isA i) := fun i hi hs ↦ by
        have h1 := hx_not_le (i + 1) (by omega); have h0 := hx_not_le i (by omega)
        rw [hw'_gv (i + 1) (by omega)] at hs; rw [hw'_gv i (by omega), hw'_gv (i + 1) (by omega)]
        simp only [pec', Function.update_of_ne h1] at hs ⊢
        simp only [ec', setEdgeCol_apply, h1, h0, and_false]; exact hpw i (by omega) hs
      have hsym' : ∀ a b, ec' a b = ec' b a := fun a b ↦ by
        simp only [ec', setEdgeCol_apply, hsym a b]; congr 1; exact propext (by tauto)
      have hadj' : ∀ a b c, ec' a b = some c → G.Adj a b ∧ a ∈ dNext' ∧ b ∈ dNext' :=
        fun a b c h ↦ by
          simp only [ec', setEdgeCol_apply] at h; split_ifs at h with heq
          · rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [ha, hb]; exact ⟨(hpar x px hpx_eq).1, by simp [dNext'], by simp [dNext']⟩
            · rw [ha, hb]; exact ⟨(hpar x px hpx_eq).1.symm, by simp [dNext'], by simp [dNext']⟩
          · obtain ⟨h1, h2, h3⟩ := hadj a b c h
            exact ⟨h1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3)⟩
      have hx1_h' : 1 ≤ fuel → foot px = some (x₁, x₀) ∧ w'.getVert 1 = x₁ := fun hf1 ↦ by
        have hfp := (hw_step (fuel - 1) (by omega)).2.2.2
        rw [show fuel - 1 + 1 = fuel by omega] at hfp
        exact ⟨hfp, (hw'_gv 1 hf1).trans (hx1_h (by omega)).2⟩
      have hw'_step : ∀ i < w'.length, parent (w'.getVert (i + 1)) = some (w'.getVert i) ∧
          depth (w'.getVert (i + 1)) = i + 1 ∧ inDk (w'.getVert (i + 1)) = false ∧
          foot (w'.getVert (i + 1)) = some (x₁, x₀) := fun i hi ↦ by
        rw [hw'_gv i (by omega), hw'_gv (i + 1) (by omega)]; exact hw_step i (by omega)
      have hih := ih px x₀ x₁ w' hdx_px hw'_len hx0 hx1_h' hw'_step
        (fun d hd1 hd2 ↦ htarg d hd1 (by omega)) pec' ec' dNext' (steps + 1)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx0_d))
        hnot' hanc' hpd' hpe' hpw' hsym' hadj'
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, hih.pec_not_dk, hih.pec_anc, hih.pec_dNext, hih.ec_symm,
        fun a b c hc ↦ ?_, fun a b hab ↦ ?_, hih.ec_adj,
        fun z hz ↦ hih.dNext_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)),
        fun z hz ↦ ?_, fun z hz ↦ ?_, fun i hi ↦ ?_⟩
      · have hne : z ≠ x := fun h ↦ by rw [h, hpec_x] at hz; simp at hz
        rw [hih.pec_pres z (by simp [pec', hne, hz])]; simp [pec', hne]
      · by_cases hzx : z = x
        · subst z; refine ⟨fuel, by omega, hlast_eq.symm, ?_⟩
          rw [hih.pec_pres x (by simp [pec'])]; simp [pec']
        · obtain ⟨i, hi, hzgv, hs⟩ := hih.pec_diff z (by simpa [pec', hzx] using hz)
          refine ⟨i, by omega, ?_, hs⟩; rwa [hw'_gv (i + 1) (by omega)] at hzgv
      · have hne_pair : ¬ ((a = px ∧ b = x) ∨ (a = x ∧ b = px)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rw [hec_px_x] at hc; simp at hc
          · rw [hsym, hec_px_x] at hc; simp at hc
        exact hih.ec_pres a b c (by simpa [ec', setEdgeCol_apply, hne_pair] using hc)
      · by_cases h_ab : (a = px ∧ b = x) ∨ (a = x ∧ b = px)
        · refine ⟨fuel, by omega, ?_, ?_⟩
          · rcases h_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inl ⟨rfl, hlast_eq.symm⟩
            · exact .inr ⟨hlast_eq.symm, rfl⟩
          · rw [hlast_eq, hih.pec_pres x (by simp [pec'])]; simp [pec']
        · obtain ⟨i, hi, hv, hs⟩ :=
            hih.ec_diff a b (by simpa [ec', setEdgeCol_apply, h_ab] using hab)
          refine ⟨i, by omega, ?_, ?_⟩
          · rwa [hw'_gv i (by omega), hw'_gv (i + 1) (by omega)] at hv
          · rwa [hw'_gv (i + 1) (by omega)] at hs
      · by_cases hzx : z = x
        · subst z; exact hih.dNext_sub (by simp [dNext'])
        · obtain ⟨j, hj_eq, _⟩ := w.mem_support_iff_exists_getVert.mp hz
          have hj_le' : j ≤ fuel := by
            rcases Nat.lt_or_eq_of_le (by omega : j ≤ fuel + 1) with h | h
            · omega
            · exfalso; apply hzx; rw [← hj_eq, h, hlast_eq]
          exact hih.walk_sub z (by rw [← hj_eq, ← hw'_gv j hj_le']; exact w'.getVert_mem_support j)
      · rcases hih.dNext_mem z hz with hzd | hzw
        · simp only [dNext', Finset.mem_insert] at hzd
          rcases hzd with rfl | rfl | hz0
          · have hm := w.getVert_mem_support (fuel + 1); rw [hlast_eq] at hm; exact .inr hm
          · exact .inr (w.getVert_mem_support fuel)
          · exact .inl hz0
        · exact .inr ((w.isSubwalk_take fuel).support_subset hzw)
      · rw [hwl] at hi; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq_i
        · have hs := hih.walk_col i (by omega)
          rwa [hw'_gv i (by omega), hw'_gv (i + 1) (by omega)] at hs
        · rw [heq_i, hlast_eq]
          refine ⟨?_, hih.ec_pres px x (poolCol isA fuel) (by simp [ec', col])⟩
          rw [hih.pec_pres x (by simp [pec'])]; simp [pec', col]

private lemma colorAncestors_tree_color_of_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {parent : Fin n → Option (Fin n)} {foot : Fin n → Option (Fin n × Fin n)}
    {inDk : Fin n → Bool} {depth : Fin n → ℕ} (isA : Bool) {fuel : ℕ} {x x₀ x₁ : Fin n}
    {w : G.Walk x₀ x} (hwl : w.length = fuel)
    (hx1_h : 1 ≤ fuel → foot x = some (x₁, x₀) ∧ w.getVert 1 = x₁)
    (hw_step : ∀ i < w.length, parent (w.getVert (i + 1)) = some (w.getVert i) ∧
      depth (w.getVert (i + 1)) = i + 1 ∧ foot (w.getVert (i + 1)) = some (x₁, x₀))
    {pec : Fin n → Option (ℕ ⊕ ℕ)} {ec : Fin n → Fin n → Option (ℕ ⊕ ℕ)}
    {dNext : Finset (Fin n)}
    {r : (Fin n → Option (ℕ ⊕ ℕ)) × (Fin n → Fin n → Option (ℕ ⊕ ℕ)) × Finset (Fin n) × ℕ}
    (hr : ColorAncSpec parent foot inDk depth isA w pec ec dNext r)
    (htree : ∀ z z₁ z₀, foot z = some (z₁, z₀) → (pec z).isSome →
      ∃ isB : Bool, pec z₁ = some (poolCol isB 0) ∧ pec z = some (poolCol isB (depth z - 1)) ∧
        ∀ pz, parent z = some pz → ec pz z = some (poolCol isB (depth z - 1))) :
    ∀ z z₁ z₀, foot z = some (z₁, z₀) → (r.1 z).isSome →
      ∃ isB : Bool, r.1 z₁ = some (poolCol isB 0) ∧ r.1 z = some (poolCol isB (depth z - 1)) ∧
        ∀ pz, parent z = some pz → r.2.1 pz z = some (poolCol isB (depth z - 1)) := by
  intro z z₁ z₀ hfz hrz
  cases hpec_z : pec z with
  | some _ =>
    obtain ⟨isB, ha, hb, hc⟩ := htree z z₁ z₀ hfz (by simp [hpec_z])
    exact ⟨isB, (hr.pec_pres z₁ (by simp [ha])).trans ha,
      (hr.pec_pres z (by simp [hb])).trans hb, fun pz hpz ↦ hr.ec_pres pz z _ (hc pz hpz)⟩
  | none =>
    obtain ⟨i, hi, rfl, _⟩ := hr.pec_diff z (fun heq ↦ by rw [heq, hpec_z] at hrz; simp at hrz)
    have hs := hw_step i hi; rw [hfz, Option.some.injEq] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs.2.2.symm
    have h0 := (hr.walk_col 0 (by omega)).1; rw [(hx1_h (by omega)).2] at h0
    refine ⟨isA, h0, ?_, fun pz hpz ↦ ?_⟩
    · rw [hs.2.1, Nat.add_sub_cancel]; exact (hr.walk_col i hi).1
    · rw [hs.1, Option.some.injEq] at hpz; subst pz
      rw [hs.2.1, Nat.add_sub_cancel]; exact (hr.walk_col i hi).2

private lemma isDEar_join_treePaths {n : ℕ} {G : SimpleGraph (Fin n)} (inDk : Fin n → Bool)
    (foot : Fin n → Option (Fin n × Fin n))
    {u₀ v₀ u v : Fin n} (wU : G.Walk u₀ u) (huv : G.Adj u v) (wV : G.Walk v₀ v)
    (hu0 : inDk u₀ = true) (hv0 : inDk v₀ = true)
    (hwU_path : wU.IsPath) (hwV_path : wV.IsPath) (hwV_len : 1 ≤ wV.length)
    (hu_vis : ∀ z ∈ wU.support, inDk z = true ∨ foot z = foot u)
    (hwU_step : ∀ i < wU.length, inDk (wU.getVert (i + 1)) = false ∧
      foot (wU.getVert (i + 1)) = foot u)
    (hwV_step : ∀ i < wV.length, inDk (wV.getVert (i + 1)) = false ∧
      foot (wV.getVert (i + 1)) = foot v)
    (hne_foot : foot v ≠ foot u)
    (hpar_ne : ∀ j < wV.length, wV.getVert (j + 1) = v → wV.getVert j ≠ u) :
    IsDEar G {w | inDk w = true} ((wU.concat huv).append wV.reverse) := by
  rw [Walk.concat_eq_append, ← Walk.append_assoc]
  set r : G.Walk u v₀ := Walk.cons huv wV.reverse
  have hv_mem := hwV_step (wV.length - 1) (by omega)
  rw [show wV.length - 1 + 1 = wV.length by omega, Walk.getVert_length] at hv_mem
  have hwV_rev_supp : ∀ z ∈ wV.reverse.support, z = v₀ ∨ (inDk z = false ∧ foot z = foot v) := by
    intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨j, hj_eq, _⟩ := wV.mem_support_iff_exists_getVert.mp hz
    rcases j with _ | j'
    · rw [Walk.getVert_zero] at hj_eq; exact .inl hj_eq.symm
    · exact .inr (hj_eq ▸ hwV_step j' (by omega))
  have hwV_rev_dl : ∀ z ∈ wV.reverse.support.dropLast, inDk z = false ∧ foot z = foot v :=
    fun z hz ↦ (hwV_rev_supp z (List.mem_of_mem_dropLast hz)).resolve_left fun h ↦ by
      rw [h] at hz; have hnd := hwV_path.reverse.support_nodup
      have hcat : wV.reverse.support.dropLast ++ [v₀] = wV.reverse.support := by
        simpa using List.dropLast_concat_getLast (Walk.support_ne_nil wV.reverse)
      rw [← hcat, List.nodup_append] at hnd; exact hnd.2.2 v₀ hz v₀ (by simp) rfl
  have hsuv_not : s(u, v) ∉ wV.reverse.edges := fun hmem ↦ by
    rw [Walk.edges_reverse, List.mem_reverse] at hmem
    obtain ⟨j, hj, hej⟩ := wV.mk_mem_edges_iff_exists.mp hmem; rw [Sym2.eq_iff] at hej
    rcases hej with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact hpar_ne j hj h2 h1
    · rcases hu_vis u wU.end_mem_support with hu_t | hu_f
      · have := (hwV_step j hj).1; rw [h2, hu_t] at this; simp at this
      · exact hne_foot ((hwV_step j hj).2.symm.trans (h2 ▸ hu_f))
  have hr_trail : r.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
    exact ⟨hsuv_not, hwV_path.reverse.isTrail.edges_nodup⟩
  have hwV_dl_ne : ∀ z ∈ wV.reverse.support.dropLast, z ∉ wU.support := fun z hzr hzu ↦ by
    obtain ⟨hz_dk, hz_fv⟩ := hwV_rev_dl z hzr
    rcases hu_vis z hzu with hz_t | hz_fu
    · rw [hz_t] at hz_dk; simp at hz_dk
    · exact hne_foot (hz_fv.symm.trans hz_fu)
  by_cases hu_len : wU.length = 0
  · obtain rfl : u₀ = u := wU.eq_of_length_eq_zero hu_len
    have hwU_nil : wU = Walk.nil := by cases wU with | nil => rfl | cons _ _ => simp at hu_len
    subst hwU_nil; rw [Walk.nil_append]
    have hdl : r.support.dropLast = u₀ :: wV.reverse.support.dropLast := by
      change (Walk.cons huv wV.reverse).support.dropLast = _
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
    refine ⟨hu0, hv0, by simp, hr_trail, hwV_path.reverse.support_nodup, ?_, fun z hz hzD ↦ ?_⟩
    · change r.support.dropLast.Nodup; rw [hdl, List.nodup_cons]
      exact ⟨fun h ↦ hwV_dl_ne u₀ h (Walk.start_mem_support _),
        hwV_path.reverse.support_nodup.sublist (List.dropLast_sublist _)⟩
    · rcases List.mem_cons.mp (Walk.support_cons huv wV.reverse ▸ hz) with rfl | hzr
      · exact .inl rfl
      · exact .inr ((hwV_rev_supp z hzr).resolve_right fun h ↦ by simp [h.1] at hzD)
  · have hwU_tail : ∀ z ∈ wU.support.tail, inDk z = false ∧ foot z = foot u := fun z hz ↦ by
      have hne_u0 : z ≠ u₀ := fun h ↦ by
        have hnd := hwU_path.support_nodup
        rw [← Walk.cons_tail_support wU, List.nodup_cons] at hnd; exact hnd.1 (h ▸ hz)
      obtain ⟨j, hj_eq, _⟩ := wU.mem_support_iff_exists_getVert.mp (List.mem_of_mem_tail hz)
      rcases j with _ | j'
      · rw [Walk.getVert_zero] at hj_eq; exact absurd hj_eq.symm hne_u0
      · exact hj_eq ▸ hwU_step j' (by omega)
    have htail_disj : wU.support.tail.Disjoint r.support.tail :=
      List.disjoint_left.mpr fun z hl hr ↦ by
        obtain ⟨hz_dk, hz_fu⟩ := hwU_tail z hl
        rcases hwV_rev_supp z hr with rfl | ⟨_, hz_fv⟩
        · rw [hv0] at hz_dk; simp at hz_dk
        · exact hne_foot (hz_fv.symm.trans hz_fu)
    have hedges_disj : wU.edges.Disjoint r.edges := List.disjoint_left.mpr fun e hel her ↦ by
      induction e using Sym2.ind with | _ a b =>
        have hab_U : a ∈ wU.support ∧ b ∈ wU.support := by
          obtain ⟨j, _, hej⟩ := wU.mk_mem_edges_iff_exists.mp hel
          have hm : ∀ x, x ∈ s(wU.getVert j, wU.getVert (j + 1)) → x ∈ wU.support := fun x hx ↦ by
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact wU.getVert_mem_support _
          exact ⟨hm a (hej ▸ by simp), hm b (hej ▸ by simp)⟩
        have hdisj : ∀ x ∈ wU.support, inDk x = false → foot x ≠ foot v :=
          fun x hx hxd heq ↦ (hu_vis x hx).elim
            (fun ht ↦ by simp [ht] at hxd) (fun hfu ↦ hne_foot (heq.symm.trans hfu))
        rw [show r.edges = s(u, v) :: wV.reverse.edges from Walk.edges_cons huv wV.reverse] at her
        rcases List.mem_cons.mp her with heq | her'
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hdisj _ hab_U.2 hv_mem.1 hv_mem.2
          · exact hdisj _ hab_U.1 hv_mem.1 hv_mem.2
        · rw [Walk.edges_reverse, List.mem_reverse] at her'
          obtain ⟨j, hj, hej⟩ := wV.mk_mem_edges_iff_exists.mp her'
          have hv1 := hwV_step j hj; have hm : wV.getVert (j + 1) ∈ s(a, b) := by rw [← hej]; simp
          rcases Sym2.mem_iff.mp hm with h | h
          · exact hdisj _ hab_U.1 (h ▸ hv1.1) (h ▸ hv1.2)
          · exact hdisj _ hab_U.2 (h ▸ hv1.1) (h ▸ hv1.2)
    refine ⟨hu0, hv0, Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_append]; omega),
      (Walk.isTrail_append _ _).mpr ⟨hwU_path.isTrail, hr_trail, hedges_disj⟩, ?_, ?_,
      fun z hz hzD ↦ ?_⟩
    · rw [Walk.tail_support_append, List.nodup_append']
      exact ⟨hwU_path.support_nodup.tail, hwV_path.reverse.support_nodup, htail_disj⟩
    · have hdl : (wU.append ((Walk.cons huv Walk.nil).append wV.reverse)).support.dropLast =
          wU.support ++ wV.reverse.support.dropLast := by
        rw [Walk.support_append, show ((Walk.cons huv Walk.nil).append wV.reverse).support.tail =
          wV.reverse.support by simp, List.dropLast_append_of_ne_nil (Walk.support_ne_nil _)]
      rw [hdl, List.nodup_append']
      exact ⟨hwU_path.support_nodup,
        hwV_path.reverse.support_nodup.sublist (List.dropLast_sublist _),
        fun z hzu hzr ↦ hwV_dl_ne z hzr hzu⟩
    · rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hzu | hzr
      · rcases wU.mem_support_iff.mp hzu with rfl | hzt
        · exact .inl rfl
        · exact absurd hzD (by simp [(hwU_tail z hzt).1])
      · exact .inr ((hwV_rev_supp z hzr).resolve_right fun h ↦ by simp [h.1] at hzD)

private structure EarColorInv {n : ℕ} (G : SimpleGraph (Fin n)) (inDk : Fin n → Bool)
    (q : List (Fin n)) (active : Option (Fin n × List (Fin n))) (st : DomGrowResult n) : Prop where
  dNext_dk : ∀ z, inDk z = true → z ∈ st.dNext
  dNext_visited : ∀ z ∈ st.dNext, inDk z = true ∨ (st.foot z).isSome
  dNext_conn : (G.induce (st.dNext : Set (Fin n))).Connected
  earCol_symm : ∀ a b, st.earCol a b = st.earCol b a
  earCol_adj_dNext : ∀ a b col, st.earCol a b = some col → G.Adj a b ∧ a ∈ st.dNext ∧ b ∈ st.dNext
  earCol_some_imp : ∀ a b col, st.earCol a b = some col →
    (st.parent b = some a ∧ (st.parentEdgeColour b).isSome) ∨
    (st.parent a = some b ∧ (st.parentEdgeColour a).isSome) ∨
    (st.foot a ≠ st.foot b ∧ st.parent a ≠ some b ∧ st.parent b ≠ some a ∧
      (inDk a = false → ∀ a₁ a₀, st.foot a = some (a₁, a₀) → (st.parentEdgeColour a₁).isSome) ∧
      (inDk b = false → ∀ b₁ b₀, st.foot b = some (b₁, b₀) → (st.parentEdgeColour b₁).isSome) ∧
      ((inDk a = true ∧ inDk b = false ∧ a ∉ q ∧
        ∀ w rem, active = some (w, rem) → w = a → b ∉ rem) ∨
       (inDk b = true ∧ inDk a = false ∧ b ∉ q ∧
        ∀ w rem, active = some (w, rem) → w = b → a ∉ rem) ∨
       (inDk a = false ∧ inDk b = false)))
  pec_dNext : ∀ z, (st.parentEdgeColour z).isSome → z ∈ st.dNext
  pec_tree_color : ∀ z z₁ z₀, st.foot z = some (z₁, z₀) → (st.parentEdgeColour z).isSome →
    ∃ isA : Bool, st.parentEdgeColour z₁ = some (poolCol isA 0) ∧
      st.parentEdgeColour z = some (poolCol isA (st.depth z - 1)) ∧
      ∀ pz, st.parent z = some pz → st.earCol pz z = some (poolCol isA (st.depth z - 1))
  ear_cover : ∀ z ∈ st.dNext, inDk z = false →
    ∃ (u v : Fin n) (P : G.Walk u v), IsDEar G {w | inDk w = true} P ∧ 2 ≤ P.length ∧
      (∀ x ∈ P.support, x ∈ st.dNext) ∧
      (∀ j < P.length, st.earCol (P.getVert j) (P.getVert (j + 1)) =
        some (evenEarColor P.length j)) ∧
      z ∈ P.support ∧
      ∃ m < P.length, P.length = st.depth (P.getVert m) + 1 + st.depth (P.getVert (m + 1))

private lemma earColorInv_init {n : ℕ} {G : SimpleGraph (Fin n)} {initQ : List (Fin n)}
    {inDk : Fin n → Bool} (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    (hDk_conn : (G.induce {w : Fin n | inDk w = true}).Connected) :
    EarColorInv G inDk initQ none (algDomGrowInit initQ.toFinset) := by
  have hset : (initQ.toFinset : Set (Fin n)) = {w : Fin n | inDk w = true} := by
    ext x; simp [hmem x]
  rw [algDomGrowInit_def]
  refine ⟨fun z hz ↦ by simp [hmem z, hz],
    fun z hz ↦ .inl ((hmem z).mp (by simpa using hz)),
    (by rw [hset]; exact hDk_conn), fun _ _ ↦ rfl,
    fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h,
    fun _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h,
    fun z hz hzf ↦ by
      have hzt := (hmem z).mp (by simpa using hz); simp [hzt] at hzf⟩

private lemma earColorInv_active_mono {n : ℕ} {G : SimpleGraph (Fin n)} {inDk : Fin n → Bool}
    {q q' : List (Fin n)} {act act' : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    {s : ℕ} (hec : EarColorInv G inDk q act st)
    (hact : ∀ a b : Fin n, inDk a = true → a ∉ q →
      (∀ w rem, act = some (w, rem) → w = a → b ∉ rem) →
      a ∉ q' ∧ (∀ w rem, act' = some (w, rem) → w = a → b ∉ rem)) :
    EarColorInv G inDk q' act' { st with steps := s } := by
  refine { hec with earCol_some_imp := fun a b col h ↦ ?_ }
  rcases hec.earCol_some_imp a b col h with h1 | h2 | ⟨hf, hp1, hp2, ha, hb, hcase⟩
  · exact .inl h1
  · exact .inr (.inl h2)
  · refine .inr (.inr ⟨hf, hp1, hp2, ha, hb, ?_⟩)
    rcases hcase with ⟨hat, hbf, hanq, hm⟩ | ⟨hbt, haf, hbnq, hm⟩ | hboth
    · obtain ⟨h1, h2⟩ := hact a b hat hanq hm; exact .inl ⟨hat, hbf, h1, h2⟩
    · obtain ⟨h1, h2⟩ := hact b a hbt hbnq hm; exact .inr (.inl ⟨hbt, haf, h1, h2⟩)
    · exact .inr (.inr hboth)

private lemma earColorInv_visit {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q (some (u, v :: rem)) st)
    (hec : EarColorInv G inDk q (some (u, v :: rem)) st)
    (hv_dk : inDk v = false) (hv_foot : st.foot v = none) :
    let res := algDomGrowStep inDk u v q st
    EarColorInv G inDk res.1 (some (u, rem)) res.2 := by
  dsimp only
  have hstep : algDomGrowStep inDk u v q st = (q ++ [v], { st with
      foot := Function.update st.foot v
        (some (match st.foot u with | none => (v, u) | some p => p))
      parent := Function.update st.parent v (some u)
      depth := Function.update st.depth v (st.depth u + 1), steps := st.steps + 1 }) := by
    rw [algDomGrowStep_def]; simp only [hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]; rfl
  rw [hstep]; dsimp only
  have hv_not_dNext : v ∉ st.dNext := fun h ↦ (hec.dNext_visited v h).elim
    (fun h1 ↦ by simp [h1] at hv_dk) (fun h2 ↦ by simp [hv_foot] at h2)
  have hv_not_pec : st.parentEdgeColour v = none := by
    cases h : st.parentEdgeColour v with
    | none => rfl
    | some _ => have := (ht.pec_not_mem hA hnd hmem (by rw [h]; rfl)).2; simp [hv_foot] at this
  have hfoot_ne : ∀ z ∈ st.dNext, z ≠ v := fun z hz hzv ↦ hv_not_dNext (hzv ▸ hz)
  refine ⟨hec.dNext_dk, fun z hz ↦ (hec.dNext_visited z hz).elim .inl
      fun h ↦ .inr (by dsimp only; rwa [Function.update_of_ne (hfoot_ne z hz)]),
    hec.dNext_conn, hec.earCol_symm, hec.earCol_adj_dNext, fun a b col hab ↦ ?_,
    hec.pec_dNext, fun z z₁ z₀ hfz hpec_z ↦ ?_, fun z hz hzf ↦ ?_⟩
  · dsimp only at hab
    have ⟨_, ha, hb⟩ := hec.earCol_adj_dNext a b col hab
    have hav : a ≠ v := hfoot_ne a ha; have hbv : b ≠ v := hfoot_ne b hb
    rcases hec.earCol_some_imp a b col hab with ⟨hp, hs⟩ | ⟨hp, hs⟩ |
        ⟨hf, hp1, hp2, ha', hb', hcase⟩
    · exact .inl ⟨by dsimp only; rwa [Function.update_of_ne hbv], hs⟩
    · exact .inr (.inl ⟨by dsimp only; rwa [Function.update_of_ne hav], hs⟩)
    · refine .inr (.inr ⟨by
          dsimp only; rwa [Function.update_of_ne hav, Function.update_of_ne hbv],
        by dsimp only; rwa [Function.update_of_ne hav],
        by dsimp only; rwa [Function.update_of_ne hbv],
        fun hk a₁ a₀ hfa ↦ ha' hk a₁ a₀ (by
          dsimp only at hfa; rwa [Function.update_of_ne hav] at hfa),
        fun hk b₁ b₀ hfb ↦ hb' hk b₁ b₀ (by
          dsimp only at hfb; rwa [Function.update_of_ne hbv] at hfb), ?_⟩)
      rcases hcase with ⟨hat, hbf, hanq, hm⟩ | ⟨hbt, haf, hbnq, hm⟩ | hboth
      · exact .inl ⟨hat, hbf, by simp [hanq, hav], fun w r' heq hwa hmem' ↦
          hm w (v :: r') (by cases heq; rfl) hwa (List.mem_cons_of_mem v hmem')⟩
      · exact .inr (.inl ⟨hbt, haf, by simp [hbnq, hbv], fun w r' heq hwa hmem' ↦
          hm w (v :: r') (by cases heq; rfl) hwa (List.mem_cons_of_mem v hmem')⟩)
      · exact .inr (.inr hboth)
  · dsimp only at hfz hpec_z ⊢
    have hzv : z ≠ v := fun h ↦ by rw [h, hv_not_pec] at hpec_z; simp at hpec_z
    rw [Function.update_of_ne hzv] at hfz
    obtain ⟨isA, h1, h2, h3⟩ := hec.pec_tree_color z z₁ z₀ hfz hpec_z
    exact ⟨isA, h1, by rwa [Function.update_of_ne hzv], fun pz hpz ↦ by
      rw [Function.update_of_ne hzv] at hpz ⊢; exact h3 pz hpz⟩
  · obtain ⟨u', v', P, hP, hP_len, hP_sub, hP_col, hzP, m, hm_lt, hm_len⟩ :=
      hec.ear_cover z hz hzf
    have hm1 := hfoot_ne _ (hP_sub _ (P.getVert_mem_support m))
    have hm2 := hfoot_ne _ (hP_sub _ (P.getVert_mem_support (m + 1)))
    exact ⟨u', v', P, hP, hP_len, hP_sub, hP_col, hzP, m, hm_lt, by simpa [hm1, hm2] using hm_len⟩

private lemma join_walk_getVert {V : Type*} {G : SimpleGraph V} {u₀ u v v₀ : V}
    (wU : G.Walk u₀ u) (huv : G.Adj u v) (wV : G.Walk v₀ v) :
    let P := (wU.concat huv).append wV.reverse
    (∀ j < wU.length, P.getVert j = wU.getVert j ∧ P.getVert (j + 1) = wU.getVert (j + 1)) ∧
    (P.getVert wU.length = u ∧ P.getVert (wU.length + 1) = v) ∧
    (∀ j, wU.length < j → j < wU.length + 1 + wV.length →
      let i := wU.length + 1 + wV.length - 1 - j
      i < wV.length ∧ P.getVert j = wV.getVert (i + 1) ∧ P.getVert (j + 1) = wV.getVert i) := by
  intro P; have h1 : (wU.concat huv).length = wU.length + 1 := Walk.length_concat wU huv
  have hgv : ∀ k ≤ wU.length, (wU.concat huv).getVert k = wU.getVert k := fun k hk ↦ by
    rw [Walk.concat_eq_append, Walk.getVert_append]
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · rw [ite_eq_left_iff.mpr (by omega)]
    · rw [ite_eq_right_iff.mpr (by omega), Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
  refine ⟨fun j hj ↦ ?_, ⟨?_, ?_⟩, fun j hj1 hj2 ↦ ?_⟩
  · rw [Walk.getVert_append, Walk.getVert_append, h1, ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), hgv j (by omega), hgv (j + 1) (by omega)]; exact ⟨rfl, rfl⟩
  · rw [Walk.getVert_append, h1, ite_eq_left_iff.mpr (by omega), hgv wU.length le_rfl,
      Walk.getVert_length]
  · rw [Walk.getVert_append, h1, ite_eq_right_iff.mpr (by omega), Nat.sub_self, Walk.getVert_zero]
  · set i := wU.length + 1 + wV.length - 1 - j; refine ⟨by omega, ?_, ?_⟩ <;>
    · rw [Walk.getVert_append, h1, ite_eq_right_iff.mpr (by omega), Walk.getVert_reverse]
      congr 1; omega

private lemma join_walk_support {V : Type*} {G : SimpleGraph V} {u₀ u v v₀ : V}
    (wU : G.Walk u₀ u) (huv : G.Adj u v) (wV : G.Walk v₀ v) (z : V) :
    z ∈ ((wU.concat huv).append wV.reverse).support ↔
      z ∈ wU.support ∨ z = v ∨ z ∈ wV.support := by
  rw [Walk.concat_eq_append, Walk.support_append, Walk.support_append, List.mem_append,
    List.mem_append]
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton]
  constructor
  · rintro ((h | rfl) | h)
    · exact .inl h
    · exact .inr (.inl rfl)
    · exact .inr (.inr (by simpa [Walk.support_reverse] using List.mem_of_mem_tail h))
  · rintro (h | rfl | h)
    · exact .inl (.inl h)
    · exact .inl (.inr rfl)
    · have hr : z ∈ wV.reverse.support := by simpa [Walk.support_reverse] using h
      rcases wV.reverse.mem_support_iff.mp hr with rfl | hzt
      · exact .inl (.inr rfl)
      · exact .inr hzt

private lemma setEdgeCol_symm {n : ℕ} {ec : Fin n → Fin n → Option (ℕ ⊕ ℕ)}
    (hsym : ∀ a b, ec a b = ec b a) (u v : Fin n) (col : ℕ ⊕ ℕ) (a b : Fin n) :
    setEdgeCol ec u v col a b = setEdgeCol ec u v col b a := by
  simp only [setEdgeCol_apply, hsym a b]; congr 1; exact propext (by tauto)

private lemma setEdgeCol_ne {n : ℕ} {ec : Fin n → Fin n → Option (ℕ ⊕ ℕ)} {u v : Fin n}
    {col : ℕ ⊕ ℕ} {a b : Fin n} (hne : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    setEdgeCol ec u v col a b = ec a b := by
  rw [setEdgeCol_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hne

private lemma tree_edge_of_root {n : ℕ} {G : SimpleGraph (Fin n)}
    {foot : Fin n → Option (Fin n × Fin n)} {parent : Fin n → Option (Fin n)} {depth : Fin n → ℕ}
    {inDk : Fin n → Bool} (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
    (isA : Bool) (x₁ x₀ : Fin n) (root_ok : ∀ c, pec x₁ = some c → c = poolCol isA 0)
    (htree : ∀ z z₁ z₀, foot z = some (z₁, z₀) → (pec z).isSome →
      ∃ isB : Bool, pec z₁ = some (poolCol isB 0) ∧ pec z = some (poolCol isB (depth z - 1)) ∧
        ∀ pz, parent z = some pz → ec pz z = some (poolCol isB (depth z - 1)))
    {x : Fin n} (w : G.Walk x₀ x)
    (hw : ∀ i < w.length, parent (w.getVert (i + 1)) = some (w.getVert i) ∧
      depth (w.getVert (i + 1)) = i + 1 ∧ inDk (w.getVert (i + 1)) = false ∧
      foot (w.getVert (i + 1)) = some (x₁, x₀))
    (i : ℕ) (hi : i < w.length) (hsome : (pec (w.getVert (i + 1))).isSome) :
    pec (w.getVert (i + 1)) = some (poolCol isA i) ∧
      ec (w.getVert i) (w.getVert (i + 1)) = some (poolCol isA i) := by
  have hsi := hw i hi
  obtain ⟨isB, h1, h2, h3⟩ := htree (w.getVert (i + 1)) x₁ x₀ hsi.2.2.2 hsome
  obtain rfl : isB = isA := by
    have heq := root_ok (poolCol isB 0) h1
    cases isB <;> cases isA <;> first | rfl | exact absurd heq (by decide)
  rw [hsi.2.1, Nat.add_sub_cancel] at h2 h3; exact ⟨h2, h3 (w.getVert i) hsi.1⟩

private lemma ec_none_of_pec_none {n : ℕ} {G : SimpleGraph (Fin n)}
    {foot : Fin n → Option (Fin n × Fin n)} {parent : Fin n → Option (Fin n)} {depth : Fin n → ℕ}
    (hpar : ∀ w pw, parent w = some pw → depth w = depth pw + 1)
    (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
    (himp : ∀ a b col, ec a b = some col →
      (parent b = some a ∧ (pec b).isSome) ∨ (parent a = some b ∧ (pec a).isSome) ∨
      (foot a ≠ foot b ∧ parent a ≠ some b ∧ parent b ≠ some a))
    {x₀ x : Fin n} (w : G.Walk x₀ x)
    (hw_p : ∀ i < w.length, parent (w.getVert (i + 1)) = some (w.getVert i)) :
    ∀ i < w.length, pec (w.getVert (i + 1)) = none → ec (w.getVert i) (w.getVert (i + 1)) = none :=
  fun i hi hnone ↦ by
    cases h : ec (w.getVert i) (w.getVert (i + 1)) with
    | none => rfl
    | some col =>
      exfalso; have hpi := hw_p i hi
      rcases himp _ _ col h with ⟨_, hb⟩ | ⟨hp, _⟩ | ⟨_, _, hne⟩
      · rw [hnone] at hb; simp at hb
      · have := hpar _ _ hpi; have := hpar _ _ hp; omega
      · exact hne hpi

private lemma active_u_tree_walk {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q (some (u, v :: rem)) st) :
    ∃ (u₀ u₁ : Fin n) (wU : G.Walk u₀ u),
      inDk u₀ = true ∧ wU.length = st.depth u ∧ wU.IsPath ∧
      (1 ≤ st.depth u → st.foot u = some (u₁, u₀) ∧ wU.getVert 1 = u₁) ∧
      (∀ i < wU.length, st.parent (wU.getVert (i + 1)) = some (wU.getVert i) ∧
        st.depth (wU.getVert (i + 1)) = i + 1 ∧ inDk (wU.getVert (i + 1)) = false ∧
        st.foot (wU.getVert (i + 1)) = some (u₁, u₀)) ∧
      (inDk u = true → wU.length = 0) ∧
      (∀ z ∈ wU.support, inDk z = true ∨ st.foot z = st.foot u) := by
  rcases (ht.active_spec hA hnd hmem).2.1 with hu_dk | hu_f
  · have hdk := ht.dk_sideInfo hA hnd hmem hu_dk
    exact ⟨u, u, Walk.nil, hu_dk, hdk.2.2.symm, Walk.IsPath.nil, fun _ ↦ by omega,
      fun _ hi ↦ by simp at hi, fun _ ↦ rfl,
      fun z hz ↦ .inl (by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu_dk)⟩
  · obtain ⟨⟨u₁, u₀⟩, hu_foot⟩ := Option.isSome_iff_exists.mp hu_f
    have hus := ht.foot_spec_and_treeWalk hA hnd hmem hu_foot
    obtain ⟨wU, hwU_len, hwU_path, hwU_step⟩ := hus.2.2.2.2.2.2.2.2.2
    refine ⟨u₀, u₁, wU, hus.2.1, hwU_len, hwU_path, fun _ ↦ ⟨hu_foot,
        (ht.foot_spec_and_treeWalk hA hnd hmem (hwU_step 0 (by omega)).2.2).2.2.2.2.2.2.2.2.1
          (hwU_step 0 (by omega)).2.1⟩,
      fun i hi ↦ ⟨(hwU_step i hi).1, (hwU_step i hi).2.1,
        ht.foot_not_mem hA hnd hmem (by simp [(hwU_step i hi).2.2]), (hwU_step i hi).2.2⟩,
      fun h ↦ by rw [hus.1] at h; simp at h, fun z hz ↦ ?_⟩
    obtain ⟨j, hj_eq, _⟩ := wU.mem_support_iff_exists_getVert.mp hz
    rcases j with _ | j'
    · rw [Walk.getVert_zero] at hj_eq; exact .inl (hj_eq ▸ hus.2.1)
    · exact .inr (by rw [← hj_eq, (hwU_step j' (by omega)).2.2, hu_foot])

private lemma earColorInv_meet {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q (some (u, v :: rem)) st)
    (hec : EarColorInv G inDk q (some (u, v :: rem)) st)
    (hv_dk : inDk v = false) {v₁ v₀ : Fin n} (hv_foot : st.foot v = some (v₁, v₀))
    (hne_foot : st.foot v ≠ st.foot u)
    (hc : ((match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁).isNone ||
      (st.parentEdgeColour v₁).isNone) = true) :
    let res := algDomGrowStep inDk u v q st
    EarColorInv G inDk res.1 (some (u, rem)) res.2 := by
  dsimp only
  set cU := match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁
  set cV := st.parentEdgeColour v₁
  have hstep : algDomGrowStep inDk u v q st = (q, algDomGrowMeetStep u v cU cV st) := by
    rw [algDomGrowStep_def]
    simp only [hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hv_foot.trans h) hne_foot)]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hc h)
  rw [hstep, algDomGrowMeetStep_def]; dsimp only
  set p := st.depth u + 1 + st.depth v
  set fwd := (cU == some (Sum.inl 0)) || (cV == some (Sum.inr 0)) || (cU.isNone && cV.isNone)
  set targetCol := earTargetCol p fwd
  set r1 := colorAncestors targetCol st.parent st.depth true p
    (st.depth u) u st.parentEdgeColour st.earCol st.dNext (st.steps + 1)
  set ec2 := setEdgeCol r1.2.1 u v (targetCol (st.depth u))
  set dN2 := insert u (insert v r1.2.2.1)
  set r3 := colorAncestors targetCol st.parent st.depth false p
    (st.depth v) v r1.1 ec2 dN2 (r1.2.2.2 + 1)
  have hact := ht.active_spec hA hnd hmem
  have hwin := ht.active_meeting_depth_window hA hnd hmem hv_dk hv_foot hne_foot hc
  have hhalf := depth_le_half_of_active_window hwin.1 hwin.2
  have hpar (w pw : Fin n) (hpw : st.parent w = some pw) := ht.parent_spec hA hnd hmem hpw
  have hpar_uv : st.parent u ≠ some v := fun hpu ↦ by
    have hfu := (hpar u v hpu).2.2.2; rw [hv_foot] at hfu; exact hne_foot (hv_foot.trans hfu.symm)
  have huv_none : st.earCol u v = none := by
    cases h : st.earCol u v with
    | none => rfl
    | some col =>
      exfalso; rcases hec.earCol_some_imp u v col h with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, _, _, ha, hb, hs⟩
      · exact hact.2.2.2.2 hp
      · exact hpar_uv hp
      · rcases hs with ⟨_, _, _, hm⟩ | ⟨hbt, _⟩ | ⟨hu_dk, _⟩
        · exact hm u (v :: rem) rfl rfl (by simp)
        · rw [hbt] at hv_dk; simp at hv_dk
        · obtain ⟨⟨u₁, u₀⟩, hu_foot⟩ :=
            Option.isSome_iff_exists.mp (hact.2.1.resolve_left (by simp [hu_dk]))
          have h1 := ha hu_dk u₁ u₀ hu_foot; have h2 := hb hv_dk v₁ v₀ hv_foot
          simp only [cU, cV, hu_foot] at hc
          cases h1' : st.parentEdgeColour u₁ <;> cases h2' : st.parentEdgeColour v₁ <;> simp_all
  have hv_spec := ht.foot_spec_and_treeWalk hA hnd hmem hv_foot
  obtain ⟨wV, hwV_len, hwV_path, hwV_step⟩ := hv_spec.2.2.2.2.2.2.2.2.2
  have hwV_step' : ∀ i < wV.length, st.parent (wV.getVert (i + 1)) = some (wV.getVert i) ∧
      st.depth (wV.getVert (i + 1)) = i + 1 ∧ inDk (wV.getVert (i + 1)) = false ∧
      st.foot (wV.getVert (i + 1)) = some (v₁, v₀) := fun i hi ↦
    ⟨(hwV_step i hi).1, (hwV_step i hi).2.1,
      ht.foot_not_mem hA hnd hmem (by simp [(hwV_step i hi).2.2]), (hwV_step i hi).2.2⟩
  have hv1_h : 1 ≤ st.depth v → st.foot v = some (v₁, v₀) ∧ wV.getVert 1 = v₁ := fun _ ↦
    ⟨hv_foot, (ht.foot_spec_and_treeWalk hA hnd hmem (hwV_step 0 (by omega)).2.2).2.2.2.2.2.2.2.2.1
      (hwV_step 0 (by omega)).2.1⟩
  obtain ⟨u₀, u₁, wU, hu0_dk, hwU_len, hwU_path, hwu1, hwU_step, hulen0, hwU_vis⟩ :=
    active_u_tree_walk hA hnd hmem ht
  have hec_imp_simp : ∀ a b col, st.earCol a b = some col →
      (st.parent b = some a ∧ (st.parentEdgeColour b).isSome) ∨
      (st.parent a = some b ∧ (st.parentEdgeColour a).isSome) ∨
      (st.foot a ≠ st.foot b ∧ st.parent a ≠ some b ∧ st.parent b ≠ some a) := fun a b col h ↦ by
    rcases hec.earCol_some_imp a b col h with h1 | h2 | ⟨hf, hp1, hp2, _⟩
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr ⟨hf, hp1, hp2⟩)
  have hroot_U : ∀ c, st.parentEdgeColour u₁ = some c → st.foot u = some (u₁, u₀) →
      c = poolCol fwd 0 := fun c hc_u1 hu_foot ↦ by
    have hcU_eq : cU = some c := by simp only [cU, hu_foot, hc_u1]
    obtain ⟨isB, h1, _, _⟩ := hec.pec_tree_color u₁ u₁ u₀
      (ht.foot_spec_and_treeWalk hA hnd hmem hu_foot).2.2.2.2.2.2.1 (by simp [hc_u1])
    rw [hc_u1, Option.some.injEq] at h1; subst c
    cases isB with
    | true => rw [show fwd = true by simp [fwd, hcU_eq]]
    | false =>
      have hcV_n : cV = none := by simp only [cU, cV, hu_foot, hc_u1] at hc; simpa using hc
      rw [show fwd = false by simp [fwd, hcU_eq, hcV_n]]
  have hroot_V : ∀ c, st.parentEdgeColour v₁ = some c → c = poolCol (!fwd) 0 := fun c hc_v1 ↦ by
    have hcU_n : cU = none := by simp only [cV, hc_v1] at hc; simpa using hc
    obtain ⟨isB, h1, _, _⟩ := hec.pec_tree_color v₁ v₁ v₀ hv_spec.2.2.2.2.2.2.1 (by simp [hc_v1])
    rw [hc_v1, Option.some.injEq] at h1; subst c
    cases isB with
    | true => rw [show fwd = false by simp [fwd, hcU_n, cV, hc_v1]]; rfl
    | false => rw [show fwd = true by simp [fwd, cV, hc_v1]]; rfl
  have hpw_U : ∀ i < wU.length, (st.parentEdgeColour (wU.getVert (i + 1))).isSome →
      st.parentEdgeColour (wU.getVert (i + 1)) = some (poolCol fwd i) ∧
      st.earCol (wU.getVert i) (wU.getVert (i + 1)) = some (poolCol fwd i) := fun i hi hs ↦
    tree_edge_of_root st.parentEdgeColour st.earCol fwd u₁ u₀
      (fun c hc' ↦ hroot_U c hc' (hwu1 (by omega)).1) hec.pec_tree_color wU hwU_step i hi hs
  have hpe_U := ec_none_of_pec_none (fun w pw hp ↦ (hpar w pw hp).2.2.1)
    st.parentEdgeColour st.earCol hec_imp_simp wU (fun i hi ↦ (hwU_step i hi).1)
  have htarg_L : ∀ d, 1 ≤ d → d ≤ st.depth u →
      targetCol (if true then d - 1 else p - d) = poolCol fwd (d - 1) := fun d hd1 hd2 ↦ by
    simp only [targetCol, ite_true]; exact earTargetCol_eq_poolCol_left hhalf.1 fwd hd1 hd2
  have htarg_R : ∀ d, 1 ≤ d → d ≤ st.depth v →
      targetCol (if false then d - 1 else p - d) = poolCol (!fwd) (d - 1) := fun d hd1 hd2 ↦ by
    simp only [targetCol, Bool.false_eq_true, ite_false]
    exact earTargetCol_eq_poolCol_right rfl hhalf.2 fwd hd1 hd2
  have hr1 := colorAncestors_spec inDk st.parent st.foot st.depth
    (fun _ hx ↦ ht.dk_sideInfo hA hnd hmem hx) (ht.foot_iff_parent hA hnd hmem) hpar
    targetCol true p fwd (st.depth u) u u₀ u₁ wU rfl hwU_len hu0_dk hwu1 hwU_step htarg_L
    st.parentEdgeColour st.earCol st.dNext (st.steps + 1) (hec.dNext_dk u₀ hu0_dk)
    (fun _ hx ↦ ht.pec_not_mem hA hnd hmem hx)
    (fun z pz hpz hz hdk_pz ↦ .inl (ht.pec_anc_closed hA hnd hmem hpz hz hdk_pz))
    hec.pec_dNext hpe_U hpw_U hec.earCol_symm hec.earCol_adj_dNext
  have hr1_tree := colorAncestors_tree_color_of_spec fwd hwU_len hwu1
    (fun i hi ↦ ⟨(hwU_step i hi).1, (hwU_step i hi).2.1, (hwU_step i hi).2.2.2⟩)
    hr1 hec.pec_tree_color
  have hpd_r1 : ∀ z, (r1.1 z).isSome → z ∈ dN2 := fun z hz ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hr1.pec_dNext z hz))
  have hsym_ec2 : ∀ a b, ec2 a b = ec2 b a :=
    setEdgeCol_symm hr1.ec_symm u v (targetCol (st.depth u))
  have hadj_ec2 : ∀ a b col, ec2 a b = some col → G.Adj a b ∧ a ∈ dN2 ∧ b ∈ dN2 :=
    fun a b col h ↦ by
      simp only [ec2, setEdgeCol_apply] at h; split_ifs at h with heq
      · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hact.1, by simp [dN2], by simp [dN2]⟩
        · exact ⟨hact.1.symm, by simp [dN2], by simp [dN2]⟩
      · obtain ⟨h1, h2, h3⟩ := hr1.ec_adj a b col h
        exact ⟨h1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3)⟩
  have hec2_imp_simp : ∀ a b col, ec2 a b = some col →
      (st.parent b = some a ∧ (r1.1 b).isSome) ∨
      (st.parent a = some b ∧ (r1.1 a).isSome) ∨
      (st.foot a ≠ st.foot b ∧ st.parent a ≠ some b ∧ st.parent b ≠ some a) := fun a b col h ↦ by
    by_cases h_ab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases h_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨hne_foot.symm, hpar_uv, hact.2.2.2.2⟩)
      · exact .inr (.inr ⟨hne_foot, hact.2.2.2.2, hpar_uv⟩)
    · have hr1_h : r1.2.1 a b = some col := by dsimp only [ec2] at h; rwa [setEdgeCol_ne h_ab] at h
      by_cases heq_ec : r1.2.1 a b = st.earCol a b
      · rw [heq_ec] at hr1_h
        rcases hec_imp_simp a b col hr1_h with ⟨hp, hs⟩ | ⟨hp, hs⟩ | h3
        · exact .inl ⟨hp, by rw [hr1.pec_pres b hs]; exact hs⟩
        · exact .inr (.inl ⟨hp, by rw [hr1.pec_pres a hs]; exact hs⟩)
        · exact .inr (.inr h3)
      · obtain ⟨i, hi, hverts, hsome⟩ := hr1.ec_diff a b heq_ec
        rcases hverts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨(hwU_step i hi).1, hsome⟩
        · exact .inr (.inl ⟨(hwU_step i hi).1, hsome⟩)
  have htree_ec2 : ∀ z z₁ z₀, st.foot z = some (z₁, z₀) → (r1.1 z).isSome →
      ∃ isB : Bool, r1.1 z₁ = some (poolCol isB 0) ∧ r1.1 z = some (poolCol isB (st.depth z - 1)) ∧
        ∀ pz, st.parent z = some pz → ec2 pz z = some (poolCol isB (st.depth z - 1)) := by
    intro z z₁ z₀ hfz hrz; obtain ⟨isB, h1, h2, h3⟩ := hr1_tree z z₁ z₀ hfz hrz
    refine ⟨isB, h1, h2, fun pz hpz ↦ ?_⟩
    have hne_pair : ¬ ((pz = u ∧ z = v) ∨ (pz = v ∧ z = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hact.2.2.2.2 hpz, hpar_uv hpz]
    dsimp only [ec2]; rw [setEdgeCol_ne hne_pair]; exact h3 pz hpz
  have hv1_not_u : ∀ c, r1.1 v₁ = some c → c = poolCol (!fwd) 0 := fun c hc_v1 ↦ by
    have heq : r1.1 v₁ = st.parentEdgeColour v₁ := by
      by_contra hne; obtain ⟨i, hi, hv1_gv, _⟩ := hr1.pec_diff v₁ hne
      have hfs := (hwU_step i hi).2.2.2; rw [← hv1_gv, hv_spec.2.2.2.2.2.2.1] at hfs
      exact hne_foot (hv_foot.trans (hfs.trans (hwu1 (by omega)).1.symm))
    rw [heq] at hc_v1; exact hroot_V c hc_v1
  have hpw_V := tree_edge_of_root r1.1 ec2 (!fwd) v₁ v₀ hv1_not_u htree_ec2 wV hwV_step'
  have hpe_V := ec_none_of_pec_none (fun w pw hp ↦ (hpar w pw hp).2.2.1)
    r1.1 ec2 hec2_imp_simp wV (fun i hi ↦ (hwV_step' i hi).1)
  have hv0_dN2 : v₀ ∈ dN2 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (hr1.dNext_sub (hec.dNext_dk v₀ hv_spec.2.1)))
  have hr3 := colorAncestors_spec inDk st.parent st.foot st.depth
    (fun _ hx ↦ ht.dk_sideInfo hA hnd hmem hx) (ht.foot_iff_parent hA hnd hmem) hpar
    targetCol false p (!fwd) (st.depth v) v v₀ v₁ wV rfl hwV_len hv_spec.2.1 hv1_h hwV_step'
    htarg_R r1.1 ec2 dN2 (r1.2.2.2 + 1) hv0_dN2 hr1.pec_not_dk
    (fun z pz hpz hz hdk_pz ↦ .inl (hr1.pec_anc z pz hpz hz hdk_pz)) hpd_r1 hpe_V hpw_V
    hsym_ec2 hadj_ec2
  have hr3_tree := colorAncestors_tree_color_of_spec (!fwd) hwV_len
    hv1_h (fun i hi ↦ ⟨(hwV_step i hi).1, (hwV_step i hi).2.1, (hwV_step i hi).2.2⟩)
    hr3 htree_ec2
  let P_raw : G.Walk u₀ v₀ := (wU.concat hact.1).append wV.reverse
  have hP_raw_supp := join_walk_support wU hact.1 wV
  have hP_raw_de : IsDEar G {w | inDk w = true} P_raw :=
    isDEar_join_treePaths inDk st.foot wU hact.1 wV hu0_dk hv_spec.2.1 hwU_path hwV_path
      (by omega : 1 ≤ wV.length) hwU_vis
      (fun i hi ↦ ⟨(hwU_step i hi).2.2.1, by rw [(hwU_step i hi).2.2.2, (hwu1 (by omega)).1]⟩)
      (fun i hi ↦ ⟨(hwV_step' i hi).2.2.1, (hwV_step' i hi).2.2.2.trans hv_foot.symm⟩)
      (hv_foot ▸ hne_foot) (fun j hj heq ↦ by
        have hp := (hwV_step j hj).1; rw [heq] at hp; exact fun hju ↦ hact.2.2.2.2 (hju ▸ hp))
  have hP_raw_sub : ∀ z ∈ P_raw.support, z ∈ r3.2.2.1 := fun z hz ↦ by
    rcases (hP_raw_supp z).mp hz with hzu | rfl | hzv
    · exact hr3.dNext_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hr1.walk_sub z hzu)))
    · exact hr3.dNext_sub (by simp [dN2])
    · exact hr3.walk_sub z hzv
  have hr3_mem : ∀ z ∈ r3.2.2.1, z ∈ st.dNext ∨ z ∈ P_raw.support := fun z hz ↦ by
    rcases hr3.dNext_mem z hz with hzd2 | hzwV
    · simp only [dN2, Finset.mem_insert] at hzd2
      rcases hzd2 with hzu | hzv | hzr1
      · exact .inr ((hP_raw_supp z).mpr (.inl (hzu ▸ wU.end_mem_support)))
      · exact .inr ((hP_raw_supp z).mpr (.inr (.inl hzv)))
      · exact (hr1.dNext_mem z hzr1).elim .inl (fun h ↦ .inr ((hP_raw_supp z).mpr (.inl h)))
    · exact .inr ((hP_raw_supp z).mpr (.inr (.inr hzwV)))
  have hd_sub : (st.dNext : Set (Fin n)) ⊆ (r3.2.2.1 : Set (Fin n)) := fun z hz ↦
    hr3.dNext_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hr1.dNext_sub hz)))
  have hu0_r3 : u₀ ∈ r3.2.2.1 := hd_sub (hec.dNext_dk u₀ hu0_dk)
  have hreach_u0 : ∀ z (hz : z ∈ r3.2.2.1),
      (G.induce (r3.2.2.1 : Set (Fin n))).Reachable ⟨u₀, hu0_r3⟩ ⟨z, hz⟩ := fun z hz ↦ by
    rcases hr3_mem z hz with hzd | hzP
    · exact (hec.dNext_conn ⟨u₀, hec.dNext_dk u₀ hu0_dk⟩ ⟨z, hzd⟩).map
        (G.induceHomOfLE hd_sub).toHom
    · exact ((P_raw.takeUntil z hzP).induce (r3.2.2.1 : Set (Fin n))
        (fun w hw ↦ hP_raw_sub w (Walk.support_takeUntil_subset_support P_raw hzP hw))).reachable
  have hP_raw_col : ∀ j < p,
      r3.2.1 (P_raw.getVert j) (P_raw.getVert (j + 1)) = some (targetCol j) := fun j hj ↦ by
    have hgv := join_walk_getVert wU hact.1 wV; dsimp only at hgv
    rcases lt_trichotomy j (st.depth u) with hj_lt | hj_eq | hj_gt
    · have hj_wU : j < wU.length := by omega
      obtain ⟨hL1, hL2⟩ := hgv.1 j hj_wU; rw [hL1, hL2]
      have hne_uv_pair : ¬ ((wU.getVert j = u ∧ wU.getVert (j + 1) = v) ∨
          (wU.getVert j = v ∧ wU.getVert (j + 1) = u)) := by
        have hv_not_wU : v ∉ wU.support := fun hv_mem ↦
          (hwU_vis v hv_mem).elim (fun hvt ↦ by simp [hv_dk] at hvt) hne_foot
        rintro (⟨_, h2⟩ | ⟨h1', _⟩)
        · exact hv_not_wU (h2 ▸ wU.getVert_mem_support (j + 1))
        · exact hv_not_wU (h1' ▸ wU.getVert_mem_support j)
      have h2 : ec2 (wU.getVert j) (wU.getVert (j + 1)) = some (poolCol fwd j) := by
        dsimp only [ec2]; rw [setEdgeCol_ne hne_uv_pair]; exact (hr1.walk_col j hj_wU).2
      have ht := earTargetCol_eq_poolCol_left hhalf.1 fwd (by omega : 1 ≤ j + 1)
        (by omega : j + 1 ≤ st.depth u)
      rw [Nat.add_sub_cancel] at ht; rw [hr3.ec_pres _ _ _ h2, ← ht]
    · rw [hj_eq, ← hwU_len, hgv.2.1.1, hgv.2.1.2, hwU_len]
      refine hr3.ec_pres u v (targetCol (st.depth u)) ?_
      dsimp only [ec2]
      rw [setEdgeCol_apply, ite_eq_left_iff.mpr fun h ↦ absurd (.inl ⟨rfl, rfl⟩) h]
    · have hj_r : wU.length < j ∧ j < wU.length + 1 + wV.length := by omega
      obtain ⟨hi_lt, hR1, hR2⟩ := hgv.2.2 j hj_r.1 hj_r.2
      set i := wU.length + 1 + wV.length - 1 - j
      have hr3_i := (hr3.walk_col i hi_lt).2
      rw [hr3.ec_symm (wV.getVert i) (wV.getVert (i + 1))] at hr3_i; rw [hR1, hR2, hr3_i]
      have ht := earTargetCol_eq_poolCol_right rfl hhalf.2 fwd (by omega : 1 ≤ i + 1)
        (by omega : i + 1 ≤ st.depth v)
      rw [show p - (i + 1) = j by omega, Nat.add_sub_cancel] at ht; exact congrArg some ht.symm
  refine ⟨fun z hz ↦ hd_sub (hec.dNext_dk z hz), fun z hz ↦ ?_,
    { preconnected := fun a b ↦ (hreach_u0 a.1 a.2).symm.trans (hreach_u0 b.1 b.2)
      nonempty := ⟨⟨u₀, hu0_r3⟩⟩ },
    hr3.ec_symm, hr3.ec_adj, fun a b col hab ↦ ?_, hr3.pec_dNext, hr3_tree, fun z hz hzf ↦ ?_⟩
  · rcases hr3_mem z hz with hzd | hzP
    · exact hec.dNext_visited z hzd
    · rcases (hP_raw_supp z).mp hzP with hzu | rfl | hzwV
      · by_cases hzd : inDk z = true
        · exact .inl hzd
        · have hfu := (hwU_vis z hzu).resolve_left hzd
          rcases hact.2.1 with hu_t | hu_f
          · obtain ⟨j, hj_eq, _⟩ := wU.mem_support_iff_exists_getVert.mp hzu
            have hj0 : j = 0 := by have := hulen0 hu_t; omega
            subst hj0; rw [Walk.getVert_zero] at hj_eq; exact .inl (hj_eq ▸ hu0_dk)
          · exact .inr (by simp [hfu, hu_f])
      · exact .inr (by simp [hv_foot])
      · obtain ⟨j, hj_eq, _⟩ := wV.mem_support_iff_exists_getVert.mp hzwV
        rcases j with _ | j'
        · rw [Walk.getVert_zero] at hj_eq; exact .inl (hj_eq ▸ hv_spec.2.1)
        · exact .inr (by rw [← hj_eq, (hwV_step j' (by omega)).2.2]; rfl)
  · by_cases hne3 : r3.2.1 a b ≠ ec2 a b
    · obtain ⟨i, hi, hverts, hsome⟩ := hr3.ec_diff a b hne3
      rcases hverts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨(hwV_step i hi).1, hsome⟩
      · exact .inr (.inl ⟨(hwV_step i hi).1, hsome⟩)
    · have hec2_eq : ec2 a b = some col := by simpa [not_ne_iff.mp hne3] using hab
      by_cases h_uv : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · have h_ru : inDk u = false → ∀ u₁' u₀', st.foot u = some (u₁', u₀') →
            (r3.1 u₁').isSome := fun _ u₁' u₀' hfu ↦ by
          have hu_pos := (ht.foot_spec_and_treeWalk hA hnd hmem hfu).2.2.2.2.2.2.2.1
          obtain ⟨hfu', hgv1⟩ := hwu1 hu_pos
          rw [hfu, Option.some.injEq] at hfu'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfu'
          have h1 := (hr1.walk_col 0 (by omega)).1; rw [hgv1] at h1
          have hr1_s : (r1.1 u₁').isSome := by rw [h1]; rfl
          rw [hr3.pec_pres u₁' hr1_s]; exact hr1_s
        have h_rv : inDk v = false → ∀ v₁' v₀', st.foot v = some (v₁', v₀') →
            (r3.1 v₁').isSome := fun _ v₁' v₀' hfv ↦ by
          rw [hv_foot, Option.some.injEq] at hfv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfv
          have h1 := (hr3.walk_col 0 (by omega)).1
          rw [(hv1_h hv_spec.2.2.2.2.2.2.2.1).2] at h1; rw [h1]; rfl
        have hnd_rem : v ∉ rem :=
          (List.nodup_cons.mp ((hA.nodup u).sublist hact.2.2.2.1.sublist)).1
        refine .inr (.inr ?_)
        rcases h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hne_foot.symm, hpar_uv, hact.2.2.2.2, h_ru, h_rv, ?_⟩
          by_cases ha_d : inDk a = true
          · exact .inl ⟨ha_d, hv_dk, hact.2.2.1, fun _ _ heq _ ↦ by cases heq; exact hnd_rem⟩
          · exact .inr (.inr ⟨Bool.eq_false_iff.mpr ha_d, hv_dk⟩)
        · refine ⟨hne_foot, hact.2.2.2.2, hpar_uv, h_rv, h_ru, ?_⟩
          by_cases hb_d : inDk b = true
          · exact .inr (.inl ⟨hb_d, hv_dk, hact.2.2.1,
              fun _ _ heq _ ↦ by cases heq; exact hnd_rem⟩)
          · exact .inr (.inr ⟨hv_dk, Bool.eq_false_iff.mpr hb_d⟩)
      · have hr1_eq : r1.2.1 a b = some col := by
          dsimp only [ec2] at hec2_eq; rwa [setEdgeCol_ne h_uv] at hec2_eq
        by_cases hne1 : r1.2.1 a b ≠ st.earCol a b
        · obtain ⟨i, hi, hverts, hsome⟩ := hr1.ec_diff a b hne1
          have hs' : (r3.1 (wU.getVert (i + 1))).isSome := by rw [hr3.pec_pres _ hsome]; exact hsome
          rcases hverts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨(hwU_step i hi).1, hs'⟩
          · exact .inr (.inl ⟨(hwU_step i hi).1, hs'⟩)
        · rw [not_ne_iff.mp hne1] at hr1_eq
          have lift1 {w : Fin n} (hw : (st.parentEdgeColour w).isSome) : (r1.1 w).isSome := by
            rw [hr1.pec_pres w hw]; exact hw
          have lift3 {w : Fin n} (hw : (r1.1 w).isSome) : (r3.1 w).isSome := by
            rw [hr3.pec_pres w hw]; exact hw
          rcases hec.earCol_some_imp a b col hr1_eq with ⟨hp, hs⟩ | ⟨hp, hs⟩ |
              ⟨hf, hp1, hp2, ha, hb, hcase⟩
          · exact .inl ⟨hp, lift3 (lift1 hs)⟩
          · exact .inr (.inl ⟨hp, lift3 (lift1 hs)⟩)
          · refine .inr (.inr ⟨hf, hp1, hp2, fun h a₁ a₀ ha' ↦ lift3 (lift1 (ha h a₁ a₀ ha')),
              fun h b₁ b₀ hb' ↦ lift3 (lift1 (hb h b₁ b₀ hb')), ?_⟩)
            rcases hcase with ⟨hat, hbf, hanq, hm⟩ | ⟨hbt, haf, hbnq, hm⟩ | hboth
            · exact .inl ⟨hat, hbf, hanq, fun w r' heq hwa hmem' ↦
                hm w (v :: r') (by cases heq; rfl) hwa (List.mem_cons_of_mem v hmem')⟩
            · exact .inr (.inl ⟨hbt, haf, hbnq, fun w r' heq hwa hmem' ↦
                hm w (v :: r') (by cases heq; rfl) hwa (List.mem_cons_of_mem v hmem')⟩)
            · exact .inr (.inr hboth)
  · rcases hr3_mem z hz with hzd | hzP
    · obtain ⟨u', v', P, hP, hP_len, hP_sub, hP_col, hzP, m, hm_lt, hm_len⟩ :=
        hec.ear_cover z hzd hzf
      refine ⟨u', v', P, hP, hP_len, fun x hx ↦ hd_sub (hP_sub x hx), fun j hj ↦ ?_,
        hzP, m, hm_lt, hm_len⟩
      have hcol_j := hP_col j hj
      have hne_uv_j : ¬ ((P.getVert j = u ∧ P.getVert (j + 1) = v) ∨
          (P.getVert j = v ∧ P.getVert (j + 1) = u)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2, huv_none] at hcol_j; simp at hcol_j
        · rw [h1, h2, hec.earCol_symm, huv_none] at hcol_j; simp at hcol_j
      have hec2_j : ec2 (P.getVert j) (P.getVert (j + 1)) = some (evenEarColor P.length j) := by
        dsimp only [ec2]; rw [setEdgeCol_ne hne_uv_j]; exact hr1.ec_pres _ _ _ hcol_j
      exact hr3.ec_pres _ _ _ hec2_j
    · have hP_raw_len : P_raw.length = p := by
        dsimp only [P_raw]
        rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, hwU_len, hwV_len]
      have hp_ge2 : 2 ≤ p := by have := hv_spec.2.2.2.2.2.2.2.1; omega
      have hgv := join_walk_getVert wU hact.1 wV; dsimp only at hgv
      cases hfwd : fwd with
      | true =>
        refine ⟨u₀, v₀, P_raw, hP_raw_de, by omega, hP_raw_sub, fun j hj ↦ ?_,
          hzP, st.depth u, by omega, ?_⟩
        · have hcol := hP_raw_col j (by omega)
          simp only [targetCol, earTargetCol_def, hfwd] at hcol
          dsimp only; rw [hP_raw_len]; exact hcol
        · dsimp only; rw [hP_raw_len, ← hwU_len, hgv.2.1.1, hgv.2.1.2]
      | false =>
        refine ⟨v₀, u₀, P_raw.reverse, hP_raw_de.reverse, by simpa using by omega,
          fun x hx ↦ hP_raw_sub x (by simpa [Walk.support_reverse] using hx), fun j hj ↦ ?_,
          by simpa [Walk.support_reverse] using hzP, st.depth v, by simpa using by omega, ?_⟩
        · rw [Walk.length_reverse, hP_raw_len] at hj ⊢; dsimp only
          rw [Walk.getVert_reverse, Walk.getVert_reverse, hP_raw_len, hr3.ec_symm,
            show p - (j + 1) = p - 1 - j by omega, show p - j = p - 1 - j + 1 by omega]
          have hcol := hP_raw_col (p - 1 - j) (by omega)
          simp only [targetCol, earTargetCol_def, hfwd, show p - 1 - (p - 1 - j) = j by omega]
            at hcol
          exact hcol
        · dsimp only; rw [Walk.length_reverse, Walk.getVert_reverse, Walk.getVert_reverse,
            hP_raw_len, show p - st.depth v = st.depth u + 1 by omega,
            show p - (st.depth v + 1) = st.depth u by omega, ← hwU_len, hgv.2.1.2, hgv.2.1.1]
          omega

private lemma earColorInv_trace {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    (hDk_conn : (G.induce {w : Fin n | inDk w = true}).Connected)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) : EarColorInv G inDk q active st := by
  induction ht with
  | init => exact earColorInv_init hmem hDk_conn
  | pop _ ih =>
    exact earColorInv_active_mono ih fun _ _ _ hanq _ ↦ by
      rw [List.mem_cons, not_or] at hanq
      exact ⟨hanq.2, fun w _ heq hwa _ ↦ by cases heq; exact hanq.1 hwa.symm⟩
  | finishScan _ ih =>
    exact earColorInv_active_mono ih fun _ _ _ hanq _ ↦ ⟨hanq, fun _ _ h ↦ by simp at h⟩
  | scanStep ht' ih =>
    rename_i u v rem q' st'
    have hstepsOnly : EarColorInv G inDk q' (some (u, rem)) { st' with steps := st'.steps + 1 } :=
      earColorInv_active_mono ih fun _ _ _ hanq hm ↦ ⟨hanq, fun _ _ heq hwa hmem' ↦ by
        cases heq; exact hm u (v :: rem) rfl hwa (List.mem_cons_of_mem v hmem')⟩
    cases hv_dk : inDk v with
    | true =>
      have hstep : algDomGrowStep inDk u v q' st' = (q', { st' with steps := st'.steps + 1 }) := by
        rw [algDomGrowStep_def]; simp [hv_dk]
      rw [hstep]; exact hstepsOnly
    | false =>
      cases hv_foot : st'.foot v with
      | none => simpa using earColorInv_visit hA hnd hmem ht' ih hv_dk hv_foot
      | some vf =>
        rcases vf with ⟨v₁, v₀⟩
        by_cases hfeq : st'.foot v = st'.foot u
        · have hstep : algDomGrowStep inDk u v q' st' =
              (q', { st' with steps := st'.steps + 1 }) := by
            rw [algDomGrowStep_def]
            simp only [hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
            exact ite_eq_left_iff.mpr (fun h ↦ absurd (hv_foot.symm.trans hfeq) h)
          rw [hstep]; exact hstepsOnly
        · cases hc : (match st'.foot u with
            | none => none | some (u₁, _) => st'.parentEdgeColour u₁).isNone ||
              (st'.parentEdgeColour v₁).isNone with
          | true => exact earColorInv_meet hA hnd hmem ht' ih hv_dk hv_foot hfeq hc
          | false =>
            have hstep : algDomGrowStep inDk u v q' st' =
                (q', { st' with steps := st'.steps + 1 }) := by
              rw [algDomGrowStep_def]
              simp only [hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hv_foot.trans h) hfeq)]
              exact ite_eq_right_iff.mpr (fun h ↦ absurd (hc.symm.trans h) Bool.false_ne_true)
            rw [hstep]; exact hstepsOnly

private lemma earColorInv_algDomGrow {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) :
    EarColorInv G (fun v ↦ decide (v ∈ Dk)) [] none (algDomGrow A Dk) := by
  have hset : {w : Fin n | decide (w ∈ Dk) = true} = (Dk : Set (Fin n)) := by ext w; simp
  exact earColorInv_trace hA ((List.nodup_finRange n).filter _)
    (fun x ↦ by simp [List.mem_filter]) (hset ▸ hDk_conn) (algDomGrow_trace hA Dk)

/-- `Dk` is contained in `(algDomGrow A Dk).dNext` whenever `G.induce Dk` is connected. -/
theorem algDomGrow_dk_subset_dNext {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) :
    Dk ⊆ (algDomGrow A Dk).dNext := fun z hz ↦
  (earColorInv_algDomGrow hA hDk_conn).dNext_dk z (by simp [hz])

/-- Every vertex in `(algDomGrow A Dk).dNext` either lies in `Dk` or was visited by BFS. -/
theorem algDomGrow_dNext_visited {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) {z : Fin n}
    (hz : z ∈ (algDomGrow A Dk).dNext) :
    z ∈ Dk ∨ ((algDomGrow A Dk).foot z).isSome := by
  simpa using (earColorInv_algDomGrow hA hDk_conn).dNext_visited z hz

/-- The induced subgraph on `(algDomGrow A Dk).dNext` is connected whenever `G.induce Dk` is
connected. -/
theorem algDomGrow_dNext_connected {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) :
    (G.induce ((algDomGrow A Dk).dNext : Set (Fin n))).Connected :=
  (earColorInv_algDomGrow hA hDk_conn).dNext_conn

/-- The partial ear-coloring map `(algDomGrow A Dk).earCol` is symmetric. -/
theorem algDomGrow_earCol_symm {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) (a b : Fin n) :
    (algDomGrow A Dk).earCol a b = (algDomGrow A Dk).earCol b a :=
  (earColorInv_algDomGrow hA hDk_conn).earCol_symm a b

/-- Every colored edge in `(algDomGrow A Dk).earCol` is an edge of `G` inside `dNext`. -/
theorem algDomGrow_earCol_adj_dNext {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) {a b : Fin n} {col : ℕ ⊕ ℕ}
    (h : (algDomGrow A Dk).earCol a b = some col) :
    G.Adj a b ∧ a ∈ (algDomGrow A Dk).dNext ∧ b ∈ (algDomGrow A Dk).dNext :=
  (earColorInv_algDomGrow hA hDk_conn).earCol_adj_dNext a b col h

/-- Any vertex with `parentEdgeColour` assigned belongs to `(algDomGrow A Dk).dNext`. -/
theorem algDomGrow_pec_dNext {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) {z : Fin n}
    (hz : ((algDomGrow A Dk).parentEdgeColour z).isSome) :
    z ∈ (algDomGrow A Dk).dNext :=
  (earColorInv_algDomGrow hA hDk_conn).pec_dNext z hz

/-- Every vertex `z ∈ (algDomGrow A Dk).dNext \ Dk` lies on an evenly colored `Dk`-ear `P`
inside `dNext` of length at least `2`, with `P.length = depth (P.getVert m) + 1 + depth
(P.getVert (m + 1))` at the meeting edge `m < P.length`. -/
theorem algDomGrow_ear_cover {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {Dk : Finset (Fin n)}
    (hDk_conn : (G.induce (Dk : Set (Fin n))).Connected) {z : Fin n}
    (hz : z ∈ (algDomGrow A Dk).dNext) (hzDk : z ∉ Dk) :
    ∃ (u v : Fin n) (P : G.Walk u v), IsDEar G (Dk : Set (Fin n)) P ∧ 2 ≤ P.length ∧
      (∀ x ∈ P.support, x ∈ (algDomGrow A Dk).dNext) ∧
      (∀ j < P.length, (algDomGrow A Dk).earCol (P.getVert j) (P.getVert (j + 1)) =
        some (evenEarColor P.length j)) ∧
      z ∈ P.support ∧
      ∃ m < P.length, P.length =
        (algDomGrow A Dk).depth (P.getVert m) + 1 +
          (algDomGrow A Dk).depth (P.getVert (m + 1)) := by
  have hset : {w : Fin n | decide (w ∈ Dk) = true} = (Dk : Set (Fin n)) := by ext w; simp
  obtain ⟨u, v, P, hP, hlen, hsub, hcol, hzP, m, hm, hmlen⟩ :=
    (earColorInv_algDomGrow hA hDk_conn).ear_cover z hz (by simp [hzDk])
  exact ⟨u, v, P, hset ▸ hP, hlen, hsub, hcol, hzP, m, hm, hmlen⟩

end EarColorInvariant

end Papers.arxiv_1011_0620

