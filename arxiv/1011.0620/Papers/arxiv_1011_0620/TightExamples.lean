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

public import Papers.arxiv_1011_0620.CycleChain
public import Papers.arxiv_1011_0620.UpperBounds

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tight Examples for Radius, Isometric Cycle Number, and Chordality

This module formalizes the bridgeless tightness construction $G_{r, \zeta}$ from Section 2 of
Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius*
(`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`), on top of
`Papers.arxiv_1011_0620.CycleChain` and `Papers.arxiv_1011_0620.UpperBounds`:

1. **Multi-copy fan graph $G_{r, \zeta}$ (`CycleChainFanVert`, `cycleChainFanGraph`)**:
   - Glues $m^r + 1$ copies of $H_{r, \zeta}$ at the common central vertex $u = x_r$
     (`CycleChainVert.spine (Fin.last r)`), where $m = \sum_{i=1}^r \min(2i + 1, \zeta)$.
2. **Exact parameters and pigeonhole tightness**:
   - `isBridgeless_cycleChainFanGraph`: $G_{r, \zeta}$ is bridgeless.
   - `rad_cycleChainFanGraph`: $\mathrm{rad}(G_{r, \zeta}) = r$.
   - `iso_cycleChainFanGraph` and `chordality_cycleChainFanGraph`:
     $\mathrm{iso}(G_{r, \zeta}) = \mathrm{chordality}(G_{r, \zeta}) = \zeta$.
   - `rainbowConnectionNumber_cycleChainFanGraph`: $\mathrm{rc}(G_{r, \zeta}) = m$ by combining
     the upper bound from `Papers.arxiv_1011_0620.UpperBounds` with a pigeonhole argument on the
     spine color tuples of the $m^r + 1$ branches.
   - Delivers the tightness halves of Theorem 4, Corollary 5, and
     Corollary 7 (`exists_tight_bridgeless_iso`, `exists_tight_bridgeless_rad`,
     `exists_tight_bridgeless_chordality`).
3. **Concrete witness**:
   - `cycleChainFanGraph_one_three_witness`: verifies `r = 1, \zeta = 3, rc = 3`.

## Main declarations

- `CycleChainFanVert`, `cycleChainFanProj`, `cycleChainFanGraph`, `cycleChainFanEmb`
- `isBridgeless_cycleChainFanGraph`, `rad_cycleChainFanGraph`, `iso_cycleChainFanGraph`,
  `chordality_cycleChainFanGraph`, `rainbowConnectionNumber_cycleChainFanGraph`
- `exists_tight_bridgeless_iso`, `exists_tight_bridgeless_rad`,
  `exists_tight_bridgeless_chordality`
- `cycleChainFanGraph_one_three_witness`

## Source correspondence

Corresponds to `main.tex` (Section 2):
- Theorem 4 (tightness half, Figure 1):
  `cycleChainFanGraph`, `rainbowConnectionNumber_cycleChainFanGraph`, and
  `exists_tight_bridgeless_iso`.
- Corollary 5 (tightness half): `exists_tight_bridgeless_rad`.
- Corollary 7 (tightness half): `exists_tight_bridgeless_chordality`.
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Multi-Copy Fan Graph $G_{r, \zeta}$ -/

section CycleChainFan

/-- The multi-copy fan graph $G_{r, \zeta}$ constructed in the tightness proof of
Theorem 4: `m^r + 1` copies of $H_{r, \zeta}$ identified at the common central
vertex $u = x_r$ (`CycleChainVert.spine (Fin.last r)`). Here `none` denotes the shared central
vertex `u`, and `some (j, x)` denotes a non-central vertex `x ≠ spine (Fin.last r)` in copy `j`.
-/
abbrev CycleChainFanVert (r ζ m : ℕ) : Type :=
  Option (Fin (m ^ r + 1) × {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)})

/-- Canonical projection from `CycleChainVert r ζ` into copy `j` of `CycleChainFanVert r ζ m`,
sending `spine (Fin.last r)` to `none` and every other vertex `x` to `some (j, ⟨x, hx⟩)`. -/
def cycleChainFanProj (r ζ m : ℕ) (j : Fin (m ^ r + 1)) (x : CycleChainVert r ζ) :
    CycleChainFanVert r ζ m :=
  if hx : x = .spine (Fin.last r) then none else some (j, ⟨x, hx⟩)

lemma cycleChainFanProj_center (r ζ m : ℕ) (j : Fin (m ^ r + 1)) :
    cycleChainFanProj r ζ m j (.spine (Fin.last r)) = none := by
  simp [cycleChainFanProj]

lemma cycleChainFanProj_of_ne {r ζ m : ℕ} (j : Fin (m ^ r + 1)) {x : CycleChainVert r ζ}
    (hx : x ≠ .spine (Fin.last r)) :
    cycleChainFanProj r ζ m j x = some (j, ⟨x, hx⟩) := by
  simp [cycleChainFanProj, hx]

lemma cycleChainFanProj_injective (r ζ m : ℕ) (j : Fin (m ^ r + 1)) :
    Function.Injective (cycleChainFanProj r ζ m j) := by
  intro a b h
  by_cases ha : a = .spine (Fin.last r) <;> by_cases hb : b = .spine (Fin.last r)
  · exact ha.trans hb.symm
  · rw [ha, cycleChainFanProj_center, cycleChainFanProj_of_ne j hb] at h; cases h
  · rw [hb, cycleChainFanProj_of_ne j ha, cycleChainFanProj_center] at h; cases h
  · rw [cycleChainFanProj_of_ne j ha, cycleChainFanProj_of_ne j hb] at h
    cases h; rfl

/-- Adjacency on the multi-copy fan $G_{r, \zeta}$: two vertices are adjacent iff they lie in the
same copy `j` (via `cycleChainFanProj`) and their preimages are adjacent in $H_{r, \zeta}$. -/
def cycleChainFanGraph (r ζ m : ℕ) : SimpleGraph (CycleChainFanVert r ζ m) where
  Adj a b := ∃ (j : Fin (m ^ r + 1)) (x y : CycleChainVert r ζ),
    cycleChainFanProj r ζ m j x = a ∧ cycleChainFanProj r ζ m j y = b ∧
      (cycleChainGraph r ζ).Adj x y
  symm := ⟨fun _ _ ⟨j, x, y, hx, hy, hadj⟩ ↦ ⟨j, y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨j, x, y, hx, hy, hadj⟩ ↦
    hadj.ne (@cycleChainFanProj_injective r ζ m j x y (hx.trans hy.symm))⟩

/-- Canonical embedding of copy `j` of $H_{r, \zeta}$ into $G_{r, \zeta}$. -/
def cycleChainFanEmb (r ζ m : ℕ) (j : Fin (m ^ r + 1)) :
    cycleChainGraph r ζ ↪g cycleChainFanGraph r ζ m where
  toFun := cycleChainFanProj r ζ m j
  inj' := cycleChainFanProj_injective r ζ m j
  map_rel_iff' {x y} := by
    refine ⟨?_, fun h ↦ ⟨j, x, y, rfl, rfl, h⟩⟩
    rintro ⟨j', x', y', hx', hy', hadj⟩
    change cycleChainFanProj r ζ m j' x' = cycleChainFanProj r ζ m j x at hx'
    change cycleChainFanProj r ζ m j' y' = cycleChainFanProj r ζ m j y at hy'
    by_cases hxc : x = .spine (Fin.last r) <;> by_cases hyc : y = .spine (Fin.last r)
    · rw [hxc, hyc]
      rw [hxc, cycleChainFanProj_center] at hx'
      rw [hyc, cycleChainFanProj_center] at hy'
      exact (hadj.ne (@cycleChainFanProj_injective r ζ m j' x' y' (hx'.trans hy'.symm))).elim
    · rw [hxc]
      rw [hxc, cycleChainFanProj_center] at hx'
      have hx'c : x' = .spine (Fin.last r) := by
        by_contra hne
        rw [cycleChainFanProj_of_ne j' hne] at hx'; cases hx'
      rw [cycleChainFanProj_of_ne j hyc] at hy'
      have hne' : y' ≠ .spine (Fin.last r) := fun h ↦ by
        rw [h, cycleChainFanProj_center] at hy'; cases hy'
      rw [cycleChainFanProj_of_ne j' hne'] at hy'
      cases hy'; rw [hx'c] at hadj; exact hadj
    · rw [hyc]
      rw [hyc, cycleChainFanProj_center] at hy'
      have hy'c : y' = .spine (Fin.last r) := by
        by_contra hne
        rw [cycleChainFanProj_of_ne j' hne] at hy'; cases hy'
      rw [cycleChainFanProj_of_ne j hxc] at hx'
      have hne' : x' ≠ .spine (Fin.last r) := fun h ↦ by
        rw [h, cycleChainFanProj_center] at hx'; cases hx'
      rw [cycleChainFanProj_of_ne j' hne'] at hx'
      cases hx'; rw [hy'c] at hadj; exact hadj
    · rw [cycleChainFanProj_of_ne j hxc] at hx'
      rw [cycleChainFanProj_of_ne j hyc] at hy'
      have hne₁ : x' ≠ .spine (Fin.last r) := fun h ↦ by
        rw [h, cycleChainFanProj_center] at hx'; cases hx'
      have hne₂ : y' ≠ .spine (Fin.last r) := fun h ↦ by
        rw [h, cycleChainFanProj_center] at hy'; cases hy'
      rw [cycleChainFanProj_of_ne j' hne₁] at hx'
      rw [cycleChainFanProj_of_ne j' hne₂] at hy'
      cases hx'; cases hy'; exact hadj

private lemma cycleChainFan_reach_none {r ζ m : ℕ} (hζ : 3 ≤ ζ) :
    ∀ x : CycleChainFanVert r ζ m, (cycleChainFanGraph r ζ m).Reachable none x := by
  intro x
  cases x with
  | none => exact Reachable.refl _
  | some jx =>
    rcases jx with ⟨j, ⟨v, hv⟩⟩
    obtain ⟨p⟩ := (cycleChainGraph_isBridgeless (r := r) hζ).connected (.spine (Fin.last r)) v
    have hp' := p.map (cycleChainFanEmb r ζ m j).toHom
    rw [← cycleChainFanProj_center r ζ m j, ← cycleChainFanProj_of_ne j hv]
    exact ⟨hp'⟩

/-- Every copy-fan graph $G_{r, \zeta}$ is bridgeless when `3 ≤ ζ`. -/
theorem isBridgeless_cycleChainFanGraph {r ζ m : ℕ} (hζ : 3 ≤ ζ) :
    IsBridgeless (cycleChainFanGraph r ζ m) := by
  have hconn : (cycleChainFanGraph r ζ m).Connected :=
    ⟨fun x y ↦ (cycleChainFan_reach_none hζ x).symm.trans (cycleChainFan_reach_none hζ y)⟩
  refine ⟨hconn, fun e hbr ↦ ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (cycleChainFanGraph r ζ m).Adj a b :=
      hbr.reachable_iff_adj.mp (hconn.preconnected a b)
    obtain ⟨j, x, y, rfl, rfl, hxy⟩ := hadj
    obtain ⟨c, hc, hmem⟩ := (cycleChainGraph_isBridgeless (r := r) hζ).exists_cycle_of_adj hxy
    let emb := cycleChainFanEmb r ζ m j
    have hc' : (c.map emb.toHom).IsCycle := hc.map emb.injective
    have hmem' : s(emb x, emb y) ∈ (c.map emb.toHom).edges := by
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(x, y), hmem, rfl⟩
    exact hbr.notMem_edges_of_isCycle hc' hmem'

private lemma cycleChainFan_not_adj_diff_copy {r ζ m : ℕ} {j₁ j₂ : Fin (m ^ r + 1)}
    (hj : j₁ ≠ j₂) (x₁ : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)})
    (x₂ : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}) :
    ¬ (cycleChainFanGraph r ζ m).Adj (some (j₁, x₁)) (some (j₂, x₂)) := by
  rintro ⟨j, a, b, ha, hb, _⟩
  by_cases hac : a = .spine (Fin.last r)
  · rw [hac, cycleChainFanProj_center] at ha; cases ha
  · by_cases hbc : b = .spine (Fin.last r)
    · rw [hbc, cycleChainFanProj_center] at hb; cases hb
    · rw [cycleChainFanProj_of_ne j hac] at ha
      rw [cycleChainFanProj_of_ne j hbc] at hb
      cases ha; cases hb; exact hj rfl

private lemma cycleChainFan_walk_cross_mem_none {r ζ m : ℕ} {j₁ j₂ : Fin (m ^ r + 1)}
    (hj : j₁ ≠ j₂) {x₁ : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}}
    {x₂ : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}}
    (p : (cycleChainFanGraph r ζ m).Walk (some (j₁, x₁)) (some (j₂, x₂))) :
    (none : CycleChainFanVert r ζ m) ∈ p.support := by
  suffices key : ∀ {a b : CycleChainFanVert r ζ m} (q : (cycleChainFanGraph r ζ m).Walk a b),
      (∃ x, a = some (j₁, x)) → (∀ x, b ≠ some (j₁, x)) →
      (none : CycleChainFanVert r ζ m) ∈ q.support from
    key p ⟨x₁, rfl⟩ fun x heq ↦ by cases heq; exact hj rfl
  intro a b q
  induction q with
  | nil => rintro ⟨x, rfl⟩ hne; exact (hne x rfl).elim
  | @cons a c b hac q ih =>
    rintro ⟨x, rfl⟩ hne
    rcases eq_or_ne c none with rfl | hcn
    · simp
    · obtain ⟨j', y, rfl⟩ : ∃ j' y, c = some (j', y) := by
        cases c with
        | none => exact (hcn rfl).elim
        | some jy => exact ⟨jy.1, jy.2, rfl⟩
      have hj' : j₁ = j' := by
        by_contra hne_j
        exact cycleChainFan_not_adj_diff_copy hne_j x y hac
      subst hj'
      exact List.mem_cons_of_mem _ (ih ⟨y, rfl⟩ hne)

private lemma cycleChainFan_walk_to_none_copy {r ζ m : ℕ} (j : Fin (m ^ r + 1)) :
    ∀ {a : CycleChainFanVert r ζ m} (w : (cycleChainFanGraph r ζ m).Walk a none),
      ∀ z : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}, a = some (j, z) →
      ∃ w₀ : (cycleChainGraph r ζ).Walk z.1 (.spine (Fin.last r)), w₀.length ≤ w.length := by
  suffices aux : ∀ {a b : CycleChainFanVert r ζ m} (w : (cycleChainFanGraph r ζ m).Walk a b),
      b = none → ∀ z : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}, a = some (j, z) →
      ∃ w₀ : (cycleChainGraph r ζ).Walk z.1 (.spine (Fin.last r)), w₀.length ≤ w.length from
    fun {a} w z hz ↦ aux w rfl z hz
  intro a b w
  induction w with
  | nil => intro hb z h; cases h ▸ hb
  | @cons a c b hac w ih =>
    intro hb z h
    subst h
    cases c with
    | none =>
      have hadj₀ : (cycleChainGraph r ζ).Adj z.1 (.spine (Fin.last r)) := by
        rw [← (cycleChainFanEmb r ζ m j).map_adj_iff]
        change (cycleChainFanGraph r ζ m).Adj (cycleChainFanProj r ζ m j z.1)
          (cycleChainFanProj r ζ m j (.spine (Fin.last r)))
        rw [cycleChainFanProj_of_ne j z.2, cycleChainFanProj_center]
        exact hac
      exact ⟨hadj₀.toWalk, by simp [Walk.length_cons]⟩
    | some jy =>
      rcases jy with ⟨j', y⟩
      have hj' : j = j' := by
        by_contra hne
        exact cycleChainFan_not_adj_diff_copy hne z y hac
      subst hj'
      have hadj₀ : (cycleChainGraph r ζ).Adj z.1 y.1 := by
        rw [← (cycleChainFanEmb r ζ m j).map_adj_iff]
        change (cycleChainFanGraph r ζ m).Adj (cycleChainFanProj r ζ m j z.1)
          (cycleChainFanProj r ζ m j y.1)
        rw [cycleChainFanProj_of_ne j z.2, cycleChainFanProj_of_ne j y.2]
        exact hac
      obtain ⟨w₀, hw₀⟩ := ih hb y rfl
      exact ⟨Walk.cons hadj₀ w₀, by rw [Walk.length_cons]; exact Nat.succ_le_succ hw₀⟩

private lemma cycleChainFan_walk_to_none_lift_edges {r ζ m : ℕ} (j : Fin (m ^ r + 1)) :
    ∀ {a : CycleChainFanVert r ζ m} (w : (cycleChainFanGraph r ζ m).Walk a none),
      ∀ z : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}, a = some (j, z) →
      ∃ w₀ : (cycleChainGraph r ζ).Walk z.1 (.spine (Fin.last r)),
        w₀.length ≤ w.length ∧
          ∀ e ∈ w₀.edges, Sym2.map (cycleChainFanEmb r ζ m j) e ∈ w.edges := by
  suffices aux : ∀ {a b : CycleChainFanVert r ζ m} (w : (cycleChainFanGraph r ζ m).Walk a b),
      b = none → ∀ z : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}, a = some (j, z) →
      ∃ w₀ : (cycleChainGraph r ζ).Walk z.1 (.spine (Fin.last r)),
        w₀.length ≤ w.length ∧
          ∀ e ∈ w₀.edges, Sym2.map (cycleChainFanEmb r ζ m j) e ∈ w.edges from
    fun {a} w z hz ↦ aux w rfl z hz
  intro a b w
  induction w with
  | nil => intro hb z h; cases h ▸ hb
  | @cons a c b hac w ih =>
    intro hb z h
    subst h
    cases c with
    | none =>
      have hadj₀ : (cycleChainGraph r ζ).Adj z.1 (.spine (Fin.last r)) := by
        rw [← (cycleChainFanEmb r ζ m j).map_adj_iff]
        change (cycleChainFanGraph r ζ m).Adj (cycleChainFanProj r ζ m j z.1)
          (cycleChainFanProj r ζ m j (.spine (Fin.last r)))
        rw [cycleChainFanProj_of_ne j z.2, cycleChainFanProj_center]
        exact hac
      refine ⟨hadj₀.toWalk, by simp [Walk.length_cons], fun e he ↦ ?_⟩
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      subst he
      rw [Walk.edges_cons, List.mem_cons]
      left
      change Sym2.map (cycleChainFanProj r ζ m j) s(z.1, .spine (Fin.last r)) =
        s(some (j, z), none)
      rw [Sym2.map_mk, cycleChainFanProj_of_ne j z.2, cycleChainFanProj_center]
    | some jy =>
      rcases jy with ⟨j', y⟩
      have hj' : j = j' := by
        by_contra hne
        exact cycleChainFan_not_adj_diff_copy hne z y hac
      subst hj'
      have hadj₀ : (cycleChainGraph r ζ).Adj z.1 y.1 := by
        rw [← (cycleChainFanEmb r ζ m j).map_adj_iff]
        change (cycleChainFanGraph r ζ m).Adj (cycleChainFanProj r ζ m j z.1)
          (cycleChainFanProj r ζ m j y.1)
        rw [cycleChainFanProj_of_ne j z.2, cycleChainFanProj_of_ne j y.2]
        exact hac
      obtain ⟨w₀, hw₀_len, hw₀_edg⟩ := ih hb y rfl
      refine ⟨Walk.cons hadj₀ w₀, by rw [Walk.length_cons]; exact Nat.succ_le_succ hw₀_len,
        fun e he ↦ ?_⟩
      rw [Walk.edges_cons, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · left
        change Sym2.map (cycleChainFanProj r ζ m j) s(z.1, y.1) = s(some (j, z), some (j, y))
        rw [Sym2.map_mk, cycleChainFanProj_of_ne j z.2, cycleChainFanProj_of_ne j y.2]
      · exact .inr (hw₀_edg e he)

private lemma cycleChainFan_edist_none_spine_zero {r ζ m : ℕ} (hζ : 3 ≤ ζ)
    (hζ_le : ζ ≤ 2 * r + 1) (j : Fin (m ^ r + 1))
    (hv0 : (CycleChainVert.spine 0 : CycleChainVert r ζ) ≠ .spine (Fin.last r)) :
    (cycleChainFanGraph r ζ m).edist none (some (j, ⟨.spine 0, hv0⟩)) = r := by
  refine le_antisymm ?_ ?_
  · rw [← cycleChainFanProj_of_ne j hv0, ← cycleChainFanProj_center r ζ m j]
    exact ((cycleChainFanEmb r ζ m j).toHom.edist_le (.spine (Fin.last r)) (.spine 0)).trans_eq
      (cycleChainGraph_edist_spine_zero_last hζ hζ_le)
  · rw [edist_eq_sInf, le_sInf_iff]
    rintro d ⟨p, rfl⟩
    obtain ⟨w₀, hw₀⟩ := cycleChainFan_walk_to_none_copy j p.reverse ⟨.spine 0, hv0⟩ rfl
    have hlow : (r : ℕ∞) ≤ (cycleChainGraph r ζ).edist (.spine 0) (.spine (Fin.last r)) := by
      rw [edist_comm, cycleChainGraph_edist_spine_zero_last hζ hζ_le]
    exact (hlow.trans w₀.edist_le).trans
      (Nat.cast_le.mpr (by simpa [Walk.length_reverse] using hw₀))

private lemma cycleChainFan_walk_cross_len_ge {r ζ m : ℕ} {j₁ j₂ : Fin (m ^ r + 1)}
    (hj : j₁ ≠ j₂) (x₁ : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)})
    (x₂ : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)})
    (p : (cycleChainFanGraph r ζ m).Walk (some (j₁, x₁)) (some (j₂, x₂))) :
    ∃ (p₁ : (cycleChainFanGraph r ζ m).Walk (some (j₁, x₁)) none)
      (p₂ : (cycleChainFanGraph r ζ m).Walk none (some (j₂, x₂))),
      p₁.length + p₂.length = p.length := by
  have hmem := cycleChainFan_walk_cross_mem_none hj p
  exact ⟨p.takeUntil none hmem, p.dropUntil none hmem,
    by rw [← Walk.length_append, Walk.take_spec]⟩

/-- Exact radius `(cycleChainFanGraph r ζ m).radius.toNat = r` of the copy-fan graph
$G_{r, \zeta}$ (`1 ≤ r`, `3 ≤ ζ ≤ 2 * r + 1`, `1 ≤ m`). -/
theorem rad_cycleChainFanGraph {r ζ m : ℕ} (hr : 1 ≤ r) (hζ : 3 ≤ ζ) (hζ_le : ζ ≤ 2 * r + 1)
    (hm : 1 ≤ m) :
    (cycleChainFanGraph r ζ m).radius.toNat = r := by
  have hv0 : (CycleChainVert.spine 0 : CycleChainVert r ζ) ≠ .spine (Fin.last r) := by
    intro h
    have := congrArg Fin.val (CycleChainVert.spine.inj h)
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have hecc_none : (cycleChainFanGraph r ζ m).eccent none = r := by
    refine le_antisymm ?_ ?_
    · rw [eccent_le_iff]
      intro v
      cases v with
      | none => simp
      | some jx =>
        rcases jx with ⟨j, ⟨x, hx⟩⟩
        rw [← cycleChainFanProj_of_ne j hx, ← cycleChainFanProj_center r ζ m j]
        calc (cycleChainFanGraph r ζ m).edist
              (cycleChainFanEmb r ζ m j (.spine (Fin.last r))) (cycleChainFanEmb r ζ m j x)
            ≤ (cycleChainGraph r ζ).edist (.spine (Fin.last r)) x :=
              (cycleChainFanEmb r ζ m j).toHom.edist_le _ _
          _ ≤ (cycleChainGraph r ζ).eccent (.spine (Fin.last r)) := edist_le_eccent
          _ ≤ r := cycleChainGraph_eccent_center_le hζ hζ_le
    · let j₀ : Fin (m ^ r + 1) := ⟨0, Nat.succ_pos _⟩
      exact (cycleChainFan_edist_none_spine_zero hζ hζ_le j₀ hv0).symm.trans_le edist_le_eccent
  have hconn := (isBridgeless_cycleChainFanGraph (r := r) (m := m) hζ).connected
  have hle : (cycleChainFanGraph r ζ m).radius.toNat ≤ r := by
    have hrad : (cycleChainFanGraph r ζ m).radius ≤ (r : ℕ∞) := iInf_le_of_le none hecc_none.le
    rw [← hconn.coe_toNat_radius, Nat.cast_le] at hrad
    exact hrad
  refine le_antisymm hle ?_
  obtain ⟨u, hu_ctr, _⟩ := hconn.exists_mem_center_toNat_eccent_eq
  have hu : (cycleChainFanGraph r ζ m).eccent u =
      ((cycleChainFanGraph r ζ m).radius.toNat : ℕ∞) := by
    change (cycleChainFanGraph r ζ m).eccent u = (cycleChainFanGraph r ζ m).radius at hu_ctr
    rw [hu_ctr, hconn.coe_toNat_radius]
  have hge_r : (r : ℕ∞) ≤ (cycleChainFanGraph r ζ m).eccent u := by
    cases u with
    | none => exact hecc_none.ge
    | some jz =>
      rcases jz with ⟨j, z⟩
      have hcard : 2 ≤ m ^ r + 1 := Nat.succ_le_succ (Nat.one_le_pow _ _ hm)
      obtain ⟨j', hj'⟩ : ∃ j' : Fin (m ^ r + 1), j ≠ j' := by
        let f : Fin (m ^ r + 1) := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        refine ⟨f, fun heq ↦ ?_⟩
        by_cases hj0 : j.1 = 0
        · have := congrArg Fin.val heq; simp [f, hj0] at this
        · have := congrArg Fin.val heq; simp [f, hj0] at this
      have hdist : (r : ℕ∞) ≤ (cycleChainFanGraph r ζ m).edist
          (some (j, z)) (some (j', ⟨.spine 0, hv0⟩)) := by
        rw [edist_eq_sInf, le_sInf_iff]
        rintro d ⟨p, rfl⟩
        obtain ⟨_, p₂, hp⟩ := cycleChainFan_walk_cross_len_ge hj' z ⟨.spine 0, hv0⟩ p
        have hp2_ge := (cycleChainFan_edist_none_spine_zero (m := m) hζ hζ_le j' hv0).symm.le.trans
          p₂.edist_le
        rw [Nat.cast_le] at hp2_ge ⊢
        omega
      exact hdist.trans edist_le_eccent
  rw [hu, Nat.cast_le] at hge_r
  exact hge_r

end CycleChainFan

/-! ### 2. Isometric Cycle Number, Chordality, and Tight Lower Bound -/

section CycleChainFanTightness

private lemma cycleChainFan_edist_emb {r ζ m : ℕ}
    (j : Fin (m ^ r + 1)) (a b : CycleChainVert r ζ) :
    (cycleChainFanGraph r ζ m).edist (cycleChainFanEmb r ζ m j a) (cycleChainFanEmb r ζ m j b) =
      (cycleChainGraph r ζ).edist a b := by
  refine le_antisymm ((cycleChainFanEmb r ζ m j).toHom.edist_le a b) ?_
  conv_rhs => rw [edist_eq_sInf]
  rw [le_sInf_iff]
  rintro d ⟨p, rfl⟩
  have liftWalk : ∀ {x y : CycleChainVert r ζ}
      (q : (cycleChainFanGraph r ζ m).Walk
        (cycleChainFanProj r ζ m j x) (cycleChainFanProj r ζ m j y)),
      ∃ q₀ : (cycleChainGraph r ζ).Walk x y, q₀.length ≤ q.length := by
    intro x y q
    let ret : CycleChainFanVert r ζ m → CycleChainVert r ζ
      | none => .spine (Fin.last r)
      | some (j', z) => if j' = j then z.1 else .spine (Fin.last r)
    have hret_proj : ∀ v : CycleChainVert r ζ, ret (cycleChainFanProj r ζ m j v) = v := by
      intro v
      by_cases hv : v = .spine (Fin.last r)
      · rw [hv, cycleChainFanProj_center]
      · rw [cycleChainFanProj_of_ne j hv]; simp [ret]
    have hadj_ret : ∀ {u v : CycleChainFanVert r ζ m},
        (cycleChainFanGraph r ζ m).Adj u v →
        ret u = ret v ∨ (cycleChainGraph r ζ).Adj (ret u) (ret v) := by
      rintro u v ⟨j', a', b', rfl, rfl, hab'⟩
      by_cases hj' : j' = j
      · subst hj'
        by_cases ha : a' = .spine (Fin.last r) <;> by_cases hb : b' = .spine (Fin.last r)
        · rw [ha, hb]; exact .inl rfl
        · right; rw [hret_proj, hret_proj]; exact hab'
        · right; rw [hret_proj, hret_proj]; exact hab'
        · right; rw [hret_proj, hret_proj]; exact hab'
      · left
        have ha_ret : ret (cycleChainFanProj r ζ m j' a') = .spine (Fin.last r) := by
          by_cases ha : a' = .spine (Fin.last r)
          · rw [ha, cycleChainFanProj_center]
          · rw [cycleChainFanProj_of_ne j' ha]; simp [ret, hj']
        have hb_ret : ret (cycleChainFanProj r ζ m j' b') = .spine (Fin.last r) := by
          by_cases hb : b' = .spine (Fin.last r)
          · rw [hb, cycleChainFanProj_center]
          · rw [cycleChainFanProj_of_ne j' hb]; simp [ret, hj']
        exact ha_ret.trans hb_ret.symm
    suffices aux : ∀ {u v : CycleChainFanVert r ζ m} (w : (cycleChainFanGraph r ζ m).Walk u v),
        ∃ w₀ : (cycleChainGraph r ζ).Walk (ret u) (ret v), w₀.length ≤ w.length from by
      obtain ⟨w₀, hw₀⟩ := aux q
      exact ⟨w₀.copy (hret_proj x) (hret_proj y), by simpa using hw₀⟩
    intro u v w
    induction w with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | cons hadj _ ih =>
      obtain ⟨w₀, hw₀⟩ := ih
      rcases hadj_ret hadj with heq | hadj'
      · exact ⟨w₀.copy heq.symm rfl, by rw [Walk.length_copy, Walk.length_cons]; omega⟩
      · exact ⟨Walk.cons hadj' w₀, by rw [Walk.length_cons, Walk.length_cons]; omega⟩
  obtain ⟨q₀, hq₀⟩ := liftWalk p
  exact q₀.edist_le.trans (Nat.cast_le.mpr hq₀)

private lemma cycleChainFan_chordless_cycle_length_le {r ζ m : ℕ} (hζ : 3 ≤ ζ)
    {u : CycleChainFanVert r ζ m} (c : (cycleChainFanGraph r ζ m).Walk u u)
    (hc : c.IsCycle) (hcl : c.IsChordless) : c.length ≤ ζ := by
  have hcopy_of_vert : ∀ z ∈ c.support, z ≠ none →
      ∃ (j : Fin (m ^ r + 1)) (v : {x : CycleChainVert r ζ // x ≠ .spine (Fin.last r)}),
        z = some (j, v) := by
    intro z _ hzn
    cases z with
    | none => exact (hzn rfl).elim
    | some jv => exact ⟨jv.1, jv.2, rfl⟩
  have h3 := hc.three_le_length
  have hex_nonnone : ∃ z ∈ c.support, z ≠ (none : CycleChainFanVert r ζ m) := by
    by_contra! hall
    have h0 : c.getVert 0 = none := by
      rw [Walk.getVert_zero]
      exact hall _ c.start_mem_support
    have h1 : c.getVert 1 = none := hall _ (c.getVert_mem_support 1)
    have hadj : (cycleChainFanGraph r ζ m).Adj (c.getVert 0) (c.getVert 1) :=
      c.adj_getVert_succ (by omega : 0 < c.length)
    rw [h0, h1] at hadj
    exact hadj.ne rfl
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hex_nonnone
  obtain ⟨j, v₀, rfl⟩ := hcopy_of_vert z₀ hz₀_mem hz₀_ne
  let c' := c.rotate (some (j, v₀)) hz₀_mem
  have hc' : c'.IsCycle := hc.rotate hz₀_mem
  have hlen' : c'.length = c.length := c.length_rotate (some (j, v₀)) hz₀_mem
  have hcl' : c'.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges] at hcl ⊢
    intro x y hx hy hadj
    rw [Walk.mem_support_rotate_iff] at hx hy
    exact (c.rotate_edges (some (j, v₀)) hz₀_mem).perm.mem_iff.mpr (hcl hx hy hadj)
  have hsingle_copy : ∀ z ∈ c'.support, z = none ∨ ∃ v, z = some (j, v) := by
    intro z hz
    rcases eq_or_ne z none with rfl | hzn
    · exact .inl rfl
    · right
      obtain ⟨j', v, rfl⟩ := hcopy_of_vert z (by
        rw [← c.mem_support_rotate_iff (some (j, v₀)) hz₀_mem]; exact hz) hzn
      by_cases hj' : j' = j
      · subst hj'; exact ⟨v, rfl⟩
      · exfalso
        let p₁ := c'.takeUntil (some (j', v)) hz
        let p₂ := c'.dropUntil (some (j', v)) hz
        have hm1 : (none : CycleChainFanVert r ζ m) ∈ p₁.support :=
          cycleChainFan_walk_cross_mem_none (Ne.symm hj') p₁
        have hm2 : (none : CycleChainFanVert r ζ m) ∈ p₂.support :=
          cycleChainFan_walk_cross_mem_none hj' p₂
        have hsub : p₁.support ++ p₂.support.tail = c'.support := by
          have := congrArg Walk.support (c'.take_spec hz)
          rwa [Walk.support_append] at this
        have hne_start : (none : CycleChainFanVert r ζ m) ≠ some (j, v₀) := by simp
        have hne_mid : (none : CycleChainFanVert r ζ m) ≠ some (j', v) := by simp
        have ht1 : (none : CycleChainFanVert r ζ m) ∈ p₁.support.tail := by
          cases hsp : p₁.support with
          | nil => simp [hsp] at hm1
          | cons a l =>
            have ha : a = some (j, v₀) := by simpa [hsp] using p₁.head_support
            rw [hsp, List.mem_cons] at hm1
            exact hm1.resolve_left fun h ↦ hne_start (h.trans ha)
        have ht2 : (none : CycleChainFanVert r ζ m) ∈ p₂.support.tail := by
          cases hsp : p₂.support with
          | nil => simp [hsp] at hm2
          | cons a l =>
            have ha : a = some (j', v) := by simpa [hsp] using p₂.head_support
            rw [hsp, List.mem_cons] at hm2
            exact hm2.resolve_left fun h ↦ hne_mid (h.trans ha)
        have htail_eq : c'.support.tail = p₁.support.tail ++ p₂.support.tail := by
          cases hsp : p₁.support with
          | nil => exact absurd hsp (Walk.support_ne_nil p₁)
          | cons a l =>
            have : (p₁.support ++ p₂.support.tail).tail = l ++ p₂.support.tail := by simp [hsp]
            rw [hsub] at this
            simpa [hsp] using this
        have hnd := hc'.support_nodup
        rw [htail_eq, List.nodup_append] at hnd
        exact hnd.2.2 none ht1 none ht2 rfl
  let ret : CycleChainFanVert r ζ m → CycleChainVert r ζ
    | none => .spine (Fin.last r)
    | some (j', z) => if j' = j then z.1 else .spine (Fin.last r)
  have hmap_proj : ∀ {x : CycleChainFanVert r ζ m},
      (x = none ∨ ∃ v, x = some (j, v)) → cycleChainFanProj r ζ m j (ret x) = x := by
    rintro x (rfl | ⟨v, rfl⟩)
    · exact cycleChainFanProj_center r ζ m j
    · simp only [ret, ↓reduceIte, cycleChainFanProj_of_ne j v.2]
  have hret_adj : ∀ {x y : CycleChainFanVert r ζ m},
      (x = none ∨ ∃ v, x = some (j, v)) → (y = none ∨ ∃ v, y = some (j, v)) →
      (cycleChainFanGraph r ζ m).Adj x y → (cycleChainGraph r ζ).Adj (ret x) (ret y) := by
    intro x y hx hy hadj
    rw [← (cycleChainFanEmb r ζ m j).map_adj_iff]
    change (cycleChainFanGraph r ζ m).Adj
      (cycleChainFanProj r ζ m j (ret x)) (cycleChainFanProj r ζ m j (ret y))
    rwa [hmap_proj hx, hmap_proj hy]
  have hlift : ∀ {a b : CycleChainFanVert r ζ m} (w : (cycleChainFanGraph r ζ m).Walk a b),
      (∀ z ∈ w.support, z = none ∨ ∃ v, z = some (j, v)) →
      ∃ w₀ : (cycleChainGraph r ζ).Walk (ret a) (ret b),
        w₀.length = w.length ∧
          w₀.support.map (cycleChainFanProj r ζ m j) = w.support ∧
          w₀.edges.map (Sym2.map (cycleChainFanProj r ζ m j)) = w.edges := by
    intro a b w hw
    induction w with
    | nil =>
      refine ⟨Walk.nil, rfl, ?_, rfl⟩
      simp [hmap_proj (hw _ (Walk.start_mem_support _))]
    | @cons a c b hac q ih =>
      have ha : a = none ∨ ∃ v, a = some (j, v) := hw a (Walk.start_mem_support _)
      have hc_mem : c = none ∨ ∃ v, c = some (j, v) :=
        hw c (List.mem_cons_of_mem _ q.start_mem_support)
      obtain ⟨q₀, hlen, hsup, hedg⟩ := ih fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
      refine ⟨Walk.cons (hret_adj ha hc_mem hac) q₀, by simp [hlen], ?_, ?_⟩
      · simp [Walk.support_cons, hsup, hmap_proj ha]
      · simp only [Walk.edges_cons, hedg, List.map_cons, Sym2.map_mk, hmap_proj ha,
          hmap_proj hc_mem]
  obtain ⟨c₀, hc₀_len, hc₀_sup, hc₀_edg⟩ := hlift c' hsingle_copy
  have hc₀ : c₀.IsCycle := by
    have hinj := cycleChainFanProj_injective r ζ m j
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [← List.nodup_map_iff (Sym2.map.injective hinj), hc₀_edg]
      exact hc'.isTrail.edges_nodup
    · intro hnil
      have : c'.length = 0 := by rw [← hc₀_len, hnil, Walk.length_nil]
      have : 3 ≤ c'.length := hc'.three_le_length
      omega
    · rw [← List.nodup_map_iff hinj, List.map_tail, hc₀_sup]
      exact hc'.support_nodup
  have hcl₀ : c₀.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges] at hcl' ⊢
    intro x y hx hy hadj
    have hx' : cycleChainFanProj r ζ m j x ∈ c'.support := by
      rw [← hc₀_sup]; exact List.mem_map_of_mem hx
    have hy' : cycleChainFanProj r ζ m j y ∈ c'.support := by
      rw [← hc₀_sup]; exact List.mem_map_of_mem hy
    have hadj' : (cycleChainFanGraph r ζ m).Adj
        (cycleChainFanProj r ζ m j x) (cycleChainFanProj r ζ m j y) :=
      (cycleChainFanEmb r ζ m j).map_adj_iff.mpr hadj
    have hmem' := hcl' hx' hy' hadj'
    rw [← hc₀_edg, List.mem_map] at hmem'
    obtain ⟨f, hf, hfeq⟩ := hmem'
    have hinj := Sym2.map.injective (cycleChainFanProj_injective r ζ m j)
    exact (hinj (hfeq.trans (Sym2.map_mk _ x y).symm)) ▸ hf
  have hle := cycleChainGraph_cycle_length_le hζ c₀ hc₀ hcl₀
  omega

private lemma cycleChainFan_emb_toSubgraph_isIsometric {r ζ m : ℕ} (j : Fin (m ^ r + 1))
    {u₀ : CycleChainVert r ζ} {c₀ : (cycleChainGraph r ζ).Walk u₀ u₀}
    (hiso₀ : c₀.toSubgraph.IsIsometric) :
    (c₀.map (cycleChainFanEmb r ζ m j).toHom).toSubgraph.IsIsometric := by
  classical
  let emb := cycleChainFanEmb r ζ m j
  let c := c₀.map emb.toHom
  have hpre : ∀ y : c.toSubgraph.verts, ∃ x : CycleChainVert r ζ, x ∈ c₀.support ∧ emb x = y.1 := by
    intro y
    have hy := c.mem_verts_toSubgraph.mp y.2
    rw [Walk.support_map, List.mem_map] at hy
    exact hy
  let invF : c.toSubgraph.verts → c₀.toSubgraph.verts := fun y ↦
    ⟨Classical.choose (hpre y), c₀.mem_verts_toSubgraph.mpr (Classical.choose_spec (hpre y)).1⟩
  let φ : c₀.toSubgraph.coe ≃g c.toSubgraph.coe :=
    { toFun x := ⟨emb x.1, c.mem_verts_toSubgraph.mpr (by
        simp only [c, Walk.support_map, List.mem_map]
        exact ⟨x.1, c₀.mem_verts_toSubgraph.mp x.2, rfl⟩)⟩
      invFun := invF
      left_inv x := by
        let y : c.toSubgraph.verts := ⟨emb x.1, c.mem_verts_toSubgraph.mpr (by
          simp only [c, Walk.support_map, List.mem_map]
          exact ⟨x.1, c₀.mem_verts_toSubgraph.mp x.2, rfl⟩)⟩
        exact Subtype.ext (emb.injective (Classical.choose_spec (hpre y)).2)
      right_inv y := Subtype.ext (Classical.choose_spec (hpre y)).2
      map_rel_iff' := by
        intro x y
        change c.toSubgraph.Adj (emb x.1) (emb y.1) ↔ c₀.toSubgraph.Adj x.1 y.1
        rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.adj_toSubgraph_iff_mem_edges,
          Walk.edges_map, List.mem_map]
        refine ⟨fun ⟨f, hf, hfeq⟩ ↦ ?_, fun h ↦ ⟨s(x.1, y.1), h, rfl⟩⟩
        have hinj := Sym2.map.injective emb.injective
        exact (hinj (hfeq.trans (Sym2.map_mk emb.toHom x.1 y.1).symm)) ▸ hf }
  rw [Subgraph.isIsometric_iff]
  intro a b
  calc c.toSubgraph.coe.edist a b
      = c₀.toSubgraph.coe.edist (φ.symm a) (φ.symm b) := (φ.symm.edist_eq a b).symm
    _ = (cycleChainGraph r ζ).edist (φ.symm a).1 (φ.symm b).1 := hiso₀.edist_eq _ _
    _ = (cycleChainFanGraph r ζ m).edist (emb (φ.symm a).1) (emb (φ.symm b).1) :=
        (cycleChainFan_edist_emb j _ _).symm
    _ = (cycleChainFanGraph r ζ m).edist a.1 b.1 := by
        have ha : emb (φ.symm a).1 = a.1 := congrArg Subtype.val (φ.apply_symm_apply a)
        have hb : emb (φ.symm b).1 = b.1 := congrArg Subtype.val (φ.apply_symm_apply b)
        rw [ha, hb]

/-- Exact isometric cycle number `iso = ζ` of $G_{r, \zeta}$
(`1 ≤ r`, `3 ≤ ζ ≤ 2 * r + 1`). -/
theorem iso_cycleChainFanGraph {r ζ m : ℕ} (hr : 1 ≤ r) (hζ : 3 ≤ ζ) (hζ_le : ζ ≤ 2 * r + 1) :
    iso (cycleChainFanGraph r ζ m) = ζ := by
  refine le_antisymm ?_ ?_
  · rw [iso_def]
    refine csSup_le ?_ ?_
    · obtain ⟨u₀, c₀, hc₀, hiso₀, _⟩ :=
        cycleChainGraph_exists_isometric_cycle hr hζ hζ_le
      let j₀ : Fin (m ^ r + 1) := ⟨0, Nat.succ_pos _⟩
      let emb := cycleChainFanEmb r ζ m j₀
      exact ⟨(c₀.map emb.toHom).length, emb u₀, c₀.map emb.toHom, hc₀.map emb.injective,
        cycleChainFan_emb_toSubgraph_isIsometric j₀ hiso₀, rfl⟩
    · rintro k ⟨u, c, hc, hiso, rfl⟩
      exact cycleChainFan_chordless_cycle_length_le hζ c hc
        (isChordless_of_isIsometric hiso)
  · obtain ⟨u₀, c₀, hc₀, hiso₀, hlen₀⟩ := cycleChainGraph_exists_isometric_cycle hr hζ hζ_le
    let j₀ : Fin (m ^ r + 1) := ⟨0, Nat.succ_pos _⟩
    let emb := cycleChainFanEmb r ζ m j₀
    let c := c₀.map emb.toHom
    have hc : c.IsCycle := hc₀.map emb.injective
    have hiso : c.toSubgraph.IsIsometric :=
      cycleChainFan_emb_toSubgraph_isIsometric j₀ hiso₀
    calc ζ = c₀.length := hlen₀.symm
      _ = c.length := (Walk.length_map _ _).symm
      _ ≤ iso (cycleChainFanGraph r ζ m) := cycle_length_le_iso hc hiso

/-- Exact chordality `chordality = ζ` of $G_{r, \zeta}$ (`1 ≤ r`, `3 ≤ ζ ≤ 2 * r + 1`). -/
theorem chordality_cycleChainFanGraph {r ζ m : ℕ} (hr : 1 ≤ r) (hζ : 3 ≤ ζ)
    (hζ_le : ζ ≤ 2 * r + 1) :
    chordality (cycleChainFanGraph r ζ m) = ζ := by
  refine le_antisymm ?_ ?_
  · rw [chordality_def]
    refine csSup_le ?_ ?_
    · obtain ⟨u₀, c₀, hc₀, hiso₀, _⟩ := cycleChainGraph_exists_isometric_cycle hr hζ hζ_le
      let j₀ : Fin (m ^ r + 1) := ⟨0, Nat.succ_pos _⟩
      let emb := cycleChainFanEmb r ζ m j₀
      refine ⟨_, emb u₀, c₀.map emb.toHom, hc₀.map emb.injective, ?_, rfl⟩
      rw [Walk.isChordless_iff_forall_mem_edges]
      intro x y hx hy hadj
      rw [Walk.support_map, List.mem_map] at hx hy
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      have hcl₀ := isChordless_of_isIsometric hiso₀
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(x₀, y₀), hcl₀.mem_edges hx₀ hy₀ (emb.map_adj_iff.mp hadj), rfl⟩
    · rintro k ⟨u, c, hc, hcl, rfl⟩
      exact cycleChainFan_chordless_cycle_length_le hζ c hc hcl
  · have hle := iso_le_chordality (cycleChainFanGraph r ζ m)
    rwa [iso_cycleChainFanGraph hr hζ hζ_le] at hle

/-- Exact rainbow connection number `rc = ∑ i ∈ Icc 1 r, min (2 * i + 1) ζ` of $G_{r, \zeta}$. -/
theorem rainbowConnectionNumber_cycleChainFanGraph {r ζ : ℕ} (hr : 1 ≤ r) (hζ : 3 ≤ ζ)
    (hζ_le : ζ ≤ 2 * r + 1) :
    let m := ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) ζ
    (cycleChainFanGraph r ζ m).rainbowConnectionNumber = m := by
  intro m
  have hm_pos : 1 ≤ m := by
    have hmem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    have hterm : min (2 * 1 + 1) ζ ≤ m :=
      Finset.single_le_sum (f := fun i ↦ min (2 * i + 1) ζ) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  have hbr := isBridgeless_cycleChainFanGraph (r := r) (m := m) hζ
  have hrad : (cycleChainFanGraph r ζ m).radius.toNat = r :=
    rad_cycleChainFanGraph hr hζ hζ_le hm_pos
  have hiso : iso (cycleChainFanGraph r ζ m) = ζ :=
    iso_cycleChainFanGraph hr hζ hζ_le
  refine le_antisymm ?_ ?_
  · have hub := hbr.rainbowConnectionNumber_le_sum_min_iso
    rwa [hrad, hiso] at hub
  · rw [le_rainbowConnectionNumber_iff]
    intro k hk
    obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp hk
    have hv0 : (CycleChainVert.spine 0 : CycleChainVert r ζ) ≠ .spine (Fin.last r) := by
      intro h; have := congrArg Fin.val (CycleChainVert.spine.inj h)
      simp only [Fin.val_zero, Fin.val_last] at this; omega
    let spineCol : Fin (m ^ r + 1) → Fin r → Fin k := fun j i ↦
      c ⟨s(cycleChainFanEmb r ζ m j (.spine i.castSucc), cycleChainFanEmb r ζ m j (.spine i.succ)),
        (cycleChainFanEmb r ζ m j).map_adj_iff.mpr (cycleChainGraph_spine_adj r ζ i)⟩
    have hcard_lt : Fintype.card (Fin r → Fin k) < Fintype.card (Fin (m ^ r + 1)) ∨ m ≤ k := by
      rcases lt_or_ge k m with hkm | hmk
      · left
        simp only [Fintype.card_fun, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Nat.pow_le_pow_left hkm.le r)
      · exact .inr hmk
    rcases hcard_lt with hlt | hmk
    · obtain ⟨p, q, hpq_ne, hcol_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt spineCol hlt
      let vp : CycleChainFanVert r ζ m := cycleChainFanEmb r ζ m p (.spine 0)
      let vq : CycleChainFanVert r ζ m := cycleChainFanEmb r ζ m q (.spine 0)
      have hvp_eq : vp = some (p, ⟨.spine 0, hv0⟩) := cycleChainFanProj_of_ne p hv0
      have hvq_eq : vq = some (q, ⟨.spine 0, hv0⟩) := cycleChainFanProj_of_ne q hv0
      have hvpq : vp ≠ vq := by rw [hvp_eq, hvq_eq]; intro h; cases h; exact hpq_ne rfl
      obtain ⟨R, hR⟩ := isRainbowConnectedColoring_iff.mp hc hvpq
      have hnone_mem : (none : CycleChainFanVert r ζ m) ∈ R.support := by
        have hmem := cycleChainFan_walk_cross_mem_none hpq_ne (R.copy hvp_eq hvq_eq)
        simpa using hmem
      let R₁ := R.takeUntil none hnone_mem
      let R₂ := R.dropUntil none hnone_mem
      have hR_app : (R₁.append R₂).IsRainbow c := by
        rwa [R.take_spec hnone_mem]
      have hdisj_col : (R₁.edgeList.map (c ·)).Disjoint (R₂.edgeList.map (c ·)) :=
        ((Walk.isRainbow_append R₁ R₂ c).mp hR_app).2.2
      obtain ⟨W₁, _, hW₁_edg⟩ :=
        cycleChainFan_walk_to_none_lift_edges p (R₁.copy hvp_eq rfl) ⟨.spine 0, hv0⟩ rfl
      obtain ⟨W₂, _, hW₂_edg⟩ :=
        cycleChainFan_walk_to_none_lift_edges q (R₂.reverse.copy (by simp [hvq_eq]) rfl)
          ⟨.spine 0, hv0⟩ rfl
      have hW₁_mem : ∀ e ∈ W₁.edges,
          Sym2.map (cycleChainFanEmb r ζ m p) e ∈ R₁.edges := fun e he ↦ by
        simpa [Walk.edges_copy] using hW₁_edg e he
      have hW₂_mem : ∀ e ∈ W₂.edges,
          Sym2.map (cycleChainFanEmb r ζ m q) e ∈ R₂.edges := fun e he ↦ by
        have h := hW₂_edg e he
        simpa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] using h
      have hemb_copy_eq : ∀ {j₁ j₂ : Fin (m ^ r + 1)} {x₁ y₁ x₂ y₂ : CycleChainVert r ζ},
          x₁ ≠ y₁ →
          Sym2.map (cycleChainFanEmb r ζ m j₁) s(x₁, y₁) =
            Sym2.map (cycleChainFanEmb r ζ m j₂) s(x₂, y₂) → j₁ = j₂ := by
        intro j₁ j₂ x₁ y₁ x₂ y₂ hne heq
        have hmem_of : ∀ {z : CycleChainVert r ζ} (hz : z ≠ .spine (Fin.last r)),
            some (j₁, ⟨z, hz⟩) ∈ Sym2.map (cycleChainFanEmb r ζ m j₂) s(x₂, y₂) → j₁ = j₂ := by
          intro z hz hm
          rw [Sym2.map_mk, Sym2.mem_iff] at hm
          rcases hm with hxz | hyz
          · by_cases hx : x₂ = .spine (Fin.last r)
            · change some (j₁, ⟨z, hz⟩) = cycleChainFanProj r ζ m j₂ x₂ at hxz
              rw [hx, cycleChainFanProj_center] at hxz; cases hxz
            · change some (j₁, ⟨z, hz⟩) = cycleChainFanProj r ζ m j₂ x₂ at hxz
              rw [cycleChainFanProj_of_ne j₂ hx] at hxz; cases hxz; rfl
          · by_cases hy : y₂ = .spine (Fin.last r)
            · change some (j₁, ⟨z, hz⟩) = cycleChainFanProj r ζ m j₂ y₂ at hyz
              rw [hy, cycleChainFanProj_center] at hyz; cases hyz
            · change some (j₁, ⟨z, hz⟩) = cycleChainFanProj r ζ m j₂ y₂ at hyz
              rw [cycleChainFanProj_of_ne j₂ hy] at hyz; cases hyz; rfl
        by_cases hx₁ : x₁ = .spine (Fin.last r)
        · have hy₁ : y₁ ≠ .spine (Fin.last r) := fun hy ↦ hne (hx₁.trans hy.symm)
          refine hmem_of hy₁ ?_
          rw [← heq, Sym2.map_mk, Sym2.mem_iff]
          right
          change some (j₁, ⟨y₁, hy₁⟩) = cycleChainFanProj r ζ m j₁ y₁
          exact (cycleChainFanProj_of_ne j₁ hy₁).symm
        · refine hmem_of hx₁ ?_
          rw [← heq, Sym2.map_mk, Sym2.mem_iff]
          left
          change some (j₁, ⟨x₁, hx₁⟩) = cycleChainFanProj r ζ m j₁ x₁
          exact (cycleChainFanProj_of_ne j₁ hx₁).symm
      have hdet_contains : ∀ (i : Fin r) {t : ℕ} (ht : t < cycleDetourLen ζ i.1),
          ∃ u, u ∈ s(cycleChainBlockVert hζ i t, cycleChainBlockVert hζ i (t + 1)) ∧
            ∃ d, u = .detour i d := by
        intro i t ht
        have h2 := two_le_cycleDetourLen hζ i.1
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · refine ⟨cycleChainBlockVert hζ i 1, Sym2.mem_mk_right _ _, ⟨0, by omega⟩, ?_⟩
          exact cycleChainBlockVert_mid hζ i (by decide) (by omega)
        · refine ⟨cycleChainBlockVert hζ i t, Sym2.mem_mk_left _ _, ⟨t - 1, by omega⟩, ?_⟩
          exact cycleChainBlockVert_mid hζ i ht_pos ht
      have hspine_ne_detour : ∀ (i₁ i₂ : Fin r) {t : ℕ} (ht : t < cycleDetourLen ζ i₂.1),
          s(CycleChainVert.spine i₁.castSucc, CycleChainVert.spine i₁.succ) ≠
            s(cycleChainBlockVert hζ i₂ t, cycleChainBlockVert hζ i₂ (t + 1)) := by
        intro i₁ i₂ t ht heq
        obtain ⟨u, hu, d, rfl⟩ := hdet_contains i₂ ht
        rw [← heq, Sym2.mem_iff] at hu
        rcases hu with h | h <;> cases h
      have hspine_inj : ∀ i₁ i₂ : Fin r,
          s((CycleChainVert.spine i₁.castSucc : CycleChainVert r ζ), .spine i₁.succ) =
            s((CycleChainVert.spine i₂.castSucc : CycleChainVert r ζ), .spine i₂.succ) →
          i₁ = i₂ := by
        intro i₁ i₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by
            simpa [Fin.val_castSucc] using congrArg Fin.val (CycleChainVert.spine.inj h1))
        · have hv1 := congrArg Fin.val (CycleChainVert.spine.inj h1)
          have hv2 := congrArg Fin.val (CycleChainVert.spine.inj h2)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
          exact Fin.ext (by omega)
      have hdet_inj : ∀ {i₁ i₂ : Fin r} {t₁ t₂ : ℕ},
          t₁ < cycleDetourLen ζ i₁.1 → t₂ < cycleDetourLen ζ i₂.1 →
          s(cycleChainBlockVert hζ i₁ t₁, cycleChainBlockVert hζ i₁ (t₁ + 1)) =
            s(cycleChainBlockVert hζ i₂ t₂, cycleChainBlockVert hζ i₂ (t₂ + 1)) →
          i₁ = i₂ ∧ t₁ = t₂ := by
        intro i₁ i₂ t₁ t₂ ht₁ ht₂ heq
        obtain ⟨u, hu, d, rfl⟩ := hdet_contains i₁ ht₁
        have hu₂ : CycleChainVert.detour i₁ d ∈
            s(cycleChainBlockVert hζ i₂ t₂, cycleChainBlockVert hζ i₂ (t₂ + 1)) := by
          rwa [← heq]
        have hii : i₁ = i₂ := by
          have h2₂ := two_le_cycleDetourLen hζ i₂.1
          rw [Sym2.mem_iff] at hu₂
          rcases hu₂ with h | h
          · rcases Nat.eq_zero_or_pos t₂ with rfl | ht₂_pos
            · rw [cycleChainBlockVert_zero] at h; injection h
            · rw [cycleChainBlockVert_mid hζ i₂ ht₂_pos ht₂] at h; injection h
          · rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht₂) with ht₂_mid | ht₂_end
            · rw [cycleChainBlockVert_mid hζ i₂ (by omega) ht₂_mid] at h; injection h
            · rw [show t₂ + 1 = cycleDetourLen ζ i₂.1 from ht₂_end, cycleChainBlockVert_end] at h
              injection h
        subst hii
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨rfl, cycleChainBlockVert_injOn hζ i₁ ht₁.le ht₂.le h1⟩
        · have h_eq1 := cycleChainBlockVert_injOn hζ i₁ ht₁.le (Nat.succ_le_of_lt ht₂) h1
          have h_eq2 := cycleChainBlockVert_injOn hζ i₁ (Nat.succ_le_of_lt ht₁) ht₂.le h2
          omega
      classical
      let branchSpec : (Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1)) →
          Fin (m ^ r + 1) × Bool × Fin r × ℕ := fun ⟨i, t⟩ ↦
        if ht : t.1 = 0 then
          if _ : s(.spine i.castSucc, .spine i.succ) ∈ W₁.edges then (p, true, i, 0)
          else if _ : s(.spine i.castSucc, .spine i.succ) ∈ W₂.edges then (q, true, i, 0)
          else (q, false, i, 0)
        else
          if _ : s(.spine i.castSucc, .spine i.succ) ∈ W₁.edges then (q, false, i, t.1 - 1)
          else (p, false, i, t.1 - 1)
      let branchVal : Fin (m ^ r + 1) × Bool × Fin r × ℕ → Sym2 (CycleChainFanVert r ζ m)
        | (j, true, i, _) =>
          Sym2.map (cycleChainFanEmb r ζ m j) s(.spine i.castSucc, .spine i.succ)
        | (j, false, i, s) =>
          Sym2.map (cycleChainFanEmb r ζ m j)
            s(cycleChainBlockVert hζ i s, cycleChainBlockVert hζ i (s + 1))
      let branchItems : (Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1)) →
          (cycleChainFanGraph r ζ m).edgeSet := fun x ↦
        ⟨branchVal (branchSpec x), by
          rcases x with ⟨i, t⟩
          dsimp only [branchSpec]
          split_ifs
          · exact (cycleChainFanEmb r ζ m p).map_adj_iff.mpr (cycleChainGraph_spine_adj r ζ i)
          · exact (cycleChainFanEmb r ζ m q).map_adj_iff.mpr (cycleChainGraph_spine_adj r ζ i)
          · exact (cycleChainFanEmb r ζ m q).map_adj_iff.mpr
              (cycleChainGraph_block_step_adj hζ i (Nat.lt_of_lt_of_le (by decide)
                (two_le_cycleDetourLen hζ i.1)))
          · exact (cycleChainFanEmb r ζ m q).map_adj_iff.mpr
              (cycleChainGraph_block_step_adj hζ i (by omega))
          · exact (cycleChainFanEmb r ζ m p).map_adj_iff.mpr
              (cycleChainGraph_block_step_adj hζ i (by omega))⟩
      have hitem_mem : ∀ x : Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1),
          branchItems x ∈ R.edgeList := by
        rintro ⟨i, t⟩
        rw [Walk.mem_edgeList_iff]
        have hR_edges : R₁.edges ++ R₂.edges = R.edges := by
          have := congrArg Walk.edges (R.take_spec hnone_mem)
          rwa [Walk.edges_append] at this
        rw [← hR_edges, List.mem_append]
        dsimp only [branchItems, branchSpec, branchVal]
        split_ifs with ht0 hsp1 hsp2
        · left; exact hW₁_mem _ hsp1
        · right; exact hW₂_mem _ hsp2
        · right
          have hdet0 := cycleChainGraph_walk_mem_spine_or_detour_edge hζ W₂ i hsp2 (p := 0)
            (Nat.lt_of_lt_of_le (by decide) (two_le_cycleDetourLen hζ i.1))
          exact hW₂_mem _ hdet0
        · right
          rename_i hsp1'
          have hsp_R1 : Sym2.map (cycleChainFanEmb r ζ m p)
              s(.spine i.castSucc, .spine i.succ) ∈ R₁.edges := hW₁_mem _ hsp1'
          have hsp_not_R2 : Sym2.map (cycleChainFanEmb r ζ m q)
              s(.spine i.castSucc, .spine i.succ) ∉ R₂.edges := by
            intro hmem_R2
            have h1 : c ⟨Sym2.map (cycleChainFanEmb r ζ m p)
                  s(.spine i.castSucc, .spine i.succ),
                (cycleChainFanEmb r ζ m p).map_adj_iff.mpr (cycleChainGraph_spine_adj r ζ i)⟩ ∈
                R₁.edgeList.map (c ·) :=
              List.mem_map_of_mem (Walk.mem_edgeList_iff.mpr hsp_R1)
            have h2 : c ⟨Sym2.map (cycleChainFanEmb r ζ m q)
                  s(.spine i.castSucc, .spine i.succ),
                (cycleChainFanEmb r ζ m q).map_adj_iff.mpr (cycleChainGraph_spine_adj r ζ i)⟩ ∈
                R₂.edgeList.map (c ·) :=
              List.mem_map_of_mem (Walk.mem_edgeList_iff.mpr hmem_R2)
            have heq_c : spineCol p i = spineCol q i := congrFun hcol_eq i
            change c ⟨Sym2.map (cycleChainFanEmb r ζ m p)
                s(.spine i.castSucc, .spine i.succ), _⟩ =
              c ⟨Sym2.map (cycleChainFanEmb r ζ m q)
                s(.spine i.castSucc, .spine i.succ), _⟩ at heq_c
            exact hdisj_col h1 (heq_c ▸ h2)
          have hsp_not_W2 : s(.spine i.castSucc, .spine i.succ) ∉ W₂.edges := fun h ↦
            hsp_not_R2 (hW₂_mem _ h)
          have hdet := cycleChainGraph_walk_mem_spine_or_detour_edge hζ W₂ i hsp_not_W2
            (p := t.1 - 1) (by omega)
          exact hW₂_mem _ hdet
        · left
          rename_i hsp1'
          have hdet := cycleChainGraph_walk_mem_spine_or_detour_edge hζ W₁ i hsp1'
            (p := t.1 - 1) (by omega)
          exact hW₁_mem _ hdet
      have hi_eq : ∀ (x : Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1))
          (j : Fin (m ^ r + 1)) (i : Fin r) (s : ℕ),
          branchSpec x = (j, false, i, s) → i = x.1 ∧ s < cycleDetourLen ζ i.1 := by
        rintro ⟨ix, tx⟩ j i s hx
        dsimp only [branchSpec] at hx
        split_ifs at hx
        · cases hx
        · cases hx
        · cases hx
          exact ⟨rfl, Nat.lt_of_lt_of_le (by decide) (two_le_cycleDetourLen hζ ix.1)⟩
        · cases hx; exact ⟨rfl, by omega⟩
        · cases hx; exact ⟨rfl, by omega⟩
      have hval_inj : ∀ x₁ x₂ : Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1),
          branchVal (branchSpec x₁) = branchVal (branchSpec x₂) →
          branchSpec x₁ = branchSpec x₂ := by
        intro x₁ x₂ heq
        rcases h1 : branchSpec x₁ with ⟨j₁, b₁, i₁, s₁⟩
        rcases h2 : branchSpec x₂ with ⟨j₂, b₂, i₂, s₂⟩
        rw [h1, h2] at heq
        have hj_eq : j₁ = j₂ := by
          cases b₁ <;> cases b₂ <;> dsimp only [branchVal] at heq
          · have hs1 := (hi_eq x₁ j₁ i₁ s₁ h1).2
            exact hemb_copy_eq (cycleChainGraph_block_step_adj hζ i₁ hs1).ne heq
          · have hs1 := (hi_eq x₁ j₁ i₁ s₁ h1).2
            exact hemb_copy_eq (cycleChainGraph_block_step_adj hζ i₁ hs1).ne heq
          · exact hemb_copy_eq (cycleChainGraph_spine_adj r ζ i₁).ne heq
          · exact hemb_copy_eq (cycleChainGraph_spine_adj r ζ i₁).ne heq
        subst hj_eq
        cases b₁ <;> cases b₂ <;> dsimp only [branchVal] at heq
        · have hs1 := (hi_eq x₁ j₁ i₁ s₁ h1).2
          have hs2 := (hi_eq x₂ j₁ i₂ s₂ h2).2
          have heq₀ := Sym2.map.injective (cycleChainFanEmb r ζ m j₁).injective heq
          obtain ⟨rfl, rfl⟩ := hdet_inj hs1 hs2 heq₀
          rfl
        · have hs1 := (hi_eq x₁ j₁ i₁ s₁ h1).2
          have heq₀ := Sym2.map.injective (cycleChainFanEmb r ζ m j₁).injective heq
          exact (hspine_ne_detour i₂ i₁ hs1 heq₀.symm).elim
        · have hs2 := (hi_eq x₂ j₁ i₂ s₂ h2).2
          have heq₀ := Sym2.map.injective (cycleChainFanEmb r ζ m j₁).injective heq
          exact (hspine_ne_detour i₁ i₂ hs2 heq₀).elim
        · have heq₀ := Sym2.map.injective (cycleChainFanEmb r ζ m j₁).injective heq
          obtain rfl := hspine_inj i₁ i₂ heq₀
          have hs_tr : ∀ x j i s, branchSpec x = (j, true, i, s) → s = 0 := by
            intro x j i s hx
            dsimp only [branchSpec] at hx
            split_ifs at hx <;> cases hx <;> rfl
          have hs10 := hs_tr x₁ j₁ i₁ s₁ h1
          have hs20 := hs_tr x₂ j₁ i₁ s₂ h2
          subst hs10 hs20
          rfl
      have hitem_inj : Function.Injective branchItems := by
        rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
        have hspec_eq := hval_inj ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ (congrArg Subtype.val heq)
        have hfst : ∀ x : Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1),
            (branchSpec x).2.2.1 = x.1 := by
          rintro ⟨ix, tx⟩; dsimp only [branchSpec]; split_ifs <;> rfl
        have hi_eq12 : i₁ = i₂ :=
          (hfst ⟨i₁, t₁⟩).symm.trans ((congrArg (fun u ↦ u.2.2.1) hspec_eq).trans (hfst ⟨i₂, t₂⟩))
        subst hi_eq12
        congr 1
        dsimp only [branchSpec] at hspec_eq
        split_ifs at hspec_eq with ht1 hw11 hw12 ht2 hw21 hw22 ht2' hw21' ht2'' hw21''
        all_goals
          simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false,
            false_and, true_and] at hspec_eq
        all_goals first
          | exact absurd hspec_eq.1 hpq_ne
          | exact absurd hspec_eq.1 hpq_ne.symm
          | exact Fin.ext (by omega)
      have hcard_univ : Fintype.card (Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1)) ≤
          R.edgeList.length := by
        have hinj_finset : (Finset.univ.image branchItems).card ≤ R.edgeList.toFinset.card := by
          refine Finset.card_le_card fun e he ↦ ?_
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
          exact List.mem_toFinset.mpr (hitem_mem x)
        calc Fintype.card (Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1))
            = (Finset.univ.image branchItems).card := by
              rw [Finset.card_image_of_injective _ hitem_inj, Finset.card_univ]
          _ ≤ R.edgeList.toFinset.card := hinj_finset
          _ ≤ R.edgeList.length := List.toFinset_card_le _
      have hm_eq : m = Fintype.card (Σ i : Fin r, Fin (1 + cycleDetourLen ζ i.1)) := by
        simp only [m, Fintype.card_sigma, Fintype.card_fin]
        exact sum_icc_eq_sum_cycleDetourLen (by omega)
      have hR_len_le : R.length ≤ k := by
        simpa [Fintype.card_fin] using hR.length_le_card_of_fintype
      rw [Walk.length_edgeList] at hcard_univ
      omega
    · exact hmk

/-- Tightness half of Theorem 4: for every `r ≥ 1` and `3 ≤ ζ ≤ 2 * r + 1`,
there exists a finite bridgeless graph `G` with `G.radius.toNat = r`, `iso G = ζ`, and
`G.rainbowConnectionNumber = ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) ζ`. -/
theorem exists_tight_bridgeless_iso {r ζ : ℕ} (hr : 1 ≤ r) (hζ : 3 ≤ ζ)
    (hζ_le : ζ ≤ 2 * r + 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsBridgeless G ∧ G.radius.toNat = r ∧ iso G = ζ ∧
        G.rainbowConnectionNumber =
          ((∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) ζ : ℕ) : ℕ∞) := by
  let m := ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) ζ
  have hm_pos : 1 ≤ m := by
    have hmem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    have hterm : min (2 * 1 + 1) ζ ≤ m :=
      Finset.single_le_sum (f := fun i ↦ min (2 * i + 1) ζ) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  exact ⟨CycleChainFanVert r ζ m, inferInstance, cycleChainFanGraph r ζ m,
    isBridgeless_cycleChainFanGraph hζ, rad_cycleChainFanGraph hr hζ hζ_le hm_pos,
    iso_cycleChainFanGraph hr hζ hζ_le, rainbowConnectionNumber_cycleChainFanGraph hr hζ hζ_le⟩

/-- Tightness half of Corollary 5: for every `r ≥ 1`, there exists a finite
bridgeless graph `G` with `G.radius.toNat = r` and `G.rainbowConnectionNumber = r * (r + 2)`. -/
theorem exists_tight_bridgeless_rad {r : ℕ} (hr : 1 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsBridgeless G ∧ G.radius.toNat = r ∧
        G.rainbowConnectionNumber = ((r * (r + 2) : ℕ) : ℕ∞) := by
  obtain ⟨V, hfin, G, hbr, hrad, _, hrc⟩ :=
    exists_tight_bridgeless_iso (r := r) (ζ := 2 * r + 1) hr (by omega) le_rfl
  have hsum : ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) (2 * r + 1) = r * (r + 2) := by
    have hcongr : ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) (2 * r + 1) =
        ∑ i ∈ Finset.Icc 1 r, (2 * i + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact min_eq_left (by omega)
    rw [hcongr]
    have hsum_lin : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (2 * i + 1) = k * (k + 2) := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hsplit, Finset.sum_insert hnot, ih]
        ring
    exact hsum_lin r
  exact ⟨V, hfin, G, hbr, hrad, hsum ▸ hrc⟩

/-- Tightness half of Corollary 7: for every `r ≥ 1` and `3 ≤ k ≤ 2 * r + 1`, there
exists a finite bridgeless graph `G` with `G.radius.toNat = r`, `chordality G = k`, and
`G.rainbowConnectionNumber = ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) k`. -/
theorem exists_tight_bridgeless_chordality {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k)
    (hk_le : k ≤ 2 * r + 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsBridgeless G ∧ G.radius.toNat = r ∧ chordality G = k ∧
        G.rainbowConnectionNumber =
          ((∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) k : ℕ) : ℕ∞) := by
  let m := ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) k
  have hm_pos : 1 ≤ m := by
    have hmem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    have hterm : min (2 * 1 + 1) k ≤ m :=
      Finset.single_le_sum (f := fun i ↦ min (2 * i + 1) k) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  exact ⟨CycleChainFanVert r k m, inferInstance, cycleChainFanGraph r k m,
    isBridgeless_cycleChainFanGraph hk, rad_cycleChainFanGraph hr hk hk_le hm_pos,
    chordality_cycleChainFanGraph hr hk hk_le,
    rainbowConnectionNumber_cycleChainFanGraph hr hk hk_le⟩

/-- Concrete finite tightness witness for `r = 1, ζ = 3`: four triangles glued at `none`
(`m = 3`) satisfy `IsBridgeless`, `rad = 1`, `iso = 3`, `chordality = 3`, and `rc = 3`. -/
theorem cycleChainFanGraph_one_three_witness :
    let G := cycleChainFanGraph 1 3 3
    IsBridgeless G ∧ G.radius.toNat = 1 ∧ iso G = 3 ∧ chordality G = 3 ∧
      G.rainbowConnectionNumber = 3 := by
  intro G
  have hrc := rainbowConnectionNumber_cycleChainFanGraph (r := 1) (ζ := 3) le_rfl le_rfl
    (by decide)
  have hm : ∑ i ∈ Finset.Icc 1 1, min (2 * i + 1) 3 = 3 := by decide
  rw [hm] at hrc
  exact ⟨isBridgeless_cycleChainFanGraph le_rfl,
    rad_cycleChainFanGraph le_rfl le_rfl (by decide) (by decide),
    iso_cycleChainFanGraph le_rfl le_rfl (by decide),
    chordality_cycleChainFanGraph le_rfl le_rfl (by decide), hrc⟩

end CycleChainFanTightness

end Papers.arxiv_1011_0620
