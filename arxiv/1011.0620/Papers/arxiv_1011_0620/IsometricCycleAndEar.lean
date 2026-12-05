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

public import Papers.arxiv_1011_0620.IsometricCycles

/-!
# $D$-Ears and Acceptable $D$-Ears

This module formalizes $D$-ears, acceptable $D$-ears, and their metric preservation lemma
(Lemma 2) from Section 2 of Basavaraju, Chandran, Rajendraprasad, and Ramaswamy,
*Rainbow Connection Number and Radius* (`arXiv:1011.0620`, in `namespace Papers.arxiv_1011_0620`),
building on `Papers.arxiv_1011_0620.IsometricCycles`:

1. **$D$-ears and acceptable $D$-ears (`IsDEar`, `IsShortestDEarAtFirst`,
   `IsAcceptableDEar`)**:
   - Models open ($u \ne v$, simple path) and closed ($u = v$, simple cycle) $D$-ears intersecting
     `D` precisely at their endpoints, together with shortest $D$-ears containing their initial or
     terminal edge and existence in bridgeless graphs
     (`IsBridgeless.exists_isAcceptableDEar_of_adj`).
2. **Acceptable $D$-ear metric preservation (Lemma 2)**:
   - `IsAcceptableDEar.edistToSet_eq_toSubgraph`: for every acceptable $D$-ear `p` and every vertex
     `x ∈ p.support`, ambient distance to `D` agrees with distance to `D` within the subgraph
     `p.toSubgraph`.
   - `IsAcceptableDEar.edistToSet_eq_min_takeUntil_dropUntil`: explicit evaluation of
     `G.edistToSet x D` as `min (p.takeUntil x hx).length (p.dropUntil x hx).length`.
   - `IsAcceptableDEar.length_le_two_mul_add_one_of_isStepDominating` and
     `IsAcceptableDEar.length_le_iso_of_isBridgeless`: the two ear-length bounds used in growing
     step-dominating sets.
3. **Concrete non-vacuity and sharpness witnesses**:
   - `cycleGraph_five_shortest_isCycle_isometric`: `cycleGraph.cycle 2` in `C₅` is isometric
     (`c.toSubgraph.IsIsometric`).
   - `chorded_four_cycle_not_isIsometric`: adding chord `s(0, 2)` to `C₄` yields a non-isometric
     $4$-cycle.
   - `cycleGraph_five_acceptableDEar_witness`: explicit acceptable `{0, 2}`-ear in `C₅` verifying
     ambient and subgraph distances to `{0, 2}`.

## Main declarations

- `IsDEar`, `isDEar_def`, `isDEar_iff`, `IsDEar.reverse`, `IsDEar.not_nil`, `IsDEar.length_pos`,
  `IsDEar.notMem_of_mem_support`, `IsDEar.isCycle`, `IsDEar.isPath`,
  `IsDEar.isPath_takeUntil_of_mem_support`, `IsDEar.isPath_dropUntil_of_mem_support`,
  `IsShortestDEarAtFirst`, `isShortestDEarAtFirst_def`, `isShortestDEarAtFirst_iff`,
  `IsAcceptableDEar`, `isAcceptableDEar_def`, `isAcceptableDEar_iff`,
  `IsAcceptableDEar.reverse`, `IsBridgeless.exists_isAcceptableDEar_of_adj`
- `IsAcceptableDEar.edistToSet_eq_toSubgraph`,
  `IsAcceptableDEar.edistToSet_eq_min_takeUntil_dropUntil`,
  `IsAcceptableDEar.length_le_two_mul_add_one_of_isStepDominating`,
  `IsAcceptableDEar.length_le_iso_of_isBridgeless`
- `cycleGraph_five_shortest_isCycle_isometric`, `chorded_four_cycle_not_isIsometric`,
  `cycleGraph_five_acceptableDEar_witness`

## Source correspondence

Corresponds to `main.tex` (Section 2):
- $D$-ear and acceptable $D$-ear definitions: `IsDEar`, `IsShortestDEarAtFirst`,
  `IsAcceptableDEar`, and `IsBridgeless.exists_isAcceptableDEar_of_adj`.
- Lemma 2: `IsAcceptableDEar.edistToSet_eq_toSubgraph` and
  `IsAcceptableDEar.edistToSet_eq_min_takeUntil_dropUntil`.
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

section Helpers

private lemma support_tail_getElem {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {k : ℕ} (hk : k < p.support.tail.length) : p.support.tail[k]'hk = p.getVert (k + 1) := by
  have hk' : k + 1 ≤ p.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at hk
    omega
  rw [List.getElem_tail, ← p.getVert_eq_support_getElem hk']

private lemma support_dropLast_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {k : ℕ} (hk : k < p.support.dropLast.length) :
    p.support.dropLast[k]'hk = p.getVert k := by
  have hk' : k ≤ p.length := by
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel] at hk
    omega
  rw [List.getElem_dropLast, ← p.getVert_eq_support_getElem hk']

private lemma length_mapToSubgraph {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.mapToSubgraph.length = w.length :=
  (Walk.length_map _ _).symm.trans (congrArg Walk.length w.map_mapToSubgraph_hom)

private lemma getVert_one_eq_snd {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.getVert 1 = p.snd := by
  cases p <;> rfl

end Helpers

/-! ### 1. $D$-Ears and Acceptable $D$-Ears -/

section DEars

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p : G.Walk u v` is a *`D`-ear* in `G` if its endpoints `u, v` lie in `D`, it has
positive length, it is a simple path when `u ≠ v` or a simple cycle when `u = v`, and no internal
vertex belongs to `D`. -/
def IsDEar (G : SimpleGraph V) (D : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  u ∈ D ∧ v ∈ D ∧ ¬ p.Nil ∧ p.IsTrail ∧ p.support.tail.Nodup ∧ p.support.dropLast.Nodup ∧
    ∀ x ∈ p.support, x ∈ D → x = u ∨ x = v

/-- Definitional expansion of `IsDEar`. -/
lemma isDEar_def (G : SimpleGraph V) (D : Set V) {u v : V} (p : G.Walk u v) :
    IsDEar G D p =
      (u ∈ D ∧ v ∈ D ∧ ¬ p.Nil ∧ p.IsTrail ∧ p.support.tail.Nodup ∧ p.support.dropLast.Nodup ∧
        ∀ x ∈ p.support, x ∈ D → x = u ∨ x = v) := rfl

private lemma nodup_dropLast_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.dropLast.Nodup := by
  have hrev : c.reverse.support.tail.Nodup := hc.reverse.support_nodup
  have hdl : c.support.dropLast = c.reverse.support.tail.reverse := by
    rw [Walk.support_reverse, List.tail_reverse, List.reverse_reverse]
  rw [hdl, List.nodup_reverse]
  exact hrev

private lemma isPath_of_isDEar_ne {u v : V} {p : G.Walk u v} (hne : u ≠ v)
    (htail : p.support.tail.Nodup) (hdl : p.support.dropLast.Nodup) (hnp : ¬ p.Nil) :
    p.IsPath := by
  rw [Walk.isPath_def, ← Walk.cons_tail_support p, List.nodup_cons]
  refine ⟨fun hu_tail ↦ ?_, htail⟩
  have hlen : 2 ≤ p.support.length := by
    rw [Walk.length_support]
    have := Walk.not_nil_iff_lt_length.mp hnp
    omega
  have hne_tail : p.support.tail ≠ [] := by
    cases hs : p.support with
    | nil => exact absurd hs (Walk.support_ne_nil p)
    | cons a l =>
      rw [hs, List.length_cons] at hlen
      cases l with
      | nil => simp at hlen
      | cons b l' => simp
  have hsub : p.support.tail = p.support.tail.dropLast ++ [v] := by
    have hlast : p.support.tail.getLast hne_tail = v := by
      rw [List.getLast_tail]
      exact p.getLast_support
    conv_lhs => rw [← List.dropLast_concat_getLast hne_tail, hlast]
  rw [hsub, List.mem_append, List.mem_singleton] at hu_tail
  rcases hu_tail with hu_mid | rfl
  · have hdl_eq : p.support.dropLast = u :: p.support.tail.dropLast := by
      cases hs : p.support with
      | nil => exact absurd hs (Walk.support_ne_nil p)
      | cons a l =>
        have ha : a = u := by simpa [hs] using p.head_support
        rw [hs, List.length_cons] at hlen
        cases l with
        | nil => simp at hlen
        | cons b l' =>
          subst ha
          simp
    rw [hdl_eq, List.nodup_cons] at hdl
    exact hdl.1 hu_mid
  · exact hne rfl

/-- Logical characterization of `IsDEar` in terms of `IsCycle` (closed) and `IsPath` (open). -/
@[simp, grind =]
theorem isDEar_iff {D : Set V} {u v : V} {p : G.Walk u v} :
    IsDEar G D p ↔
      u ∈ D ∧ v ∈ D ∧ ¬ p.Nil ∧ (∀ x ∈ p.support, x ∈ D → x = u ∨ x = v) ∧
        ((∃ h : u = v, (h ▸ p).IsCycle) ∨ (u ≠ v ∧ p.IsPath)) := by
  constructor
  · rintro ⟨hu, hv, hnp, htr, htail, hdl, hint⟩
    refine ⟨hu, hv, hnp, hint, ?_⟩
    by_cases huv : u = v
    · refine .inl ⟨huv, ?_⟩
      subst huv
      rw [Walk.isCycle_def]
      exact ⟨htr, fun heq ↦ hnp (by subst heq; exact Walk.Nil.nil), htail⟩
    · exact .inr ⟨huv, isPath_of_isDEar_ne huv htail hdl hnp⟩
  · rintro ⟨hu, hv, hnp, hint, ⟨rfl, hcyc⟩ | ⟨_, hpath⟩⟩
    · exact ⟨hu, hv, hnp, hcyc.isTrail, hcyc.support_nodup, nodup_dropLast_of_isCycle hcyc, hint⟩
    · exact ⟨hu, hv, hnp, hpath.isTrail, hpath.support_nodup.tail,
        hpath.support_nodup.sublist (List.dropLast_sublist _), hint⟩

/-- A `D`-ear is non-nil (contains at least one edge). -/
theorem IsDEar.not_nil {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) : ¬ p.Nil :=
  hp.2.2.1

/-- Every `D`-ear has positive length. -/
theorem IsDEar.length_pos {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) :
    0 < p.length :=
  Walk.not_nil_iff_lt_length.mp hp.not_nil

/-- The start vertex of a `D`-ear belongs to `D`. -/
theorem IsDEar.start_mem {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) : u ∈ D :=
  hp.1

/-- The end vertex of a `D`-ear belongs to `D`. -/
theorem IsDEar.end_mem {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) : v ∈ D :=
  hp.2.1

/-- A closed `D`-ear (`u = v`) is a simple cycle. -/
theorem IsDEar.isCycle {D : Set V} {u : V} {p : G.Walk u u} (hp : IsDEar G D p) : p.IsCycle := by
  rcases (isDEar_iff.mp hp).2.2.2.2 with ⟨_, hc⟩ | ⟨hne, _⟩
  · exact hc
  · exact (hne rfl).elim

/-- An open `D`-ear (`u ≠ v`) is a simple path. -/
theorem IsDEar.isPath {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) (hne : u ≠ v) :
    p.IsPath := by
  rcases (isDEar_iff.mp hp).2.2.2.2 with ⟨heq, _⟩ | ⟨_, hpath⟩
  · exact (hne heq).elim
  · exact hpath

/-- Reversing a `D`-ear yields a `D`-ear. -/
theorem IsDEar.reverse {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) :
    IsDEar G D p.reverse := by
  rcases hp with ⟨hu, hv, hnp, htr, htail, hdl, hint⟩
  refine ⟨hv, hu, by simpa using hnp, htr.reverse, ?_, ?_, ?_⟩
  · rw [Walk.support_reverse, ← List.nodup_reverse]
    simpa [List.tail_reverse] using hdl
  · rw [Walk.support_reverse, List.dropLast_reverse, List.nodup_reverse]
    exact htail
  · intro x hx hxD
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact (hint x hx hxD).symm

/-- Reversal preserves `IsDEar`. -/
theorem isDEar_reverse_iff {D : Set V} {u v : V} {p : G.Walk u v} :
    IsDEar G D p.reverse ↔ IsDEar G D p :=
  ⟨fun h ↦ by simpa using h.reverse, IsDEar.reverse⟩

/-- Every strict internal vertex `p.getVert i` (`0 < i < p.length`) of a `D`-ear lies outside
`D`. -/
theorem IsDEar.notMem_of_getVert {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p)
    {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) : p.getVert i ∉ D := by
  intro hxD
  have hmem : p.getVert i ∈ p.support := p.getVert_mem_support i
  rcases hp.2.2.2.2.2.2 (p.getVert i) hmem hxD with hgu | hgv
  · have hdl := hp.2.2.2.2.2.1
    have hlen_d : p.support.dropLast.length = p.length := by
      rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
    have hi_le : i < p.support.dropLast.length := by omega
    have h0_lt : 0 < p.support.dropLast.length := by omega
    have hget : p.support.dropLast[0]'h0_lt = p.support.dropLast[i]'hi_le := by
      rw [support_dropLast_getElem p h0_lt, support_dropLast_getElem p hi_le,
        Walk.getVert_zero]
      exact hgu.symm
    have hfin : (⟨0, h0_lt⟩ : Fin p.support.dropLast.length) = ⟨i, hi_le⟩ :=
      List.nodup_iff_injective_getElem.mp hdl hget
    have hv : 0 = i := congrArg Fin.val hfin
    omega
  · have htail := hp.2.2.2.2.1
    have hlen_t : p.support.tail.length = p.length := by
      rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
    have hi1_lt : i - 1 < p.support.tail.length := by omega
    have hl1_lt : p.length - 1 < p.support.tail.length := by omega
    have hget : p.support.tail[i - 1]'hi1_lt = p.support.tail[p.length - 1]'hl1_lt := by
      rw [support_tail_getElem p hi1_lt, support_tail_getElem p hl1_lt,
        show i - 1 + 1 = i by omega, show p.length - 1 + 1 = p.length by omega,
        Walk.getVert_length]
      exact hgv
    have hfin : (⟨i - 1, hi1_lt⟩ : Fin p.support.tail.length) = ⟨p.length - 1, hl1_lt⟩ :=
      List.nodup_iff_injective_getElem.mp htail hget
    have hv : i - 1 = p.length - 1 := congrArg Fin.val hfin
    omega

/-- Any vertex in the support of a `D`-ear distinct from both endpoints lies outside `D`. -/
theorem IsDEar.notMem_of_mem_support {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsDEar G D p)
    {x : V} (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) : x ∉ D :=
  fun hxD ↦ (hp.2.2.2.2.2.2 x hx hxD).elim hxu hxv

/-- Every prefix `p.takeUntil x hx` along a `D`-ear is a simple path. -/
theorem IsDEar.isPath_takeUntil_of_mem_support [DecidableEq V] {D : Set V} {u v : V}
    {p : G.Walk u v} (hp : IsDEar G D p) {x : V} (hx : x ∈ p.support) :
    (p.takeUntil x hx).IsPath := by
  by_cases huv : u = v
  · subst huv
    exact hp.isCycle.isPath_takeUntil hx
  · exact (hp.isPath huv).takeUntil hx

/-- Every suffix `p.dropUntil x hx` from `x ≠ u` along a `D`-ear is a simple path. -/
theorem IsDEar.isPath_dropUntil_of_mem_support [DecidableEq V] {D : Set V} {u v : V}
    {p : G.Walk u v} (hp : IsDEar G D p) {x : V} (hx : x ∈ p.support) (hxu : x ≠ u) :
    (p.dropUntil x hx).IsPath := by
  by_cases huv : u = v
  · subst huv
    have hcyc := hp.isCycle
    have hspec : (p.takeUntil x hx).append (p.dropUntil x hx) = p := Walk.take_spec p hx
    exact (hspec.symm ▸ hcyc).isPath_of_append_right (Walk.not_nil_of_ne (Ne.symm hxu))
  · exact (hp.isPath huv).dropUntil hx

/-- The second vertex `p.snd` of a `D`-ear of length at least `2` lies outside `D`. -/
theorem IsDEar.snd_notMem_of_two_le_length {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsDEar G D p) (h2 : 2 ≤ p.length) : p.snd ∉ D := by
  simpa using hp.notMem_of_getVert (i := 1) (by omega) (by omega)

/-- A `D`-ear `p` is a *shortest `D`-ear at its first edge* if every `D`-ear containing
`s(u, p.snd)` has length at least `p.length`. -/
def IsShortestDEarAtFirst (G : SimpleGraph V) (D : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  IsDEar G D p ∧
    ∀ ⦃u' v' : V⦄ ⦃q : G.Walk u' v'⦄, IsDEar G D q → s(u, p.snd) ∈ q.edges → p.length ≤ q.length

/-- Definitional expansion of `IsShortestDEarAtFirst`. -/
lemma isShortestDEarAtFirst_def (G : SimpleGraph V) (D : Set V) {u v : V} (p : G.Walk u v) :
    IsShortestDEarAtFirst G D p =
      (IsDEar G D p ∧ ∀ ⦃u' v' : V⦄ ⦃q : G.Walk u' v'⦄,
        IsDEar G D q → s(u, p.snd) ∈ q.edges → p.length ≤ q.length) := rfl

/-- Logical characterization of `IsShortestDEarAtFirst`. -/
@[simp, grind =]
theorem isShortestDEarAtFirst_iff {D : Set V} {u v : V} {p : G.Walk u v} :
    IsShortestDEarAtFirst G D p ↔
      IsDEar G D p ∧ ∀ ⦃u' v' : V⦄ ⦃q : G.Walk u' v'⦄,
        IsDEar G D q → s(u, p.snd) ∈ q.edges → p.length ≤ q.length := Iff.rfl

/-- A `D`-ear `p` is *acceptable* if either `p` is a shortest `D`-ear containing its first edge or
`p.reverse` is a shortest `D`-ear containing its last edge. -/
def IsAcceptableDEar (G : SimpleGraph V) (D : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  IsShortestDEarAtFirst G D p ∨ IsShortestDEarAtFirst G D p.reverse

/-- Definitional expansion of `IsAcceptableDEar`. -/
lemma isAcceptableDEar_def (G : SimpleGraph V) (D : Set V) {u v : V} (p : G.Walk u v) :
    IsAcceptableDEar G D p =
      (IsShortestDEarAtFirst G D p ∨ IsShortestDEarAtFirst G D p.reverse) := rfl

/-- Logical characterization of `IsAcceptableDEar`. -/
@[simp, grind =]
theorem isAcceptableDEar_iff {D : Set V} {u v : V} {p : G.Walk u v} :
    IsAcceptableDEar G D p ↔
      IsShortestDEarAtFirst G D p ∨ IsShortestDEarAtFirst G D p.reverse := Iff.rfl

/-- Every acceptable `D`-ear is a `D`-ear. -/
theorem IsAcceptableDEar.isDEar {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsAcceptableDEar G D p) : IsDEar G D p :=
  hp.elim (fun h ↦ h.1) (fun h ↦ isDEar_reverse_iff.mp h.1)

/-- Reversing an acceptable `D`-ear yields an acceptable `D`-ear. -/
theorem IsAcceptableDEar.reverse {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsAcceptableDEar G D p) : IsAcceptableDEar G D p.reverse := by
  rcases hp with h | h
  · exact .inr (by simpa using h)
  · exact .inl h

private lemma exists_takeUntil_firstIn_mem {D : Set V} {u v : V} (p : G.Walk u v) (hv : v ∈ D) :
    ∃ (w : V) (q : G.Walk u w), w ∈ D ∧
      (∀ z ∈ q.support.dropLast, z ∉ D) ∧
      (∃ r : G.Walk w v, q.append r = p) := by
  classical
  induction p with
  | nil =>
    exact ⟨_, Walk.nil, hv, by simp, Walk.nil, rfl⟩
  | @cons a b d hab r ih =>
    by_cases ha : a ∈ D
    · exact ⟨a, Walk.nil, ha, by simp, Walk.cons hab r, rfl⟩
    · obtain ⟨w, q, hwD, hqnot, r', hr'⟩ := ih hv
      refine ⟨w, Walk.cons hab q, hwD, ?_, r', by simp [hr']⟩
      intro z hz
      cases q with
      | nil =>
        have hz' : z = a := by simpa [Walk.support_cons, Walk.support_nil] using hz
        subst hz'
        exact ha
      | cons hbc q' =>
        have hdrop : (Walk.cons hab (Walk.cons hbc q')).support.dropLast =
            a :: (Walk.cons hbc q').support.dropLast := by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
        rw [hdrop, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha
        · exact hqnot z hz'

private lemma isCycle_orient_snd_of_mem_edges {u x : V} {c₀ : G.Walk u u}
    (hc₀ : c₀.IsCycle) (he₀ : s(u, x) ∈ c₀.edges) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.snd = x ∧ c.length = c₀.length := by
  classical
  have hmem : x ∈ c₀.toSubgraph.neighborSet u := by
    rw [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
    exact he₀
  rw [hc₀.neighborSet_toSubgraph_endpoint] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨c₀, hc₀, rfl, rfl⟩
  · refine ⟨c₀.reverse, hc₀.reverse, ?_, by simp⟩
    rw [← getVert_one_eq_snd, Walk.getVert_reverse c₀ (i := 1)]

private lemma exists_isDEar_of_cycle_mem_edges {D : Set V} {u x : V} (hu : u ∈ D)
    {c₀ : G.Walk u u} (hc₀ : c₀.IsCycle) (he₀ : s(u, x) ∈ c₀.edges) :
    ∃ (w : V) (ear : G.Walk u w),
      IsDEar G D ear ∧ s(u, x) ∈ ear.edges ∧ ear.length ≤ c₀.length := by
  obtain ⟨c, hc, hcsnd, hclen⟩ := isCycle_orient_snd_of_mem_edges hc₀ he₀
  cases c with
  | nil => exact absurd hc.not_nil (by simp)
  | @cons _ x' _ hux' c_tail =>
    dsimp at hcsnd
    subst hcsnd
    obtain ⟨w, q, hwD, hqnot, r, hr_eq⟩ := exists_takeUntil_firstIn_mem c_tail hu
    let ear : G.Walk u w := Walk.cons hux' q
    have hear_eq : ear.append r = Walk.cons hux' c_tail := by simp [ear, hr_eq]
    have hnp : ¬ ear.Nil := by simp [ear]
    have htr : ear.IsTrail := by
      have htr' := hc.isTrail
      rw [← hear_eq, Walk.isTrail_append] at htr'
      exact htr'.1
    have htail : ear.support.tail.Nodup := by
      have hnd := hc.support_nodup
      rw [← hear_eq, Walk.support_append] at hnd
      simp only [ear, Walk.support_cons, List.tail_cons] at hnd ⊢
      exact hnd.sublist (List.sublist_append_left _ _)
    have hdl : ear.support.dropLast.Nodup := by
      have hsub : q.support.dropLast.Nodup := by
        have hsub_t : List.Sublist q.support.dropLast (Walk.cons hux' q).support.tail := by
          rw [Walk.support_cons, List.tail_cons]
          exact List.dropLast_sublist _
        exact htail.sublist hsub_t
      have hdl_eq : ear.support.dropLast = u :: q.support.dropLast := by
        simp [ear, Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
      rw [hdl_eq, List.nodup_cons]
      exact ⟨fun hu_q ↦ hqnot u hu_q hu, hsub⟩
    have hint : ∀ z ∈ ear.support, z ∈ D → z = u ∨ z = w := by
      intro z hz hzD
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact .inl rfl
      · by_cases hzw : z = w
        · exact .inr hzw
        · exfalso
          have hmem_dl : z ∈ q.support.dropLast := by
            have hq_eq := List.dropLast_concat_getLast (Walk.support_ne_nil q)
            rw [q.getLast_support] at hq_eq
            rw [← hq_eq, List.mem_append, List.mem_singleton] at hz'
            exact hz'.resolve_right hzw
          exact hqnot z hmem_dl hzD
    have hlen : ear.length ≤ c₀.length := by
      have := congrArg Walk.length hear_eq
      rw [Walk.length_append] at this
      omega
    exact ⟨w, ear, ⟨hu, hwD, hnp, htr, htail, hdl, hint⟩, by simp [ear], hlen⟩

/-- In a bridgeless graph, every edge `{u, x}` joining `u ∈ D` to `x ∉ D` extends to an
acceptable `D`-ear starting at `u` with second vertex `x` (in fact a shortest `D`-ear at its first
edge). -/
theorem IsBridgeless.exists_isAcceptableDEar_of_adj (hG : IsBridgeless G)
    {D : Set V} {u x : V} (hu : u ∈ D) (hx : x ∉ D) (hadj : G.Adj u x) :
    ∃ (v : V) (p : G.Walk u v),
      IsShortestDEarAtFirst G D p ∧ IsAcceptableDEar G D p ∧ p.snd = x := by
  classical
  obtain ⟨c₀, hc₀, he₀⟩ := hG.exists_cycle_of_adj hadj
  obtain ⟨w, ear₀, hear₀_de, hear₀_e, _⟩ := exists_isDEar_of_cycle_mem_edges hu hc₀ he₀
  let S : Set ℕ :=
    {k : ℕ | ∃ (a b : V) (p : G.Walk a b),
      IsDEar G D p ∧ s(u, x) ∈ p.edges ∧ p.length = k}
  have hS : S.Nonempty := ⟨ear₀.length, u, w, ear₀, hear₀_de, hear₀_e, rfl⟩
  obtain ⟨a, b, p, hp_de, hpe, hplen⟩ := Nat.sInf_mem hS
  have hmin : ∀ ⦃u' v' : V⦄ ⦃q' : G.Walk u' v'⦄,
      IsDEar G D q' → s(u, x) ∈ q'.edges → p.length ≤ q'.length := by
    intro u' v' q' hq' hqe
    rw [hplen]
    exact Nat.sInf_le ⟨u', v', q', hq', hqe, rfl⟩
  have hend : (a = u ∧ p.snd = x) ∨ (b = u ∧ p.penultimate = x) := by
    obtain ⟨i, hi, heq⟩ := p.mk_mem_edges_iff_exists.mp hpe
    have hlen2 : 2 ≤ p.length := by
      rcases Nat.lt_or_ge p.length 2 with h1 | h2
      · have hlen1 : p.length = 1 := by have := hp_de.length_pos; omega
        have hi0 : i = 0 := by omega
        subst hi0
        rw [p.getVert_zero, show (0 + 1 : ℕ) = p.length by omega, p.getVert_length,
          Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hp_de.end_mem hx
        · exact absurd hp_de.start_mem hx
      · exact h2
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [p.getVert_zero, show (0 + 1 : ℕ) = 1 from rfl, getVert_one_eq_snd, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨hax, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact absurd (hax ▸ hu) (hp_de.snd_notMem_of_two_le_length hlen2)
    · rcases eq_or_ne (i + 1) p.length with hil | hil
      · rw [hil, p.getVert_length] at heq
        have hpen : p.getVert i = p.penultimate := by
          have := congrArg p.getVert (show i = p.length - 1 by omega)
          simpa [Walk.penultimate] using this
        rw [hpen, Sym2.eq_iff] at heq
        rcases heq with ⟨hpen_u, rfl⟩ | ⟨rfl, rfl⟩
        · have hpen_not : p.penultimate ∉ D :=
            hp_de.notMem_of_getVert (by omega) (by omega)
          exact absurd (hpen_u ▸ hu) hpen_not
        · exact .inr ⟨rfl, rfl⟩
      · have hi_not : p.getVert i ∉ D := hp_de.notMem_of_getVert (by omega) (by omega)
        have hi1_not : p.getVert (i + 1) ∉ D := hp_de.notMem_of_getVert (by omega) (by omega)
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (h1 ▸ hu) hi_not
        · exact absurd (h2 ▸ hu) hi1_not
  rcases hend with ⟨rfl, hsnd⟩ | ⟨rfl, hpen⟩
  · exact ⟨b, p, ⟨hp_de, fun _ _ q' hq' hqe ↦ hmin hq' (hsnd ▸ hqe)⟩,
      .inl ⟨hp_de, fun _ _ q' hq' hqe ↦ hmin hq' (hsnd ▸ hqe)⟩, hsnd⟩
  · have hsnd_rev : p.reverse.snd = x := by
      rw [← getVert_one_eq_snd, Walk.getVert_reverse p 1]
      simpa [Walk.penultimate] using hpen
    refine ⟨a, p.reverse, ⟨hp_de.reverse, fun _ _ q' hq' hqe ↦ ?_⟩,
      .inl ⟨hp_de.reverse, fun _ _ q' hq' hqe ↦ ?_⟩, hsnd_rev⟩
    · rw [Walk.length_reverse]
      exact hmin hq' (hsnd_rev ▸ hqe)
    · rw [Walk.length_reverse]
      exact hmin hq' (hsnd_rev ▸ hqe)

end DEars

/-! ### 2. Metric Preservation of Acceptable $D$-Ears (Lemma 2) -/

section AcceptableEar

variable {V : Type*} {G : SimpleGraph V}

private lemma isTrail_of_tail_dropLast_nodup {u v : V} {q : G.Walk u v} (h3 : 3 ≤ q.length)
    (htail : q.support.tail.Nodup) (hdl : q.support.dropLast.Nodup) : q.IsTrail := by
  rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < q.length := by simpa using hi
  have hj' : j < q.length := by simpa using hj
  have hlen_t : q.support.tail.length = q.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have hlen_d : q.support.dropLast.length = q.length := by
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
  have heq : s(q.getVert i, q.getVert (i + 1)) = s(q.getVert j, q.getVert (j + 1)) := by
    simpa only [Walk.getElem_edges] using hij
  have tail_inj {a b : ℕ} (ha : 0 < a) (hal : a ≤ q.length) (hb : 0 < b) (hbl : b ≤ q.length)
      (heq : q.getVert a = q.getVert b) : a = b := by
    have ha' : a - 1 < q.support.tail.length := by omega
    have hb' : b - 1 < q.support.tail.length := by omega
    have hget : q.support.tail[a - 1]'ha' = q.support.tail[b - 1]'hb' := by
      rw [support_tail_getElem q ha', support_tail_getElem q hb',
        show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
      exact heq
    have hfin : (⟨a - 1, ha'⟩ : Fin q.support.tail.length) = ⟨b - 1, hb'⟩ :=
      List.nodup_iff_injective_getElem.mp htail hget
    have hv : a - 1 = b - 1 := congrArg Fin.val hfin
    omega
  have dl_inj {a b : ℕ} (ha : a < q.length) (hb : b < q.length)
      (heq : q.getVert a = q.getVert b) : a = b := by
    have ha' : a < q.support.dropLast.length := by omega
    have hb' : b < q.support.dropLast.length := by omega
    have hget : q.support.dropLast[a]'ha' = q.support.dropLast[b]'hb' := by
      rw [support_dropLast_getElem q ha', support_dropLast_getElem q hb']
      exact heq
    have hfin : (⟨a, ha'⟩ : Fin q.support.dropLast.length) = ⟨b, hb'⟩ :=
      List.nodup_iff_injective_getElem.mp hdl hget
    exact congrArg Fin.val hfin
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
  · have hij_eq : i = j := by
      have := tail_inj (by omega) (by omega) (by omega) (by omega) h2
      omega
    exact Fin.ext hij_eq
  · exfalso
    rcases eq_or_ne j 0 with rfl | hj0
    · by_cases hi0 : i = 0
      · subst hi0
        have h01 := dl_inj (by omega) (by omega : 1 < q.length) h1
        omega
      · have h1le : 1 ≤ q.length := by omega
        have h2lt : 2 < q.length := by omega
        have h1' : i = 1 := tail_inj (Nat.pos_of_ne_zero hi0) hi'.le (by decide) h1le h1
        subst h1'
        have h02 := dl_inj (by omega : 0 < q.length) h2lt h2.symm
        omega
    · have heq2 : i + 1 = j :=
        tail_inj (Nat.succ_pos i) hi' (Nat.pos_of_ne_zero hj0) hj'.le h2
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj') with hlt | heqj
      · have h1' : i = j + 1 := dl_inj hi' hlt h1
        omega
      · by_cases hi0 : i = 0
        · have hlen_eq : q.length = 2 := by omega
          omega
        · have h0i : 0 < i := Nat.pos_of_ne_zero hi0
          have hle_j1 : j + 1 ≤ q.length := Nat.succ_le_of_lt hj'
          have h1' : i = j + 1 := tail_inj h0i hi'.le (Nat.succ_pos j) hle_j1 h1
          omega

private lemma map_walk_to_contractSet {D : Set V} :
    ∀ {u v : V} (p : G.Walk u v), (∀ i, 0 < i → i < p.length → p.getVert i ∉ D) →
      2 ≤ p.length →
      ∃ p' : (contractSet G D).Walk (contractSetProj D u) (contractSetProj D v),
        p'.length = p.length ∧
        ∀ i ≤ p.length, p'.getVert i = contractSetProj D (p.getVert i) := by
  intro u v p hp_not hlen
  induction p with
  | nil => simp at hlen
  | @cons a b d hab q ih =>
    rcases eq_or_ne q.length 0 with hq0 | hq0
    · simp [hq0] at hlen
    · cases q with
      | nil => simp at hq0
      | cons hbe r =>
        rename_i vmid
        by_cases hr0 : r.length = 0
        · cases r with
          | nil =>
            have hb_not : b ∉ D := hp_not 1 (by decide) (by simp)
            have hne1 : contractSetProj D a ≠ contractSetProj D b := by
              intro heq
              rw [contractSetProj_of_notMem hb_not] at heq
              by_cases ha : a ∈ D
              · simp [ha] at heq
              · rw [contractSetProj_of_notMem ha, Option.some.injEq, Subtype.ext_iff] at heq
                exact hab.ne heq
            have hne2 : contractSetProj D b ≠ contractSetProj D d := by
              intro heq
              rw [contractSetProj_of_notMem hb_not] at heq
              by_cases hd : d ∈ D
              · simp [hd] at heq
              · rw [contractSetProj_of_notMem hd, Option.some.injEq, Subtype.ext_iff] at heq
                exact hbe.ne heq
            have hadj1 : (contractSet G D).Adj (contractSetProj D a) (contractSetProj D b) :=
              map_adj_apply' hab hne1
            have hadj2 : (contractSet G D).Adj (contractSetProj D b) (contractSetProj D d) :=
              map_adj_apply' hbe hne2
            refine ⟨Walk.cons hadj1 (Walk.cons hadj2 Walk.nil), rfl, fun i hi ↦ ?_⟩
            rcases i with _ | _ | _ <;> simp
          | cons _ _ => simp at hr0
        · have hq_len : 2 ≤ (Walk.cons hbe r).length := by simp only [Walk.length_cons]; omega
          have hq_not : ∀ i, 0 < i → i < (Walk.cons hbe r).length →
              (Walk.cons hbe r).getVert i ∉ D := by
            intro i hi0 hil
            have := hp_not (i + 1) (by omega) (by simp only [Walk.length_cons] at hil ⊢; omega)
            simpa [Walk.getVert_cons_succ] using this
          obtain ⟨q', hq'len, hq'vert⟩ := ih hq_not hq_len
          have hb_not : b ∉ D := hp_not 1 (by decide) (by simp only [Walk.length_cons]; omega)
          have hne1 : contractSetProj D a ≠ contractSetProj D b := by
            intro heq
            rw [contractSetProj_of_notMem hb_not] at heq
            by_cases ha : a ∈ D
            · simp [ha] at heq
            · rw [contractSetProj_of_notMem ha, Option.some.injEq, Subtype.ext_iff] at heq
              exact hab.ne heq
          have hadj1 : (contractSet G D).Adj (contractSetProj D a) (contractSetProj D b) :=
            map_adj_apply' hab hne1
          refine ⟨Walk.cons hadj1 q', ?_, fun i hi ↦ ?_⟩
          · rw [Walk.length_cons, hq'len]; rfl
          · cases i with
            | zero => simp
            | succ j =>
              simp only [Walk.getVert_cons_succ]
              exact hq'vert j (by simp only [Walk.length_cons] at hi ⊢; omega)

private lemma contractSet_cycle_of_isDEar {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsDEar G D p) (h3 : 3 ≤ p.length) :
    ∃ p' : (contractSet G D).Walk none none,
      p'.IsCycle ∧ p'.length = p.length ∧
      s(none, contractSetProj D p.snd) ∈ p'.edges ∧
      ∀ i ≤ p.length, p'.getVert i = contractSetProj D (p.getVert i) := by
  have hp_not : ∀ i, 0 < i → i < p.length → p.getVert i ∉ D := fun i hi0 hil ↦
    hp.notMem_of_getVert hi0 hil
  obtain ⟨p'₀, hlen, hvert⟩ := map_walk_to_contractSet p hp_not (by omega)
  let p' : (contractSet G D).Walk none none :=
    p'₀.copy (contractSetProj_of_mem hp.start_mem) (contractSetProj_of_mem hp.end_mem)
  have hp'len : p'.length = p.length := by simp [p', hlen]
  have hp'vert : ∀ i ≤ p.length, p'.getVert i = contractSetProj D (p.getVert i) := by
    intro i hi; simpa [p'] using hvert i hi
  have hnodup_tail : p'.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hlen_t : p'.support.tail.length = p.length := by
      rw [List.length_tail, Walk.length_support, hp'len, Nat.add_sub_cancel]
    have hij' : p'.getVert (i + 1) = p'.getVert (j + 1) := by
      simpa [support_tail_getElem p' hi, support_tail_getElem p' hj] using hij
    rw [hp'vert (i + 1) (by omega), hp'vert (j + 1) (by omega)] at hij'
    rcases eq_or_ne (i + 1) p.length with hi_last | hi_mid <;>
      rcases eq_or_ne (j + 1) p.length with hj_last | hj_mid
    · have hij_eq : i = j := by omega
      exact Fin.ext hij_eq
    · have hj_not : p.getVert (j + 1) ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      rw [hi_last, Walk.getVert_length, contractSetProj_of_mem hp.end_mem,
        contractSetProj_of_notMem hj_not] at hij'
      simp at hij'
    · have hi_not : p.getVert (i + 1) ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      rw [hj_last, Walk.getVert_length, contractSetProj_of_mem hp.end_mem,
        contractSetProj_of_notMem hi_not] at hij'
      simp at hij'
    · have hi_not : p.getVert (i + 1) ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      have hj_not : p.getVert (j + 1) ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      rw [contractSetProj_of_notMem hi_not, contractSetProj_of_notMem hj_not,
        Option.some.injEq, Subtype.ext_iff] at hij'
      have hlen_tp : p.support.tail.length = p.length := by
        rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
      have hi_p : i < p.support.tail.length := by omega
      have hj_p : j < p.support.tail.length := by omega
      have hp_eq : p.support.tail[i]'hi_p = p.support.tail[j]'hj_p := by
        rw [support_tail_getElem p hi_p, support_tail_getElem p hj_p]
        exact hij'
      have hfin : (⟨i, hi_p⟩ : Fin p.support.tail.length) = ⟨j, hj_p⟩ :=
        List.nodup_iff_injective_getElem.mp hp.2.2.2.2.1 hp_eq
      have hv : i = j := congrArg Fin.val hfin
      exact Fin.ext hv
  have hnodup_dl : p'.support.dropLast.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hlen_d : p'.support.dropLast.length = p.length := by
      rw [List.length_dropLast, Walk.length_support, hp'len, Nat.add_sub_cancel]
    have hij' : p'.getVert i = p'.getVert j := by
      simpa [support_dropLast_getElem p' hi, support_dropLast_getElem p' hj] using hij
    rw [hp'vert i (by omega), hp'vert j (by omega)] at hij'
    rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · rfl
    · have hj_not : p.getVert j ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      rw [Walk.getVert_zero, contractSetProj_of_mem hp.start_mem,
        contractSetProj_of_notMem hj_not] at hij'
      simp at hij'
    · have hi_not : p.getVert i ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      rw [Walk.getVert_zero, contractSetProj_of_mem hp.start_mem,
        contractSetProj_of_notMem hi_not] at hij'
      simp at hij'
    · have hi_not : p.getVert i ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      have hj_not : p.getVert j ∉ D := hp.notMem_of_getVert (by omega) (by omega)
      rw [contractSetProj_of_notMem hi_not, contractSetProj_of_notMem hj_not,
        Option.some.injEq, Subtype.ext_iff] at hij'
      have hlen_dp : p.support.dropLast.length = p.length := by
        rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
      have hi_p : i < p.support.dropLast.length := by omega
      have hj_p : j < p.support.dropLast.length := by omega
      have hp_eq : p.support.dropLast[i]'hi_p = p.support.dropLast[j]'hj_p := by
        rw [support_dropLast_getElem p hi_p, support_dropLast_getElem p hj_p]
        exact hij'
      have hfin : (⟨i, hi_p⟩ : Fin p.support.dropLast.length) = ⟨j, hj_p⟩ :=
        List.nodup_iff_injective_getElem.mp hp.2.2.2.2.2.1 hp_eq
      have hv : i = j := congrArg Fin.val hfin
      exact Fin.ext hv
  have htr : p'.IsTrail := isTrail_of_tail_dropLast_nodup (by omega) hnodup_tail hnodup_dl
  have hcyc : p'.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨htr, ?_, hnodup_tail⟩
    intro heq
    have := congrArg Walk.length heq
    simp only [hp'len, Walk.length_nil] at this
    omega
  have hedge : s(none, contractSetProj D p.snd) ∈ p'.edges := by
    rw [Walk.mk_mem_edges_iff_exists]
    refine ⟨0, by omega, ?_⟩
    rw [hp'vert 0 (by omega), hp'vert 1 (by omega), Walk.getVert_zero,
      contractSetProj_of_mem hp.start_mem, getVert_one_eq_snd]
  exact ⟨p', hcyc, hp'len, hedge, hp'vert⟩

private lemma lift_contractSet_cycle_to_isDEar {D : Set V} {u x : V} (hu : u ∈ D) (hx : x ∉ D)
    (hux : G.Adj u x) {c : (contractSet G D).Walk none none} (hc : c.IsCycle)
    (hsnd : c.snd = some ⟨x, hx⟩) :
    ∃ (v : V) (q : G.Walk u v), IsDEar G D q ∧ s(u, x) ∈ q.edges ∧ q.length = c.length := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hget_ne_none : ∀ i, 0 < i → i < c.length → ∃ y : {z : V // z ∉ D}, c.getVert i = some y := by
    intro i hi0 hil
    cases hci : c.getVert i with
    | none =>
      exfalso
      have hlen_t : c.support.tail.length = c.length := by
        rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
      have hi1 : i - 1 < c.support.tail.length := by omega
      have hl1 : c.length - 1 < c.support.tail.length := by omega
      have hget : c.support.tail[i - 1]'hi1 = c.support.tail[c.length - 1]'hl1 := by
        rw [support_tail_getElem c hi1, support_tail_getElem c hl1,
          show i - 1 + 1 = i by omega, show c.length - 1 + 1 = c.length by omega,
          Walk.getVert_length, hci]
      have hfin : (⟨i - 1, hi1⟩ : Fin c.support.tail.length) = ⟨c.length - 1, hl1⟩ :=
        List.nodup_iff_injective_getElem.mp hc.support_nodup hget
      have hv : i - 1 = c.length - 1 := congrArg Fin.val hfin
      omega
    | some y => exact ⟨y, rfl⟩
  let lastVert : V :=
    match hpen : c.getVert (c.length - 1) with
    | none => u
    | some y => Classical.choose ((contractSet_adj_iff D (some y) none).mp (by
        have hadj := c.adj_penultimate hc.not_nil
        change (contractSet G D).Adj (c.getVert (c.length - 1)) none at hadj
        rwa [hpen] at hadj))
  let vertVal (i : ℕ) : V :=
    if i = 0 then u
    else if i = c.length then lastVert
    else
      match c.getVert i with
      | none => u
      | some y => y.1
  have hvert_zero : vertVal 0 = u := by simp [vertVal]
  have hvert_one : vertVal 1 = x := by
    have h1 : (1 : ℕ) ≠ 0 := by decide
    have h1l : (1 : ℕ) ≠ c.length := by omega
    have hget1 : c.getVert 1 = some ⟨x, hx⟩ := by rw [getVert_one_eq_snd, hsnd]
    simp [vertVal, h1, h1l, hget1]
  have hvert_mid (k : ℕ) (hk0 : k ≠ 0) (hkl : k ≠ c.length) :
      vertVal k = match c.getVert k with | none => u | some y => y.1 := by
    simp [vertVal, hk0, hkl]
  have hvert_last : vertVal c.length = lastVert := by
    simp [vertVal, show c.length ≠ 0 by omega]
  have hpen_spec : lastVert ∈ D ∧
      ∀ y : {z : V // z ∉ D}, c.getVert (c.length - 1) = some y → G.Adj y.1 lastVert := by
    obtain ⟨y₀, hy₀⟩ := hget_ne_none (c.length - 1) (by omega) (by omega)
    dsimp only [lastVert]
    split
    · next hnone => rw [hy₀] at hnone; simp at hnone
    · next y' hy' =>
      have hspec := Classical.choose_spec ((contractSet_adj_iff D (some y') none).mp (by
        have hadj := c.adj_penultimate hc.not_nil
        change (contractSet G D).Adj (c.getVert (c.length - 1)) none at hadj
        rwa [hy'] at hadj))
      refine ⟨hspec.1, fun y hy ↦ ?_⟩
      have hy_eq : y = y' := Option.some.inj (hy.symm.trans hy')
      subst hy_eq
      exact hspec.2
  have hvert_last_mem : vertVal c.length ∈ D := by
    rw [hvert_last]
    exact hpen_spec.1
  have hvert_mid_not : ∀ i, 0 < i → i < c.length → vertVal i ∉ D := by
    intro i hi0 hil
    obtain ⟨y, hy⟩ := hget_ne_none i hi0 hil
    rw [hvert_mid i (by omega) (by omega), hy]
    exact y.2
  have hvert_adj : ∀ i, i < c.length → G.Adj (vertVal i) (vertVal (i + 1)) := by
    intro i hil
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hvert_zero, hvert_one]; exact hux
    · rcases eq_or_ne (i + 1) c.length with hil1 | hil1
      · rw [hil1]
        obtain ⟨y, hy⟩ := hget_ne_none i (by omega) hil
        have hi_eq : i = c.length - 1 := by omega
        rw [hvert_mid i hi0 (by omega), hy, hvert_last]
        exact hpen_spec.2 y (hi_eq ▸ hy)
      · obtain ⟨y₁, hy₁⟩ := hget_ne_none i (by omega) hil
        obtain ⟨y₂, hy₂⟩ := hget_ne_none (i + 1) (by omega) (by omega)
        have hadj := c.adj_getVert_succ hil
        rw [hy₁, hy₂, contractSet_adj_iff] at hadj
        rw [hvert_mid i hi0 (by omega), hvert_mid (i + 1) (by omega) hil1, hy₁, hy₂]
        exact hadj
  let l : List V := (List.range (c.length + 1)).map vertVal
  have hl_ne : l ≠ [] := by simp [l]
  have hl_len : l.length = c.length + 1 := by simp [l]
  have hl_get (k : ℕ) (hk : k < l.length) : l[k]'hk = vertVal k := by
    simp only [l, List.length_map, List.length_range] at hk ⊢
    simp [List.getElem_map, List.getElem_range]
  have hl_chain : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hil : i < c.length := by simp only [hl_len] at hi; omega
    rw [hl_get i _, hl_get (i + 1) _]
    exact hvert_adj i hil
  have hl_head : l.head hl_ne = u := by
    rw [List.head_eq_getElem, hl_get 0 _, hvert_zero]
  let q₀ := Walk.ofSupport l hl_ne hl_chain
  let v := l.getLast hl_ne
  have hv_eq : v = vertVal c.length := by
    change l.getLast hl_ne = vertVal c.length
    rw [List.getLast_eq_getElem]
    simpa [hl_len] using hl_get c.length (by omega)
  let q : G.Walk u v := q₀.copy hl_head rfl
  have hq_supp : q.support = l := by simp [q, q₀]
  have hq_len : q.length = c.length := by
    have := q.length_support
    rw [hq_supp, hl_len] at this
    omega
  have hq_vert : ∀ j ≤ c.length, q.getVert j = vertVal j := by
    intro j hj
    rw [q.getVert_eq_support_getElem (by omega)]
    have hj' : j < l.length := by omega
    simpa [hq_supp] using hl_get j hj'
  have hq_inj_mid : ∀ a b, 0 < a → a < c.length → 0 < b → b < c.length →
      vertVal a = vertVal b → a = b := by
    intro a b ha0 hal hb0 hbl heq
    obtain ⟨ya, hya⟩ := hget_ne_none a ha0 hal
    obtain ⟨yb, hyb⟩ := hget_ne_none b hb0 hbl
    rw [hvert_mid a (by omega) (by omega), hvert_mid b (by omega) (by omega), hya, hyb] at heq
    have hcy : c.getVert a = c.getVert b := by rw [hya, hyb]; congr 1; exact Subtype.ext heq
    exact hc.getVert_injOn' (by simp; omega) (by simp; omega) hcy
  have hq_tail : q.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hlen_t : q.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support, hq_len, Nat.add_sub_cancel]
    have hab' : q.getVert (a + 1) = q.getVert (b + 1) := by
      simpa [support_tail_getElem q ha, support_tail_getElem q hb] using hab
    rw [hq_vert (a + 1) (by omega), hq_vert (b + 1) (by omega)] at hab'
    rcases eq_or_ne (a + 1) c.length with ha_last | ha_mid <;>
      rcases eq_or_ne (b + 1) c.length with hb_last | hb_mid
    · have : a = b := by omega
      exact Fin.ext this
    · exact absurd (hab' ▸ ha_last ▸ hvert_last_mem) (hvert_mid_not (b + 1) (by omega) (by omega))
    · exact absurd (hab'.symm ▸ hb_last ▸ hvert_last_mem)
        (hvert_mid_not (a + 1) (by omega) (by omega))
    · have h := hq_inj_mid (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) hab'
      have : a = b := by omega
      exact Fin.ext this
  have hq_dl : q.support.dropLast.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hlen_d : q.support.dropLast.length = c.length := by
      rw [List.length_dropLast, Walk.length_support, hq_len, Nat.add_sub_cancel]
    have hab' : q.getVert a = q.getVert b := by
      simpa [support_dropLast_getElem q ha, support_dropLast_getElem q hb] using hab
    rw [hq_vert a (by omega), hq_vert b (by omega)] at hab'
    rcases eq_or_ne a 0 with rfl | ha0 <;> rcases eq_or_ne b 0 with rfl | hb0
    · rfl
    · exact absurd (hab' ▸ hvert_zero ▸ hu) (hvert_mid_not b (by omega) (by omega))
    · exact absurd (hab'.symm ▸ hvert_zero ▸ hu) (hvert_mid_not a (by omega) (by omega))
    · exact Fin.ext (hq_inj_mid a b (by omega) (by omega) (by omega) (by omega) hab')
  have hq_tr : q.IsTrail := isTrail_of_tail_dropLast_nodup (by omega) hq_tail hq_dl
  have hq_int : ∀ z ∈ q.support, z ∈ D → z = u ∨ z = v := by
    intro z hz hzD
    rw [Walk.mem_support_iff_exists_getVert] at hz
    obtain ⟨i, hzi, hil⟩ := hz
    rw [hq_len] at hil
    rw [← hzi, hq_vert i hil] at hzD ⊢
    rcases eq_or_ne i 0 with rfl | hi0
    · exact .inl hvert_zero
    · rcases eq_or_ne i c.length with rfl | hil'
      · exact .inr hv_eq.symm
      · exact absurd hzD (hvert_mid_not i (by omega) (by omega))
  have hq_de : IsDEar G D q :=
    ⟨hu, hv_eq ▸ hvert_last_mem, Walk.not_nil_iff_lt_length.mpr (by omega),
      hq_tr, hq_tail, hq_dl, hq_int⟩
  have hq_edge : s(u, x) ∈ q.edges := by
    rw [Walk.mk_mem_edges_iff_exists]
    refine ⟨0, by omega, ?_⟩
    rw [hq_vert 0 (by omega), hq_vert 1 (by omega), hvert_zero, hvert_one]
  exact ⟨v, q, hq_de, hq_edge, hq_len⟩

private lemma contractSet_cycle_shortest {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestDEarAtFirst G D p) (h3 : 3 ≤ p.length)
    {c : (contractSet G D).Walk none none} (hc : c.IsCycle)
    (hvert : ∀ i ≤ p.length, c.getVert i = contractSetProj D (p.getVert i))
    (hclen : c.length = p.length) :
    c.toSubgraph.IsIsometric := by
  classical
  have he : s(none, contractSetProj D p.snd) ∈ c.edges := by
    rw [Walk.mk_mem_edges_iff_exists]
    refine ⟨0, by omega, ?_⟩
    rw [hvert 0 (by omega), hvert 1 (by omega), Walk.getVert_zero,
      contractSetProj_of_mem hp.1.start_mem, getVert_one_eq_snd]
  refine isIsometric_of_shortest_cycle_mem_edges hc he fun w c' hc' he' ↦ ?_
  have hnone_mem : none ∈ c'.support := by
    simpa using c'.fst_mem_support_of_mem_edges he'
  let c'' : (contractSet G D).Walk none none := c'.rotate none hnone_mem
  have hc'' : c''.IsCycle := hc'.rotate hnone_mem
  have hc''_len : c''.length = c'.length := Walk.length_rotate c' none hnone_mem
  have he'' : s(none, contractSetProj D p.snd) ∈ c''.edges :=
    (c'.rotate_edges none hnone_mem).mem_iff.mpr he'
  have hsnd_not : p.snd ∉ D := hp.1.snd_notMem_of_two_le_length (by omega)
  have hux : G.Adj u p.snd := p.adj_snd hp.1.not_nil
  obtain ⟨c₃, hc₃, hsnd₃, hc₃len⟩ :=
    isCycle_orient_snd_of_mem_edges hc'' (contractSetProj_of_notMem hsnd_not ▸ he'')
  obtain ⟨_, q, hq_de, hq_edge, hq_len⟩ :=
    lift_contractSet_cycle_to_isDEar hp.1.start_mem hsnd_not hux hc₃ hsnd₃
  have hle := hp.2 hq_de hq_edge
  omega

private lemma walk_in_cycle_dist_to_start {W : Type*} {H : SimpleGraph W} {r : W}
    {c : H.Walk r r} (hc : c.IsCycle) :
    ∀ {x y : c.toSubgraph.verts} (w : c.toSubgraph.coe.Walk x y)
      (a b : ℕ), a ≤ c.length → b ≤ c.length → c.getVert a = x.1 → c.getVert b = y.1 →
      min b (c.length - b) ≤ min a (c.length - a) + w.length := by
  intro x y w
  have hc0l : c.getVert c.length = c.getVert 0 := by rw [Walk.getVert_length, Walk.getVert_zero]
  induction w with
  | nil =>
    intro a b ha hb hxa hyb
    have hxy : c.getVert a = c.getVert b := hxa.trans hyb.symm
    rcases eq_or_ne a c.length with rfl | hal
    · rcases eq_or_ne b c.length with rfl | hbl
      · simp
      · have hb0 : 0 = b := hc.getVert_injOn' (by simp) (by simp; omega) (hc0l.symm.trans hxy)
        subst hb0; simp
    · rcases eq_or_ne b c.length with rfl | hbl
      · have ha0 : a = 0 := hc.getVert_injOn' (by simp; omega) (by simp) (hxy.trans hc0l)
        subst ha0; simp
      · have hab : a = b := hc.getVert_injOn' (by simp; omega) (by simp; omega) hxy
        subst hab; exact Nat.le_add_right _ _
  | @cons x z y hxz w' ih =>
    intro a b ha hb hxa hyb
    have hmem : s(x.1, z.1) ∈ c.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hxz
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
    have hstep {i j : ℕ} (hi : i ≤ c.length) (hj : j ≤ c.length)
        (hi_eq : c.getVert i = c.getVert k) (hj_eq : c.getVert j = c.getVert (k + 1)) :
        min j (c.length - j) ≤ min i (c.length - i) + 1 ∧
        min i (c.length - i) ≤ min j (c.length - j) + 1 := by
      have hik : i = k ∨ (i = c.length ∧ k = 0) := by
        rcases eq_or_ne i c.length with rfl | hil
        · exact .inr ⟨rfl, (hc.getVert_injOn' (by simp) (by simp; omega)
            (hc0l.symm.trans hi_eq)).symm⟩
        · exact .inl (hc.getVert_injOn' (by simp; omega) (by simp; omega) hi_eq)
      have hjk : j = k + 1 ∨ (j = 0 ∧ k + 1 = c.length) := by
        rcases eq_or_ne (k + 1) c.length with hk1 | hk1
        · have hj0' : c.getVert j = c.getVert 0 := hj_eq.trans (hk1 ▸ hc0l)
          rcases eq_or_ne j c.length with rfl | hjl
          · exact .inl (by omega)
          · exact .inr ⟨hc.getVert_injOn' (by simp; omega) (by simp) hj0', hk1⟩
        · rcases eq_or_ne j c.length with rfl | hjl
          · have hk1_0 : 0 = k + 1 :=
              hc.getVert_injOn' (by simp) (by simp; omega) (hc0l.symm.trans hj_eq)
            omega
          · exact .inl (hc.getVert_injOn' (by simp; omega) (by simp; omega) hj_eq)
      rcases hik with rfl | ⟨rfl, rfl⟩ <;> rcases hjk with rfl | ⟨rfl, hk1⟩ <;> omega
    rcases Sym2.eq_iff.mp heq with ⟨hkx, hk1z⟩ | ⟨hkz, hk1x⟩
    · have ih' := ih (k + 1) b (by omega) hb hk1z hyb
      have hst := (hstep ha (by omega) (hxa.trans hkx.symm) rfl).1
      rw [Walk.length_cons]
      omega
    · have ih' := ih k b (by omega) hb hkz hyb
      have hst := (hstep (by omega) ha rfl (hxa.trans hk1x.symm)).2
      rw [Walk.length_cons]
      omega

private lemma isShortestDEarAtFirst_min_le_edistToSet {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestDEarAtFirst G D p) :
    ∀ i ≤ p.length, (min i (p.length - i) : ℕ∞) ≤ G.edistToSet (p.getVert i) D := by
  intro i hi
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases eq_or_ne i p.length with rfl | hil
    · simp
    · rcases Nat.lt_or_ge p.length 3 with hlt3 | hge3
      · have hp2 : p.length = 2 := by have := hp.1.length_pos; omega
        have hi1 : i = 1 := by omega
        subst hi1
        rw [hp2]
        simp only [Nat.cast_one]
        have hx_not : p.getVert 1 ∉ D := hp.1.notMem_of_getVert (by decide) (by omega)
        rw [edistToSet_def, le_iInf_iff]
        intro y
        rw [le_iInf_iff]
        intro hy
        exact Order.one_le_iff_pos.mpr (edist_pos_of_ne (fun heq ↦ hx_not (heq ▸ hy)))
      · obtain ⟨c, hc, hclen, _, hvert⟩ := contractSet_cycle_of_isDEar hp.1 hge3
        have hiso : c.toSubgraph.IsIsometric :=
          contractSet_cycle_shortest hp hge3 hc hvert hclen
        have hx_not : p.getVert i ∉ D := hp.1.notMem_of_getVert (by omega) (by omega)
        rw [← edist_contractSet_none_eq_edistToSet hx_not]
        have hc_i : c.getVert i = some ⟨p.getVert i, hx_not⟩ := by
          rw [hvert i hi, contractSetProj_of_notMem hx_not]
        have hc_0 : c.getVert 0 = none := Walk.getVert_zero c
        have hc_mem_i : some ⟨p.getVert i, hx_not⟩ ∈ c.toSubgraph.verts := by
          rw [Walk.mem_verts_toSubgraph, ← hc_i]
          exact c.getVert_mem_support i
        have hc_mem_0 : (none : Option {x : V // x ∉ D}) ∈ c.toSubgraph.verts :=
          c.start_mem_verts_toSubgraph
        have hiso_xy := hiso.edist_eq ⟨some ⟨p.getVert i, hx_not⟩, hc_mem_i⟩ ⟨none, hc_mem_0⟩
        rw [← hiso_xy, edist_eq_sInf, le_sInf_iff]
        rintro d ⟨w, rfl⟩
        have hrev := walk_in_cycle_dist_to_start hc w.reverse 0 i (by omega : 0 ≤ c.length)
          (by omega : i ≤ c.length) hc_0 hc_i
        rw [Walk.length_reverse, hclen] at hrev
        exact Nat.cast_le.mpr (by simpa using hrev)

private lemma isAcceptableDEar_min_le_edistToSet {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsAcceptableDEar G D p) :
    ∀ i ≤ p.length, (min i (p.length - i) : ℕ∞) ≤ G.edistToSet (p.getVert i) D := by
  rcases hp with hp1 | hp2
  · exact isShortestDEarAtFirst_min_le_edistToSet hp1
  · intro i hi
    have hrev := isShortestDEarAtFirst_min_le_edistToSet hp2 (p.length - i)
      (by rw [Walk.length_reverse]; omega)
    have hgv : p.reverse.getVert (p.length - i) = p.getVert i :=
      (Walk.getVert_reverse p (i := p.length - i)).trans (congrArg p.getVert (by omega))
    rw [hgv, Walk.length_reverse] at hrev
    have h1 : (p.length : ℕ∞) - (i : ℕ∞) = ((p.length - i : ℕ) : ℕ∞) :=
      (ENat.natCast_sub p.length i).symm
    have h2 : (p.length : ℕ∞) - ((p.length - i : ℕ) : ℕ∞) = (i : ℕ∞) := by
      rw [← ENat.natCast_sub, show p.length - (p.length - i) = i by omega]
    rw [h2, min_comm] at hrev
    rw [h1]
    exact hrev

private lemma edistToSet_subgraph_le_min_takeUntil_dropUntil [DecidableEq V] {D : Set V}
    {u v : V} {p : G.Walk u v} (hp : IsDEar G D p) {x : V} (hx : x ∈ p.support) :
    p.toSubgraph.coe.edistToSet ⟨x, p.mem_verts_toSubgraph.mpr hx⟩
        {z : p.toSubgraph.verts | z.1 ∈ D} ≤
      (min (p.takeUntil x hx).length (p.dropUntil x hx).length : ℕ) := by
  have hx_mem := p.mem_verts_toSubgraph.mpr hx
  have hu_mem : u ∈ p.toSubgraph.verts := p.start_mem_verts_toSubgraph
  have hv_mem : v ∈ p.toSubgraph.verts := p.end_mem_verts_toSubgraph
  have h1 : p.toSubgraph.coe.edistToSet ⟨x, hx_mem⟩ {z : p.toSubgraph.verts | z.1 ∈ D} ≤
      (p.takeUntil x hx).length := by
    have hle_sub : (p.takeUntil x hx).toSubgraph ≤ p.toSubgraph := by
      have hspec := congrArg Walk.toSubgraph (Walk.take_spec p hx)
      rw [Walk.toSubgraph_append] at hspec
      exact hspec ▸ le_sup_left
    let w : p.toSubgraph.coe.Walk ⟨u, hu_mem⟩ ⟨x, hx_mem⟩ :=
      (p.takeUntil x hx).mapToSubgraph.map (Subgraph.inclusion hle_sub)
    calc p.toSubgraph.coe.edistToSet ⟨x, hx_mem⟩ {z : p.toSubgraph.verts | z.1 ∈ D}
        ≤ p.toSubgraph.coe.edist ⟨x, hx_mem⟩ ⟨u, hu_mem⟩ := edistToSet_le_of_mem hp.start_mem
      _ = p.toSubgraph.coe.edist ⟨u, hu_mem⟩ ⟨x, hx_mem⟩ := edist_comm
      _ ≤ w.length := w.edist_le
      _ = (p.takeUntil x hx).length :=
          congrArg Nat.cast ((Walk.length_map _ _).trans (length_mapToSubgraph _))
  have h2 : p.toSubgraph.coe.edistToSet ⟨x, hx_mem⟩ {z : p.toSubgraph.verts | z.1 ∈ D} ≤
      (p.dropUntil x hx).length := by
    have hle_sub : (p.dropUntil x hx).toSubgraph ≤ p.toSubgraph := by
      have hspec := congrArg Walk.toSubgraph (Walk.take_spec p hx)
      rw [Walk.toSubgraph_append] at hspec
      exact hspec ▸ le_sup_right
    let w : p.toSubgraph.coe.Walk ⟨x, hx_mem⟩ ⟨v, hv_mem⟩ :=
      (p.dropUntil x hx).mapToSubgraph.map (Subgraph.inclusion hle_sub)
    calc p.toSubgraph.coe.edistToSet ⟨x, hx_mem⟩ {z : p.toSubgraph.verts | z.1 ∈ D}
        ≤ p.toSubgraph.coe.edist ⟨x, hx_mem⟩ ⟨v, hv_mem⟩ := edistToSet_le_of_mem hp.end_mem
      _ ≤ w.length := w.edist_le
      _ = (p.dropUntil x hx).length :=
          congrArg Nat.cast ((Walk.length_map _ _).trans (length_mapToSubgraph _))
  exact le_min h1 h2

private lemma min_takeUntil_dropUntil_le_edistToSet [DecidableEq V] {D : Set V}
    {u v : V} {p : G.Walk u v} (hp : IsAcceptableDEar G D p) {x : V} (hx : x ∈ p.support) :
    (min (p.takeUntil x hx).length (p.dropUntil x hx).length : ℕ∞) ≤ G.edistToSet x D := by
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hxv : x = v
    · subst hxv
      have hlen_d : (p.dropUntil x hx).length = 0 := by
        have hpath := hp.isDEar.isPath (Ne.symm hxu)
        rw [Walk.length_dropUntil]
        have hl : p.length < p.support.length := by rw [Walk.length_support]; omega
        have hget : p.support[p.length]'hl = x := by
          rw [← p.getVert_eq_support_getElem le_rfl, Walk.getVert_length]
        have hidx : p.support.idxOf x = p.length := by
          have := List.Nodup.idxOf_getElem hpath.support_nodup p.length hl
          rwa [hget] at this
        rw [hidx, Nat.sub_self]
      rw [hlen_d]; simp
    · rw [Walk.mem_support_iff_exists_getVert] at hx
      obtain ⟨i, hxi, hil⟩ := hx
      have hi0 : 0 < i := by
        rcases eq_or_ne i 0 with rfl | _
        · simp only [Walk.getVert_zero] at hxi; exact (hxu hxi.symm).elim
        · omega
      have hil' : i < p.length := by
        rcases eq_or_ne i p.length with rfl | _
        · simp only [Walk.getVert_length] at hxi; exact (hxv hxi.symm).elim
        · omega
      have hidx : p.support.idxOf x = i := by
        rw [← hxi]
        have hdl := hp.isDEar.2.2.2.2.2.1
        have hlen_d : p.support.dropLast.length = p.length := by
          rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
        have hi_dl : i < p.support.dropLast.length := by omega
        have hget_dl : p.support.dropLast[i]'hi_dl = p.getVert i :=
          support_dropLast_getElem p hi_dl
        have hidx_dl : p.support.dropLast.idxOf (p.getVert i) = i := by
          rw [← hget_dl]; exact List.Nodup.idxOf_getElem hdl i hi_dl
        have hspec_dl : p.support = p.support.dropLast ++ [v] := by
          have h := List.dropLast_concat_getLast (Walk.support_ne_nil p)
          rw [p.getLast_support] at h
          exact h.symm
        rw [hspec_dl, List.idxOf_append_of_mem (by rw [← hget_dl]; exact List.getElem_mem hi_dl),
          hidx_dl]
      rw [Walk.length_takeUntil, Walk.length_dropUntil, hidx, ← hxi]
      exact isAcceptableDEar_min_le_edistToSet hp i hil

/-- Metric preservation for acceptable `D`-ears (Lemma 2): for every vertex `x`
along an acceptable `D`-ear `p`, the ambient extended distance `G.edistToSet x D` equals the
extended distance to `D ∩ p` within the subgraph `p.toSubgraph`. -/
theorem IsAcceptableDEar.edistToSet_eq_toSubgraph {D : Set V} {u v : V} {p : G.Walk u v}
    (hp : IsAcceptableDEar G D p) {x : V} (hx : x ∈ p.support) :
    p.toSubgraph.coe.edistToSet ⟨x, p.mem_verts_toSubgraph.mpr hx⟩
        {z : p.toSubgraph.verts | z.1 ∈ D} =
      G.edistToSet x D := by
  classical
  refine le_antisymm ?_ ?_
  · exact (edistToSet_subgraph_le_min_takeUntil_dropUntil hp.isDEar hx).trans
      (min_takeUntil_dropUntil_le_edistToSet hp hx)
  · rw [edistToSet_def, edistToSet_def, le_iInf_iff]
    rintro ⟨z, hz_mem⟩
    rw [le_iInf_iff]
    intro hzD
    exact (iInf₂_le z hzD).trans (p.toSubgraph.hom.edist_le
      ⟨x, p.mem_verts_toSubgraph.mpr hx⟩ ⟨z, hz_mem⟩)

/-- Explicit evaluation of `G.edistToSet x D` along an acceptable `D`-ear `p` as the minimum of
the prefix length `(p.takeUntil x hx).length` and suffix length `(p.dropUntil x hx).length`. -/
theorem IsAcceptableDEar.edistToSet_eq_min_takeUntil_dropUntil [DecidableEq V] {D : Set V}
    {u v : V} {p : G.Walk u v} (hp : IsAcceptableDEar G D p) {x : V} (hx : x ∈ p.support) :
    G.edistToSet x D =
      (min (p.takeUntil x hx).length (p.dropUntil x hx).length : ℕ) := by
  refine le_antisymm ?_ (min_takeUntil_dropUntil_le_edistToSet hp hx)
  have hhom : G.edistToSet x D ≤
      p.toSubgraph.coe.edistToSet ⟨x, p.mem_verts_toSubgraph.mpr hx⟩
        {z : p.toSubgraph.verts | z.1 ∈ D} := by
    rw [edistToSet_def, edistToSet_def, le_iInf_iff]
    rintro ⟨z, hz_mem⟩
    rw [le_iInf_iff]
    intro hzD
    exact (iInf₂_le z hzD).trans (p.toSubgraph.hom.edist_le
      ⟨x, p.mem_verts_toSubgraph.mpr hx⟩ ⟨z, hz_mem⟩)
  exact hhom.trans (edistToSet_subgraph_le_min_takeUntil_dropUntil hp.isDEar hx)

/-- If `D` is a `k`-step dominating set in `G`, then every acceptable `D`-ear has length at most
`2 * k + 1`. -/
theorem IsAcceptableDEar.length_le_two_mul_add_one_of_isStepDominating {D : Set V} {k : ℕ}
    (hD : G.IsStepDominatingSet k D) {u v : V} {p : G.Walk u v} (hp : IsAcceptableDEar G D p) :
    p.length ≤ 2 * k + 1 := by
  have hmid := isAcceptableDEar_min_le_edistToSet hp (p.length / 2) (Nat.div_le_self _ _)
  have hle_div : p.length / 2 ≤ p.length - p.length / 2 := by omega
  have hmin : min ((p.length / 2 : ℕ) : ℕ∞) ((p.length - p.length / 2 : ℕ) : ℕ∞) =
      ((p.length / 2 : ℕ) : ℕ∞) :=
    min_eq_left (Nat.cast_le.mpr hle_div)
  have hle : ((p.length / 2 : ℕ) : ℕ∞) ≤ k := by
    calc ((p.length / 2 : ℕ) : ℕ∞)
        = min ((p.length / 2 : ℕ) : ℕ∞) ((p.length - p.length / 2 : ℕ) : ℕ∞) := hmin.symm
      _ ≤ G.edistToSet (p.getVert (p.length / 2)) D := hmid
      _ ≤ k := isStepDominatingSet_iff.mp hD _
  rw [Nat.cast_le] at hle
  omega

/-- In a finite bridgeless graph `G`, every acceptable `D`-ear has length at most `iso G`. -/
theorem IsAcceptableDEar.length_le_iso_of_isBridgeless [Finite V] (hG : IsBridgeless G)
    {D : Set V} {u v : V} {p : G.Walk u v} (hp : IsAcceptableDEar G D p) :
    p.length ≤ iso G := by
  classical
  have aux {a b : V} {q : G.Walk a b} (hq : IsShortestDEarAtFirst G D q) : q.length ≤ iso G := by
    have hadj : G.Adj a q.snd := q.adj_snd hq.1.not_nil
    obtain ⟨c₀, hc₀, he₀⟩ := hG.exists_cycle_of_adj hadj
    obtain ⟨w, c, hc, hec, hiso, _⟩ := exists_shortest_isCycle_of_mem_edges ⟨a, c₀, hc₀, he₀⟩
    have ha_mem : a ∈ c.support := c.fst_mem_support_of_mem_edges hec
    let c' := c.rotate a ha_mem
    have hc' : c'.IsCycle := hc.rotate ha_mem
    have hec' : s(a, q.snd) ∈ c'.edges := (c.rotate_edges a ha_mem).mem_iff.mpr hec
    obtain ⟨z, ear, hear_de, hear_e, hear_le⟩ :=
      exists_isDEar_of_cycle_mem_edges hq.1.start_mem hc' hec'
    have hle_ear : q.length ≤ ear.length := hq.2 hear_de hear_e
    have hc'_len : c'.length = c.length := Walk.length_rotate c a ha_mem
    exact hle_ear.trans (hear_le.trans (hc'_len ▸ cycle_length_le_iso hc hiso))
  rcases hp with hp1 | hp2
  · exact aux hp1
  · simpa using aux hp2

end AcceptableEar

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In `cycleGraph 5`, the canonical $5$-cycle `cycleGraph.cycle 2` is isometric. -/
theorem cycleGraph_five_shortest_isCycle_isometric :
    (cycleGraph.cycle 2).toSubgraph.IsIsometric := by
  have hc : (cycleGraph.cycle 2).IsCycle := cycleGraph.isCycle_cycle (n := 2)
  have he : s((0 : Fin 5), (4 : Fin 5)) ∈ (cycleGraph.cycle 2).edges := by
    rw [Walk.mk_mem_edges_iff_exists]
    refine ⟨0, by simp, ?_⟩
    have h0 : (cycleGraph.cycle 2).getVert 0 = 0 := Walk.getVert_zero _
    have h1 : (cycleGraph.cycle 2).getVert 1 = 4 := by
      apply Fin.ext
      rw [cycleGraph.getVert_cycle (by omega)]
      decide
    rw [h0, h1]
  refine isIsometric_of_shortest_cycle_mem_edges hc he fun v c' hc' _ ↦ ?_
  have h5 : (cycleGraph.cycle 2).length = 5 := by simp
  rw [h5]
  by_contra! hlt
  have h3 : 3 ≤ c'.length := hc'.three_le_length
  have hc4 : c'.length = 4 ∨ c'.length = 3 := by omega
  rcases hc4 with h4 | h3'
  · have h0 : c'.getVert 0 = v := c'.getVert_zero
    have ha01 : (cycleGraph 5).Adj (c'.getVert 0) (c'.getVert 1) := c'.adj_getVert_succ (by omega)
    have ha12 : (cycleGraph 5).Adj (c'.getVert 1) (c'.getVert 2) := c'.adj_getVert_succ (by omega)
    have ha23 : (cycleGraph 5).Adj (c'.getVert 2) (c'.getVert 3) := c'.adj_getVert_succ (by omega)
    have ha34 : (cycleGraph 5).Adj (c'.getVert 3) (c'.getVert 4) := c'.adj_getVert_succ (by omega)
    have h4v : c'.getVert 4 = v := by rw [← h4, Walk.getVert_length]
    have hne02 : c'.getVert 0 ≠ c'.getVert 2 :=
      fun heq ↦ by have := hc'.getVert_injOn' (by simp) (by simp; omega) heq; omega
    have hne13 : c'.getVert 1 ≠ c'.getVert 3 :=
      fun heq ↦ by have := hc'.getVert_injOn' (by simp; omega) (by simp; omega) heq; omega
    rw [h0] at ha01 hne02
    rw [h4v] at ha34
    have hsub : ∀ v0 v1 v2 v3 : Fin 5,
        (cycleGraph 5).Adj v0 v1 → (cycleGraph 5).Adj v1 v2 → (cycleGraph 5).Adj v2 v3 →
        (cycleGraph 5).Adj v3 v0 → v0 ≠ v2 → v1 ≠ v3 → False := by decide
    exact hsub v (c'.getVert 1) (c'.getVert 2) (c'.getVert 3) ha01 ha12 ha23 ha34 hne02 hne13
  · have ha01 : (cycleGraph 5).Adj (c'.getVert 0) (c'.getVert 1) := c'.adj_getVert_succ (by omega)
    have ha12 : (cycleGraph 5).Adj (c'.getVert 1) (c'.getVert 2) := c'.adj_getVert_succ (by omega)
    have ha23 : (cycleGraph 5).Adj (c'.getVert 2) (c'.getVert 3) := c'.adj_getVert_succ (by omega)
    have h0v : c'.getVert 0 = v := c'.getVert_zero
    have h3v : c'.getVert 3 = v := (congrArg c'.getVert h3').symm.trans c'.getVert_length
    rw [h0v] at ha01
    rw [h3v] at ha23
    have hsub : ∀ v0 v1 v2 : Fin 5,
        (cycleGraph 5).Adj v0 v1 → (cycleGraph 5).Adj v1 v2 → (cycleGraph 5).Adj v2 v0 →
        False := by decide
    exact hsub v (c'.getVert 1) (c'.getVert 2) ha01 ha12 ha23

/-- Negative sharpness witness: adding the chord `s(0, 2)` to `cycleGraph 4` produces a graph in
which the $4$-cycle `0 - 1 - 2 - 3 - 0` is not isometric. -/
theorem chorded_four_cycle_not_isIsometric :
    let G : SimpleGraph (Fin 4) :=
      cycleGraph 4 ⊔ SimpleGraph.fromRel fun a b : Fin 4 ↦ a = 0 ∧ b = 2
    ∃ c : G.Walk 0 0, c.IsCycle ∧ c.length = 4 ∧ ¬ c.toSubgraph.IsIsometric := by
  intro G
  have h01 : G.Adj 0 1 := Or.inl (by decide)
  have h12 : G.Adj 1 2 := Or.inl (by decide)
  have h23 : G.Adj 2 3 := Or.inl (by decide)
  have h30 : G.Adj 3 0 := Or.inl (by decide)
  let c : G.Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · change ([s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)] : List (Sym2 (Fin 4))).Nodup
      decide
    · change ([(1 : Fin 4), 2, 3, 0] : List (Fin 4)).Nodup
      decide
  refine ⟨c, hc, rfl, fun hiso ↦ ?_⟩
  have h02G : G.Adj 0 2 := Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hmem0 : (0 : Fin 4) ∈ c.toSubgraph.verts := c.start_mem_verts_toSubgraph
  have hmem2 : (2 : Fin 4) ∈ c.toSubgraph.verts := by simp [c]
  have hed := hiso.edist_eq ⟨0, hmem0⟩ ⟨2, hmem2⟩
  have hG1 : G.edist 0 2 = 1 := edist_eq_one_iff_adj.mpr h02G
  rw [hG1, edist_eq_one_iff_adj] at hed
  have hadj : c.toSubgraph.Adj 0 2 := hed
  rw [Walk.adj_toSubgraph_iff_mem_edges] at hadj
  simp [c] at hadj

/-- Concrete acceptable `D`-ear witness in `C₅`: for `D = {0, 2}`, the path `(0, 4, 3, 2)` of
length `3` is an acceptable `D`-ear whose vertex `4` has ambient and subgraph distance `1` to `D`.
-/
theorem cycleGraph_five_acceptableDEar_witness :
    let D : Set (Fin 5) := {0, 2}
    let p : (cycleGraph 5).Walk 0 2 :=
      Walk.cons (by decide : (cycleGraph 5).Adj 0 4)
        (Walk.cons (by decide : (cycleGraph 5).Adj 4 3)
          (Walk.cons (by decide : (cycleGraph 5).Adj 3 2) Walk.nil))
    IsAcceptableDEar (cycleGraph 5) D p ∧
      (cycleGraph 5).edistToSet 4 D = 1 ∧
      p.toSubgraph.coe.edistToSet ⟨4, by simp [p]⟩ {z : p.toSubgraph.verts | z.1 ∈ D} = 1 := by
  intro D p
  have hde : IsDEar (cycleGraph 5) D p := by
    rw [isDEar_iff]
    refine ⟨by simp [D], by simp [D], by simp [p], fun x hx hxD ↦ ?_,
      .inr ⟨by decide, ?_⟩⟩
    · simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd hxD (by simp [D])
      · exact absurd hxD (by simp [D])
      · exact .inr rfl
    · rw [Walk.isPath_def]
      decide
  have hshort : IsShortestDEarAtFirst (cycleGraph 5) D p := by
    refine ⟨hde, fun u' v' q hq he ↦ ?_⟩
    have hlen : p.length = 3 := rfl
    rw [hlen]
    by_contra! hlt
    have h12 : q.length = 1 ∨ q.length = 2 := by have := hq.length_pos; omega
    rcases h12 with h1 | h2
    · obtain ⟨i, hi, heq⟩ := q.mk_mem_edges_iff_exists.mp he
      have hi0 : i = 0 := by omega
      subst hi0
      have h1' : (1 : ℕ) = q.length := h1.symm
      rw [q.getVert_zero, show q.getVert (0 + 1) = q.getVert q.length by rw [← h1'],
        Walk.getVert_length, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (by decide : (4 : Fin 5) ∉ D) hq.end_mem
      · exact (by decide : (4 : Fin 5) ∉ D) hq.start_mem
    · have hget_not : q.getVert 1 ∉ D := hq.notMem_of_getVert (by decide) (by omega)
      have he_cases : (q.getVert 0 = 0 ∧ q.getVert 1 = 4) ∨
          (q.getVert 0 = 4 ∧ q.getVert 1 = 0) ∨
          (q.getVert 1 = 0 ∧ q.getVert 2 = 4) ∨
          (q.getVert 1 = 4 ∧ q.getVert 2 = 0) := by
        obtain ⟨i, hi, heq⟩ := q.mk_mem_edges_iff_exists.mp he
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl <;> rw [Sym2.eq_iff] at heq <;> tauto
      have h0D : q.getVert 0 ∈ D := by simpa using hq.start_mem
      have h2v : q.getVert 2 = v' := by simpa [h2] using q.getVert_length
      have h2D : q.getVert 2 ∈ D := h2v.symm ▸ hq.end_mem
      have h02_ne : q.getVert 0 ≠ q.getVert 2 := by
        intro heq
        have hu'v' : u' = v' := (Walk.getVert_zero q).symm.trans (heq.trans h2v)
        subst hu'v'
        have := hq.isCycle.three_le_length
        omega
      have ha01 : (cycleGraph 5).Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
      have ha12 : (cycleGraph 5).Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
      have hsub : ∀ a b c : Fin 5, (a = 0 ∨ a = 2) → ¬ (b = 0 ∨ b = 2) → (c = 0 ∨ c = 2) →
          a ≠ c → ((a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (b = 0 ∧ c = 4) ∨ (b = 4 ∧ c = 0)) →
          (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b c → False := by
        intro a b c ha _ hc hne hed hab hbc
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
        · exact hne rfl
        · rcases hed with ⟨_, rfl⟩ | ⟨h4, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩
          · exact absurd hbc (by decide)
          · exact absurd h4 (by decide)
          · exact absurd hab (by decide)
          · exact absurd h2 (by decide)
        · rcases hed with ⟨h0, _⟩ | ⟨h4, _⟩ | ⟨rfl, h4⟩ | ⟨rfl, _⟩
          · exact absurd h0 (by decide)
          · exact absurd h4 (by decide)
          · exact absurd h4 (by decide)
          · exact absurd hab (by decide)
        · exact hne rfl
      exact hsub (q.getVert 0) (q.getVert 1) (q.getVert 2) h0D hget_not h2D h02_ne
        he_cases ha01 ha12
  have hacc : IsAcceptableDEar (cycleGraph 5) D p := .inl hshort
  have hed : (cycleGraph 5).edistToSet 4 D = 1 := by
    rw [hacc.edistToSet_eq_min_takeUntil_dropUntil (x := 4) (by simp [p])]
    simp [p, Walk.takeUntil, Walk.dropUntil]
  refine ⟨hacc, hed, ?_⟩
  rw [hacc.edistToSet_eq_toSubgraph (x := 4) (by simp [p]), hed]

end Witnesses

end Papers.arxiv_1011_0620
