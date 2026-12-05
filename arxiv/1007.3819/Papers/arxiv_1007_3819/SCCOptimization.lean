module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hou Ping, Broes De Cat, Marc Denecker,
   "FO(FD): Extending classical logic with rule-based fixpoint definitions", arXiv:1007.3819,
   https://arxiv.org/abs/1007.3819, DOI: https://doi.org/10.1017/S1471068410000293. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_3819.Theorem47
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Section 4.2.5 Optimization: SCC Partial Level Mapping (Proposition 4.8)

This module formalizes the dependency graph, strongly connected components (SCCs), and
**Proposition 4.8** (`main.tex:460-470`) for the arbitrary-depth lexicographic `PC(DL)` reduction:

- On the dependency graph `depEdge D` (`h ⇝ b` for rules `r ∈ D.allRules` with `r.head = h` and
  body literal `b ∈ def(D)`), only atoms belonging to a nontrivial SCC (`InNontrivialSCC D h`,
  meaning `|SCC(h)| ≥ 2` or a self-loop `h ⇝ h`) need level mapping constraints, and body literals
  outside `SCC(h)` can be treated as open.
- As an immediate corollary (`comp_models_iff_of_acyclic`, `main.tex:461`), acyclic fixpoint
  definitions require no level constraints at all (`Comp(D) ⟛ D`).

The companion module `StrongConstraints` lifts Proposition 4.8 to the single-level reduction
`singleLevelDLSCC` and formalizes Section 4.2.6 Equation (9) stronger tightness constraints.

## Main definitions

- `DefNFFD.depEdge`, `DefNFFD.SameSCC`, `DefNFFD.InNontrivialSCC`, `DefNFFD.topoRank`,
  `DefNFFD.nestingDepth`: dependency graph, SCC equivalence, nontriviality, topological rank, and
  nesting depth of a `DefNFFD`.
- `lexPosConstraintsSCCAt`, `lexNegConstraintsSCCAt`, `lexDLSCC`: SCC-optimized arbitrary-depth
  lexicographic `PC(DL)` reduction.

## Main results

- `DefNFFD.topoRank_eq_of_sameSCC`, `DefNFFD.topoRank_lt_of_depEdge_not_sameSCC`: topological rank
  is constant on SCCs and strictly decreasing across cross-SCC dependency edges.
- `proposition_4_8_lex_scc_equiv`: **Proposition 4.8** (`main.tex:465-470`) for arbitrary-depth
  `lexDLSCC`.
- `comp_models_iff_of_acyclic`: acyclic fixpoint definitions satisfy `Comp(D) ⟛ D` (`main.tex:461`).
-/

public section

namespace Papers.arxiv_1007_3819

/-! ### Dependency Graph, Strongly Connected Components, and Topological Rank -/

/-- Dependency graph edge `h ⇝ b` (`main.tex:463`): some rule `r ∈ D.allRules` with head `h`
contains a body literal whose atom `b` is defined in `D`. -/
def DefNFFD.depEdge {α : Type*} (D : DefNFFD α) (h b : α) : Prop :=
  ∃ r ∈ D.allRules, r.head = h ∧ (∃ lit ∈ r.lits, lit.atom = b) ∧ b ∈ D.toPropFD.definedAtoms

/-- Unfolding characterization of `DefNFFD.depEdge`. -/
theorem DefNFFD.depEdge_iff {α : Type*} (D : DefNFFD α) (h b : α) :
    D.depEdge h b ↔
      ∃ r ∈ D.allRules, r.head = h ∧ (∃ lit ∈ r.lits, lit.atom = b) ∧
        b ∈ D.toPropFD.definedAtoms := by
  rfl

/-- Two atoms lie in the same strongly connected component of `D.depEdge` iff each is reachable
from the other along directed dependency paths (`main.tex:463`). -/
def DefNFFD.SameSCC {α : Type*} (D : DefNFFD α) (a b : α) : Prop :=
  Relation.ReflTransGen D.depEdge a b ∧ Relation.ReflTransGen D.depEdge b a

/-- An atom `h` belongs to a nontrivial SCC (`main.tex:466`) iff its SCC contains another distinct
atom `b ≠ h` or `h` has a self-loop `h ⇝ h`. -/
def DefNFFD.InNontrivialSCC {α : Type*} (D : DefNFFD α) (h : α) : Prop :=
  (∃ b : α, b ≠ h ∧ D.SameSCC h b) ∨ D.depEdge h h

/-- Topological rank of an atom `a` in `D`'s dependency graph: the number of defined atoms of `D`
reachable from `a`. Equal on SCCs and strictly decreasing across cross-SCC edges. -/
noncomputable def DefNFFD.topoRank {α : Type*} (D : DefNFFD α) (a : α) : ℕ := by
  classical
  exact (D.definedAtomsList.toFinset.filter fun b ↦ Relation.ReflTransGen D.depEdge a b).card

/-- Nesting depth of a `DefNFFD` (strict upper bound on all lexicographic coordinate indices). -/
def DefNFFD.nestingDepth {α : Type*} : DefNFFD α → ℕ
  | .mk _ _ ds => 1 + (ds.map nestingDepth).foldr max 0

theorem DefNFFD.nestingDepth_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) :
    (DefNFFD.mk k rs ds).nestingDepth = 1 + (ds.map nestingDepth).foldr max 0 := by
  rw [nestingDepth]

private theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

theorem DefNFFD.nestingDepth_sub_lt {α : Type*} {k : FixpointKind} {rs : List (DefNFRule α)}
    {ds : List (DefNFFD α)} {sub : DefNFFD α} (hsub : sub ∈ ds) :
    sub.nestingDepth < (DefNFFD.mk k rs ds).nestingDepth := by
  rw [DefNFFD.nestingDepth_mk]
  have hle : sub.nestingDepth ≤ (ds.map nestingDepth).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_map.mpr ⟨sub, hsub, rfl⟩)
  omega

theorem DefNFFD.topoRank_eq_of_sameSCC {α : Type*} {D : DefNFFD α} {a b : α}
    (h : D.SameSCC a b) : D.topoRank a = D.topoRank b := by
  classical
  unfold DefNFFD.topoRank
  congr 1
  ext c
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun hac ↦ h.2.trans hac, fun hbc ↦ h.1.trans hbc⟩

theorem DefNFFD.topoRank_lt_of_depEdge_not_sameSCC {α : Type*} {D : DefNFFD α} {a b : α}
    (hedge : D.depEdge a b) (hnSame : ¬ D.SameSCC a b) : D.topoRank b < D.topoRank a := by
  classical
  unfold DefNFFD.topoRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, Relation.ReflTransGen.head hedge hc.2⟩
  · intro heq
    have haDef : a ∈ D.toPropFD.definedAtoms := by
      rcases hedge with ⟨r, hr, rfl, _, _⟩
      exact DefNFFD.head_mem_definedAtoms hr
    have haMem :
        a ∈ D.definedAtomsList.toFinset.filter (fun c ↦ Relation.ReflTransGen D.depEdge a c) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList D a).mpr haDef),
        Relation.ReflTransGen.refl⟩
    rw [← heq] at haMem
    have hba : Relation.ReflTransGen D.depEdge b a := (Finset.mem_filter.mp haMem).2
    exact hnSame ⟨Relation.ReflTransGen.single hedge, hba⟩

theorem DefNFFD.not_sameSCC_of_not_inNontrivialSCC {α : Type*} {D : DefNFFD α} {h b : α}
    (hNot : ¬ D.InNontrivialSCC h) (hedge : D.depEdge h b) : ¬ D.SameSCC h b := by
  intro hSame
  by_cases hbh : b = h
  · subst hbh; exact hNot (Or.inr hedge)
  · exact hNot (Or.inl ⟨b, hbh, hSame⟩)

/-! ### Proposition 4.8 for Arbitrary-Depth Lexicographic Reduction (`lexDLSCC`) -/

/-- SCC-optimized positive lexicographic constraints at depth `d`: emits level constraints only for
heads in nontrivial SCCs of `D_top`, treating body literals outside `SCC(r.head)` as open
(`main.tex:465-470`). -/
noncomputable def lexPosConstraintsSCCAt {α : Type*} (D_top : DefNFFD α) (d : ℕ) :
    DefNFFD α → DLTheory α (LexDLVar α)
  | .mk .lfp rs ds => by
    classical
    let localC := (rs.filter fun r ↦ decide (D_top.InNontrivialSCC r.head)).map fun r ↦
      lexPosRuleFormula (fun c a ↦ (true, c, a))
        (fun b ↦ decide (b ∈ D_top.toPropFD.definedAtoms ∧ D_top.SameSCC r.head b)) (d + 1) true r
    let subC := (ds.map (lexPosConstraintsSCCAt D_top (d + 1))).flatten
    exact localC ++ subC
  | .mk .gfp rs ds => by
    classical
    let localC := (rs.filter fun r ↦ decide (D_top.InNontrivialSCC r.head)).map fun r ↦
      lexPosRuleFormula (fun c a ↦ (true, c, a))
        (fun b ↦ decide (b ∈ D_top.toPropFD.definedAtoms ∧ D_top.SameSCC r.head b)) d false r
    let subC := (ds.map (lexPosConstraintsSCCAt D_top d)).flatten
    exact localC ++ subC

/-- SCC-optimized negative lexicographic constraints at depth `d` (`main.tex:465-470`). -/
noncomputable def lexNegConstraintsSCCAt {α : Type*} (D_top : DefNFFD α) (d : ℕ) :
    DefNFFD α → DLTheory α (LexDLVar α)
  | .mk .gfp rs ds => by
    classical
    let localC := (rs.filter fun r ↦ decide (D_top.InNontrivialSCC r.head)).map fun r ↦
      lexNegRuleFormula (fun c a ↦ (false, c, a))
        (fun b ↦ decide (b ∈ D_top.toPropFD.definedAtoms ∧ D_top.SameSCC r.head b)) (d + 1) true r
    let subC := (ds.map (lexNegConstraintsSCCAt D_top (d + 1))).flatten
    exact localC ++ subC
  | .mk .lfp rs ds => by
    classical
    let localC := (rs.filter fun r ↦ decide (D_top.InNontrivialSCC r.head)).map fun r ↦
      lexNegRuleFormula (fun c a ↦ (false, c, a))
        (fun b ↦ decide (b ∈ D_top.toPropFD.definedAtoms ∧ D_top.SameSCC r.head b)) d false r
    let subC := (ds.map (lexNegConstraintsSCCAt D_top d)).flatten
    exact localC ++ subC

/-- Complete SCC-optimized arbitrary-depth lexicographic `PC(DL)` reduction of a `DefNFFD`. -/
noncomputable def lexDLSCC {α : Type*} (D : DefNFFD α) : DLTheory α (LexDLVar α) :=
  D.completionDL ++ lexPosConstraintsSCCAt D 0 D ++ lexNegConstraintsSCCAt D 0 D

theorem lexDLSCC_models_iff {α : Type*} (D : DefNFFD α) (M : DLInterp α (LexDLVar α)) :
    DLTheory.Models M (lexDLSCC D) ↔
      (∀ φ ∈ D.toPropFD.completion, φ.eval M.prop) ∧
      DLTheory.Models M (lexPosConstraintsSCCAt D 0 D) ∧
      DLTheory.Models M (lexNegConstraintsSCCAt D 0 D) := by
  rw [lexDLSCC, DLTheory.models_append, DLTheory.models_append,
    DefNFFD.completionDL_models_iff, and_assoc]

private theorem lexLtList_of_forall_lt :
    ∀ {u v : List ℤ} (hlen : u.length = v.length), u ≠ [] →
      (∀ i (hi : i < u.length), u[i] < v[i]'(hlen ▸ hi)) → lexLtList u v
  | [], _, _, hne, _ => False.elim (hne rfl)
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, hlt => (lexLtList_cons_cons ..).mpr (Or.inl (hlt 0 (by simp)))

private theorem lexLeList_of_forall_lt {u v : List ℤ} (hlen : u.length = v.length)
    (hlt : ∀ i (hi : i < u.length), u[i] < v[i]'(hlen ▸ hi)) : lexLeList u v := by
  cases u with
  | nil =>
    cases v with
    | nil => exact lexLeList_refl []
    | cons _ _ => simp at hlen
  | cons _ _ =>
    exact lexLeList_of_lt (lexLtList_of_forall_lt hlen (by simp) hlt)

private theorem lexLtList_add_const (K : ℤ) :
    ∀ {u v : List ℤ}, lexLtList (u.map (K + ·)) (v.map (K + ·)) ↔ lexLtList u v
  | [], [] => Iff.rfl
  | [], _ :: _ => by simp [lexLtList_nil_left]
  | _ :: _, [] => by simp [lexLtList_nil_right]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, lexLtList_cons_cons]
    exact or_congr (by omega) (and_congr (by omega) (lexLtList_add_const K))

private theorem lexLeList_add_const (K : ℤ) :
    ∀ {u v : List ℤ}, lexLeList (u.map (K + ·)) (v.map (K + ·)) ↔ lexLeList u v
  | [], [] => Iff.rfl
  | [], _ :: _ => by simp [lexLeList_nil_cons]
  | _ :: _, [] => by simp [lexLeList_cons_nil]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, lexLeList_cons_cons]
    exact or_congr (by omega) (and_congr (by omega) (lexLeList_add_const K))

private theorem lexPos_of_lexFull {α : Type*} [DecidableEq α] (D_top D : DefNFFD α) (d : ℕ)
    (I : α → Prop) (v : LexDLVar α → ℤ)
    (hFull : DLTheory.Models ⟨I, v⟩ (lexPosConstraintsAt D_top.definedAtomsList d D)) :
    DLTheory.Models ⟨I, v⟩ (lexPosConstraintsSCCAt D_top d D) := by
  classical
  have hRule : ∀ (r : DefNFRule α) (d' : ℕ) (strict : Bool),
      (lexPosRuleFormula (fun c a ↦ (true, c, a)) (fun a ↦ decide (a ∈ D_top.definedAtomsList))
        d' strict r).eval ⟨I, v⟩ →
      (lexPosRuleFormula (fun c a ↦ (true, c, a))
        (fun b ↦ decide (b ∈ D_top.toPropFD.definedAtoms ∧ D_top.SameSCC r.head b))
        d' strict r).eval ⟨I, v⟩ := by
    intro r d' strict hR
    rw [lexPosRuleFormula_eval] at hR ⊢
    intro hIh
    have h1 := hR hIh
    cases hk : r.kind with
    | conj =>
      rw [hk] at h1
      intro lit hlit hdef hev
      have hmem : lit.atom ∈ D_top.definedAtomsList :=
        (DefNFFD.mem_definedAtomsList D_top _).mpr (of_decide_eq_true hdef).1
      exact h1 lit hlit (decide_eq_true hmem) hev
    | disj =>
      rw [hk] at h1
      rcases h1 with ⟨lit, hlit, hdef, hev, hcmp⟩ | ⟨lit, hlit, hndef, hev⟩
      · by_cases hSame : D_top.SameSCC r.head lit.atom
        · left
          have hmem : lit.atom ∈ D_top.toPropFD.definedAtoms :=
            (DefNFFD.mem_definedAtomsList D_top _).mp (of_decide_eq_true hdef)
          exact ⟨lit, hlit, decide_eq_true ⟨hmem, hSame⟩, hev, hcmp⟩
        · right
          exact ⟨lit, hlit, decide_eq_false (fun h ↦ hSame h.2), hev⟩
      · right
        have hnm : lit.atom ∉ D_top.toPropFD.definedAtoms := fun h ↦
          of_decide_eq_false hndef ((DefNFFD.mem_definedAtomsList D_top _).mpr h)
        exact ⟨lit, hlit, decide_eq_false (fun h ↦ hnm h.1), hev⟩
  induction D using DefNFFD.ind generalizing d with
  | hmk k rs ds ih =>
    cases k with
    | lfp =>
      rw [lexPosConstraintsAt_mk_lfp, DLTheory.models_append] at hFull
      rw [lexPosConstraintsSCCAt, DLTheory.models_append]
      refine ⟨?_, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
        have hr := (List.mem_filter.mp hrF).1
        exact hRule r (d + 1) true
          ((DLTheory.models_iff ..).mp hFull.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact (DLTheory.models_iff ..).mp
          (ih sub hsub (d + 1) ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
            (DLTheory.models_iff ..).mp hFull.2 ψ
              (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'
    | gfp =>
      rw [lexPosConstraintsAt_mk_gfp, DLTheory.models_append] at hFull
      rw [lexPosConstraintsSCCAt, DLTheory.models_append]
      refine ⟨?_, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
        have hr := (List.mem_filter.mp hrF).1
        exact hRule r d false
          ((DLTheory.models_iff ..).mp hFull.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact (DLTheory.models_iff ..).mp
          (ih sub hsub d ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
            (DLTheory.models_iff ..).mp hFull.2 ψ
              (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'

private theorem lexNeg_of_lexFull {α : Type*} [DecidableEq α] (D_top D : DefNFFD α) (d : ℕ)
    (I : α → Prop) (v : LexDLVar α → ℤ)
    (hFull : DLTheory.Models ⟨I, v⟩ (lexNegConstraintsAt D_top.definedAtomsList d D)) :
    DLTheory.Models ⟨I, v⟩ (lexNegConstraintsSCCAt D_top d D) := by
  classical
  have hRule : ∀ (r : DefNFRule α) (d' : ℕ) (strict : Bool),
      (lexNegRuleFormula (fun c a ↦ (false, c, a)) (fun a ↦ decide (a ∈ D_top.definedAtomsList))
        d' strict r).eval ⟨I, v⟩ →
      (lexNegRuleFormula (fun c a ↦ (false, c, a))
        (fun b ↦ decide (b ∈ D_top.toPropFD.definedAtoms ∧ D_top.SameSCC r.head b))
        d' strict r).eval ⟨I, v⟩ := by
    intro r d' strict hR
    rw [lexNegRuleFormula_eval] at hR ⊢
    intro hNIh
    have h1 := hR hNIh
    cases hk : r.kind with
    | disj =>
      rw [hk] at h1
      intro lit hlit hdef hnev
      have hmem : lit.atom ∈ D_top.definedAtomsList :=
        (DefNFFD.mem_definedAtomsList D_top _).mpr (of_decide_eq_true hdef).1
      exact h1 lit hlit (decide_eq_true hmem) hnev
    | conj =>
      rw [hk] at h1
      rcases h1 with ⟨lit, hlit, hdef, hnev, hcmp⟩ | ⟨lit, hlit, hndef, hnev⟩
      · by_cases hSame : D_top.SameSCC r.head lit.atom
        · left
          have hmem : lit.atom ∈ D_top.toPropFD.definedAtoms :=
            (DefNFFD.mem_definedAtomsList D_top _).mp (of_decide_eq_true hdef)
          exact ⟨lit, hlit, decide_eq_true ⟨hmem, hSame⟩, hnev, hcmp⟩
        · right
          exact ⟨lit, hlit, decide_eq_false (fun h ↦ hSame h.2), hnev⟩
      · right
        have hnm : lit.atom ∉ D_top.toPropFD.definedAtoms := fun h ↦
          of_decide_eq_false hndef ((DefNFFD.mem_definedAtomsList D_top _).mpr h)
        exact ⟨lit, hlit, decide_eq_false (fun h ↦ hnm h.1), hnev⟩
  induction D using DefNFFD.ind generalizing d with
  | hmk k rs ds ih =>
    cases k with
    | gfp =>
      rw [lexNegConstraintsAt_mk_gfp, DLTheory.models_append] at hFull
      rw [lexNegConstraintsSCCAt, DLTheory.models_append]
      refine ⟨?_, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
        have hr := (List.mem_filter.mp hrF).1
        exact hRule r (d + 1) true
          ((DLTheory.models_iff ..).mp hFull.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact (DLTheory.models_iff ..).mp
          (ih sub hsub (d + 1) ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
            (DLTheory.models_iff ..).mp hFull.2 ψ
              (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'
    | lfp =>
      rw [lexNegConstraintsAt_mk_lfp, DLTheory.models_append] at hFull
      rw [lexNegConstraintsSCCAt, DLTheory.models_append]
      refine ⟨?_, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
        have hr := (List.mem_filter.mp hrF).1
        exact hRule r d false
          ((DLTheory.models_iff ..).mp hFull.1 _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact (DLTheory.models_iff ..).mp
          (ih sub hsub d ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
            (DLTheory.models_iff ..).mp hFull.2 ψ
              (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'

/-- **Proposition 4.8 (arbitrary-depth lexicographic form, `main.tex:465-470`)**: for every
well-formed `DefNFFD`, restricting level constraints to atoms in nontrivial SCCs and treating body
literals outside `SCC(r.head)` as open is exactly equivalent to the semantics of `D`. -/
theorem proposition_4_8_lex_scc_equiv {α : Type*} (D : DefNFFD α) (hWF : D.WellFormed)
    (I : α → Prop) :
    D.Models I ↔ ∃ v : LexDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (lexDLSCC D) := by
  classical
  let _ : DecidableEq α := Classical.decEq α
  constructor
  · intro hM
    rcases (lexDLReduction_equiv D hWF I).mp hM with ⟨v, hv⟩
    rcases (lexDLReduction_models_iff D ⟨I, v⟩).mp hv with ⟨hComp, hPos, hNeg⟩
    exact ⟨v, (lexDLSCC_models_iff D ⟨I, v⟩).mpr
      ⟨hComp, lexPos_of_lexFull D D 0 I v hPos, lexNeg_of_lexFull D D 0 I v hNeg⟩⟩
  · rintro ⟨v, hv⟩
    rcases (lexDLSCC_models_iff D ⟨I, v⟩).mp hv with ⟨hComp, hPosSCC, hNegSCC⟩
    have hRules := (DefNFFD.completion_iff_rules D I).mp hComp
    let B : ℤ := 1 +
      ∑ b : Bool, ∑ c ∈ Finset.range D.nestingDepth,
        ∑ x ∈ D.definedAtomsList.toFinset, |v (b, c, x)|
    have hB : ∀ (b : Bool) (c : ℕ), c < D.nestingDepth → ∀ x ∈ D.toPropFD.definedAtoms,
        |v (b, c, x)| < B := by
      intro b c hc x hx
      have hxF : x ∈ D.definedAtomsList.toFinset :=
        List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList D x).mpr hx)
      have h1 : |v (b, c, x)| ≤ ∑ y ∈ D.definedAtomsList.toFinset, |v (b, c, y)| :=
        Finset.single_le_sum (f := fun y ↦ |v (b, c, y)|) (fun y _ ↦ abs_nonneg _) hxF
      have h2 : (∑ y ∈ D.definedAtomsList.toFinset, |v (b, c, y)|) ≤
          ∑ c' ∈ Finset.range D.nestingDepth,
            ∑ y ∈ D.definedAtomsList.toFinset, |v (b, c', y)| :=
        Finset.single_le_sum
          (f := fun c' ↦ ∑ y ∈ D.definedAtomsList.toFinset, |v (b, c', y)|)
          (fun c' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hc)
      have h3 : (∑ c' ∈ Finset.range D.nestingDepth,
            ∑ y ∈ D.definedAtomsList.toFinset, |v (b, c', y)|) ≤
          ∑ b' : Bool, ∑ c' ∈ Finset.range D.nestingDepth,
            ∑ y ∈ D.definedAtomsList.toFinset, |v (b', c', y)| :=
        Finset.single_le_sum
          (f := fun b' ↦ ∑ c' ∈ Finset.range D.nestingDepth,
            ∑ y ∈ D.definedAtomsList.toFinset, |v (b', c', y)|)
          (fun b' _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ b)
      dsimp only [B]; linarith
    let vFull : LexDLVar α → ℤ := fun (b, c, x) ↦ 2 * B * (D.topoRank x : ℤ) + v (b, c, x)
    have hCmpSame : ∀ (b : Bool) (d' : ℕ) (strict : Bool) {x y : α}, D.SameSCC y x →
        ((if strict then
          lexLtList (lexVec (fun c a ↦ vFull (b, c, a)) d' x)
            (lexVec (fun c a ↦ vFull (b, c, a)) d' y)
        else
          lexLeList (lexVec (fun c a ↦ vFull (b, c, a)) d' x)
            (lexVec (fun c a ↦ vFull (b, c, a)) d' y)) ↔
        (if strict then
          lexLtList (lexVec (fun c a ↦ v (b, c, a)) d' x)
            (lexVec (fun c a ↦ v (b, c, a)) d' y)
        else
          lexLeList (lexVec (fun c a ↦ v (b, c, a)) d' x)
            (lexVec (fun c a ↦ v (b, c, a)) d' y))) := by
      intro b d' strict x y hSame
      have hrank : D.topoRank x = D.topoRank y := (DefNFFD.topoRank_eq_of_sameSCC hSame).symm
      have hvx : lexVec (fun c a ↦ vFull (b, c, a)) d' x =
          (lexVec (fun c a ↦ v (b, c, a)) d' x).map (2 * B * (D.topoRank y : ℤ) + ·) := by
        simp only [lexVec_eq, vFull, hrank, List.map_map]; rfl
      have hvy : lexVec (fun c a ↦ vFull (b, c, a)) d' y =
          (lexVec (fun c a ↦ v (b, c, a)) d' y).map (2 * B * (D.topoRank y : ℤ) + ·) := by
        simp only [lexVec_eq, vFull, List.map_map]; rfl
      rw [hvx, hvy]
      cases strict
      · exact lexLeList_add_const _
      · exact lexLtList_add_const _
    have hCmpCross : ∀ (b : Bool) (d' : ℕ) (strict : Bool) {r : DefNFRule α} (hr : r ∈ D.allRules)
        {lit : Lit α} (hlit : lit ∈ r.lits) (hdef : lit.atom ∈ D.toPropFD.definedAtoms)
        (hnSame : ¬ D.SameSCC r.head lit.atom) (hdLt : d' ≤ D.nestingDepth)
        (hPosD : strict = true → 0 < d'),
        if strict then
          lexLtList (lexVec (fun c a ↦ vFull (b, c, a)) d' lit.atom)
            (lexVec (fun c a ↦ vFull (b, c, a)) d' r.head)
        else
          lexLeList (lexVec (fun c a ↦ vFull (b, c, a)) d' lit.atom)
            (lexVec (fun c a ↦ vFull (b, c, a)) d' r.head) := by
      intro b d' strict r hr lit hlit hdef hnSame hdLt hPosD
      have hedge : D.depEdge r.head lit.atom := ⟨r, hr, rfl, ⟨lit, hlit, rfl⟩, hdef⟩
      have hrankLt : D.topoRank lit.atom < D.topoRank r.head :=
        DefNFFD.topoRank_lt_of_depEdge_not_sameSCC hedge hnSame
      have hhDef : r.head ∈ D.toPropFD.definedAtoms := DefNFFD.head_mem_definedAtoms hr
      have hLenEq : (lexVec (fun c a ↦ vFull (b, c, a)) d' lit.atom).length =
          (lexVec (fun c a ↦ vFull (b, c, a)) d' r.head).length :=
        (lexVec_length ..).trans (lexVec_length ..).symm
      have hCoordLt : ∀ i (hi : i < (lexVec (fun c a ↦ vFull (b, c, a)) d' lit.atom).length),
          (lexVec (fun c a ↦ vFull (b, c, a)) d' lit.atom)[i] <
            (lexVec (fun c a ↦ vFull (b, c, a)) d' r.head)[i]'(hLenEq ▸ hi) := by
        intro i hi
        have hi' : i < d' := by rwa [lexVec_length] at hi
        simp only [lexVec_eq, List.getElem_map, List.getElem_range]
        have hB1 := hB b i (lt_of_lt_of_le hi' hdLt) lit.atom hdef
        have hB2 := hB b i (lt_of_lt_of_le hi' hdLt) r.head hhDef
        have hBpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) hB1
        have hrl : (D.topoRank lit.atom : ℤ) + 1 ≤ (D.topoRank r.head : ℤ) := by omega
        have hmul : 2 * B * ((D.topoRank lit.atom : ℤ) + 1) ≤ 2 * B * (D.topoRank r.head : ℤ) :=
          mul_le_mul_of_nonneg_left hrl (by linarith)
        have ha1 : v (b, i, lit.atom) < B := (abs_lt.mp hB1).2
        have ha2 : -B < v (b, i, r.head) := (abs_lt.mp hB2).1
        dsimp only [vFull]
        linarith
      cases strict with
      | true =>
        have hne : lexVec (fun c a ↦ vFull (b, c, a)) d' lit.atom ≠ [] := by
          intro hem
          have := congrArg List.length hem
          rw [lexVec_length, List.length_nil] at this
          have := hPosD rfl; omega
        exact lexLtList_of_forall_lt hLenEq hne hCoordLt
      | false =>
        exact lexLeList_of_forall_lt hLenEq hCoordLt
    have hPosFull : ∀ (D' : DefNFFD α) (d : ℕ),
        (∀ r ∈ D'.allRules, r ∈ D.allRules) →
        d + D'.nestingDepth ≤ D.nestingDepth →
        DLTheory.Models ⟨I, v⟩ (lexPosConstraintsSCCAt D d D') →
        DLTheory.Models ⟨I, vFull⟩ (lexPosConstraintsAt D.definedAtomsList d D') := by
      intro D'
      induction D' using DefNFFD.ind with
      | hmk k' rs' ds' ih =>
        intro d hRulesSub hDep hSCC
        have hRuleLift : ∀ (r : DefNFRule α) (hr : r ∈ rs') (d' : ℕ) (strict : Bool),
            d' ≤ D.nestingDepth → (strict = true → 0 < d') →
            (D.InNontrivialSCC r.head →
              (lexPosRuleFormula (fun c a ↦ (true, c, a))
                (fun b ↦ decide (b ∈ D.toPropFD.definedAtoms ∧ D.SameSCC r.head b))
                d' strict r).eval ⟨I, v⟩) →
            (lexPosRuleFormula (fun c a ↦ (true, c, a))
              (fun a ↦ decide (a ∈ D.definedAtomsList)) d' strict r).eval ⟨I, vFull⟩ := by
          intro r hr d' strict hdLt hPosD hSccR
          have hrD : r ∈ D.allRules :=
            hRulesSub r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
          rw [lexPosRuleFormula_eval]
          intro hIh
          have hEvalR : r.eval I := (hRules r hrD).mp hIh
          by_cases hNT : D.InNontrivialSCC r.head
          · have h1 := (lexPosRuleFormula_eval ..).mp (hSccR hNT) hIh
            cases hk : r.kind with
            | conj =>
              rw [hk] at h1
              intro lit hlit hdef hev
              have hdefS : lit.atom ∈ D.toPropFD.definedAtoms :=
                (DefNFFD.mem_definedAtomsList D _).mp (of_decide_eq_true hdef)
              by_cases hSame : D.SameSCC r.head lit.atom
              · exact (hCmpSame true d' strict hSame).mpr
                  (h1 lit hlit (decide_eq_true ⟨hdefS, hSame⟩) hev)
              · exact hCmpCross true d' strict hrD hlit hdefS hSame hdLt hPosD
            | disj =>
              rw [hk] at h1
              rcases h1 with ⟨lit, hlit, hdef, hev, hcmp⟩ | ⟨lit, hlit, hndef, hev⟩
              · left
                rcases of_decide_eq_true hdef with ⟨hdefS, hSame⟩
                exact ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
                  hev, (hCmpSame true d' strict hSame).mpr hcmp⟩
              · by_cases hdefS : lit.atom ∈ D.toPropFD.definedAtoms
                · left
                  have hnSame : ¬ D.SameSCC r.head lit.atom :=
                    fun hs ↦ of_decide_eq_false hndef ⟨hdefS, hs⟩
                  exact ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
                    hev, hCmpCross true d' strict hrD hlit hdefS hnSame hdLt hPosD⟩
                · right
                  exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                    hdefS ((DefNFFD.mem_definedAtomsList D _).mp hm)), hev⟩
          · cases hk : r.kind with
            | conj =>
              intro lit hlit hdef _
              have hdefS : lit.atom ∈ D.toPropFD.definedAtoms :=
                (DefNFFD.mem_definedAtomsList D _).mp (of_decide_eq_true hdef)
              have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩
              exact hCmpCross true d' strict hrD hlit hdefS hnSame hdLt hPosD
            | disj =>
              rw [DefNFRule.eval_of_kind_disj _ hk] at hEvalR
              rcases hEvalR with ⟨lit, hlit, hev⟩
              by_cases hdefS : lit.atom ∈ D.toPropFD.definedAtoms
              · left
                have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                  ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩
                exact ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
                  hev, hCmpCross true d' strict hrD hlit hdefS hnSame hdLt hPosD⟩
              · right
                exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                  hdefS ((DefNFFD.mem_definedAtomsList D _).mp hm)), hev⟩
        have hSubRules : ∀ sub ∈ ds', ∀ r ∈ sub.allRules, r ∈ D.allRules := by
          intro sub hsub r hr
          exact hRulesSub r (by
            rw [DefNFFD.allRules_mk]
            exact List.mem_append_right _
              (List.mem_flatten.mpr ⟨sub.allRules, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hr⟩))
        cases k' with
        | lfp =>
          rw [lexPosConstraintsSCCAt, DLTheory.models_append] at hSCC
          rw [lexPosConstraintsAt_mk_lfp, DLTheory.models_append]
          refine ⟨?_, ?_⟩
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
            have hd1 : d + 1 ≤ D.nestingDepth := by
              have hpos : 1 ≤ (DefNFFD.mk .lfp rs' ds').nestingDepth := by
                rw [DefNFFD.nestingDepth_mk]; omega
              omega
            refine hRuleLift r hr (d + 1) true hd1 (fun _ ↦ Nat.succ_pos d) fun hNT ↦ ?_
            exact (DLTheory.models_iff ..).mp hSCC.1 _
              (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hNT⟩, rfl⟩)
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
            rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            have hSubDep : d + 1 + sub.nestingDepth ≤ D.nestingDepth := by
              have := DefNFFD.nestingDepth_sub_lt (k := .lfp) (rs := rs') hsub; omega
            exact (DLTheory.models_iff ..).mp
              (ih sub hsub (d + 1) (hSubRules sub hsub) hSubDep
                ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
                  (DLTheory.models_iff ..).mp hSCC.2 ψ
                    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'
        | gfp =>
          rw [lexPosConstraintsSCCAt, DLTheory.models_append] at hSCC
          rw [lexPosConstraintsAt_mk_gfp, DLTheory.models_append]
          refine ⟨?_, ?_⟩
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
            refine hRuleLift r hr d false (by omega) (fun h ↦ Bool.false_ne_true h |>.elim)
              fun hNT ↦ ?_
            exact (DLTheory.models_iff ..).mp hSCC.1 _
              (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hNT⟩, rfl⟩)
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
            rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            have hSubDep : d + sub.nestingDepth ≤ D.nestingDepth := by
              have := DefNFFD.nestingDepth_sub_lt (k := .gfp) (rs := rs') hsub; omega
            exact (DLTheory.models_iff ..).mp
              (ih sub hsub d (hSubRules sub hsub) hSubDep
                ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
                  (DLTheory.models_iff ..).mp hSCC.2 ψ
                    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'
    have hNegFull : ∀ (D' : DefNFFD α) (d : ℕ),
        (∀ r ∈ D'.allRules, r ∈ D.allRules) →
        d + D'.nestingDepth ≤ D.nestingDepth →
        DLTheory.Models ⟨I, v⟩ (lexNegConstraintsSCCAt D d D') →
        DLTheory.Models ⟨I, vFull⟩ (lexNegConstraintsAt D.definedAtomsList d D') := by
      intro D'
      induction D' using DefNFFD.ind with
      | hmk k' rs' ds' ih =>
        intro d hRulesSub hDep hSCC
        have hRuleLift : ∀ (r : DefNFRule α) (hr : r ∈ rs') (d' : ℕ) (strict : Bool),
            d' ≤ D.nestingDepth → (strict = true → 0 < d') →
            (D.InNontrivialSCC r.head →
              (lexNegRuleFormula (fun c a ↦ (false, c, a))
                (fun b ↦ decide (b ∈ D.toPropFD.definedAtoms ∧ D.SameSCC r.head b))
                d' strict r).eval ⟨I, v⟩) →
            (lexNegRuleFormula (fun c a ↦ (false, c, a))
              (fun a ↦ decide (a ∈ D.definedAtomsList)) d' strict r).eval ⟨I, vFull⟩ := by
          intro r hr d' strict hdLt hPosD hSccR
          have hrD : r ∈ D.allRules :=
            hRulesSub r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
          rw [lexNegRuleFormula_eval]
          intro hNIh
          have hNEvalR : ¬ r.eval I := fun hev ↦ hNIh ((hRules r hrD).mpr hev)
          by_cases hNT : D.InNontrivialSCC r.head
          · have h1 := (lexNegRuleFormula_eval ..).mp (hSccR hNT) hNIh
            cases hk : r.kind with
            | disj =>
              rw [hk] at h1
              intro lit hlit hdef hnev
              have hdefS : lit.atom ∈ D.toPropFD.definedAtoms :=
                (DefNFFD.mem_definedAtomsList D _).mp (of_decide_eq_true hdef)
              by_cases hSame : D.SameSCC r.head lit.atom
              · exact (hCmpSame false d' strict hSame).mpr
                  (h1 lit hlit (decide_eq_true ⟨hdefS, hSame⟩) hnev)
              · exact hCmpCross false d' strict hrD hlit hdefS hSame hdLt hPosD
            | conj =>
              rw [hk] at h1
              rcases h1 with ⟨lit, hlit, hdef, hnev, hcmp⟩ | ⟨lit, hlit, hndef, hnev⟩
              · left
                rcases of_decide_eq_true hdef with ⟨hdefS, hSame⟩
                exact ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
                  hnev, (hCmpSame false d' strict hSame).mpr hcmp⟩
              · by_cases hdefS : lit.atom ∈ D.toPropFD.definedAtoms
                · left
                  have hnSame : ¬ D.SameSCC r.head lit.atom :=
                    fun hs ↦ of_decide_eq_false hndef ⟨hdefS, hs⟩
                  exact ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
                    hnev, hCmpCross false d' strict hrD hlit hdefS hnSame hdLt hPosD⟩
                · right
                  exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                    hdefS ((DefNFFD.mem_definedAtomsList D _).mp hm)), hnev⟩
          · cases hk : r.kind with
            | disj =>
              intro lit hlit hdef _
              have hdefS : lit.atom ∈ D.toPropFD.definedAtoms :=
                (DefNFFD.mem_definedAtomsList D _).mp (of_decide_eq_true hdef)
              have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩
              exact hCmpCross false d' strict hrD hlit hdefS hnSame hdLt hPosD
            | conj =>
              rw [DefNFRule.eval_of_kind_conj _ hk] at hNEvalR
              push Not at hNEvalR
              rcases hNEvalR with ⟨lit, hlit, hnev⟩
              by_cases hdefS : lit.atom ∈ D.toPropFD.definedAtoms
              · left
                have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                  ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩
                exact ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
                  hnev, hCmpCross false d' strict hrD hlit hdefS hnSame hdLt hPosD⟩
              · right
                exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                  hdefS ((DefNFFD.mem_definedAtomsList D _).mp hm)), hnev⟩
        have hSubRules : ∀ sub ∈ ds', ∀ r ∈ sub.allRules, r ∈ D.allRules := by
          intro sub hsub r hr
          exact hRulesSub r (by
            rw [DefNFFD.allRules_mk]
            exact List.mem_append_right _
              (List.mem_flatten.mpr ⟨sub.allRules, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hr⟩))
        cases k' with
        | gfp =>
          rw [lexNegConstraintsSCCAt, DLTheory.models_append] at hSCC
          rw [lexNegConstraintsAt_mk_gfp, DLTheory.models_append]
          refine ⟨?_, ?_⟩
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
            have hd1 : d + 1 ≤ D.nestingDepth := by
              have hpos : 1 ≤ (DefNFFD.mk .gfp rs' ds').nestingDepth := by
                rw [DefNFFD.nestingDepth_mk]; omega
              omega
            refine hRuleLift r hr (d + 1) true hd1 (fun _ ↦ Nat.succ_pos d) fun hNT ↦ ?_
            exact (DLTheory.models_iff ..).mp hSCC.1 _
              (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hNT⟩, rfl⟩)
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
            rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            have hSubDep : d + 1 + sub.nestingDepth ≤ D.nestingDepth := by
              have := DefNFFD.nestingDepth_sub_lt (k := .gfp) (rs := rs') hsub; omega
            exact (DLTheory.models_iff ..).mp
              (ih sub hsub (d + 1) (hSubRules sub hsub) hSubDep
                ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
                  (DLTheory.models_iff ..).mp hSCC.2 ψ
                    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'
        | lfp =>
          rw [lexNegConstraintsSCCAt, DLTheory.models_append] at hSCC
          rw [lexNegConstraintsAt_mk_lfp, DLTheory.models_append]
          refine ⟨?_, ?_⟩
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
            refine hRuleLift r hr d false (by omega) (fun h ↦ Bool.false_ne_true h |>.elim)
              fun hNT ↦ ?_
            exact (DLTheory.models_iff ..).mp hSCC.1 _
              (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hNT⟩, rfl⟩)
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
            rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            have hSubDep : d + sub.nestingDepth ≤ D.nestingDepth := by
              have := DefNFFD.nestingDepth_sub_lt (k := .lfp) (rs := rs') hsub; omega
            exact (DLTheory.models_iff ..).mp
              (ih sub hsub d (hSubRules sub hsub) hSubDep
                ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
                  (DLTheory.models_iff ..).mp hSCC.2 ψ
                    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hψ⟩))) φ hφ'
    exact (lexDLReduction_equiv D hWF I).mpr
      ⟨vFull, (lexDLReduction_models_iff D ⟨I, vFull⟩).mpr
        ⟨hComp, hPosFull D 0 (fun _ h ↦ h) (by simp) hPosSCC,
          hNegFull D 0 (fun _ h ↦ h) (by simp) hNegSCC⟩⟩

/-- Acyclic completion theorem (`main.tex:461`): if a well-formed `DefNFFD` has no nontrivial SCC
in its dependency graph, no level mapping constraints are needed and `D.Models I` is equivalent to
Clark's completion `Comp(D)`. -/
theorem comp_models_iff_of_acyclic {α : Type*} (D : DefNFFD α) (hWF : D.WellFormed)
    (hAcyc : ∀ h : α, ¬ D.InNontrivialSCC h) (I : α → Prop) :
    D.Models I ↔ ∀ φ ∈ D.toPropFD.completion, φ.eval I := by
  classical
  have hPosEmpty : ∀ D' : DefNFFD α, ∀ d, lexPosConstraintsSCCAt D d D' = [] := by
    intro D'
    induction D' using DefNFFD.ind with
    | hmk k' rs' ds' ih =>
      intro d
      have hfilt : (rs'.filter fun r ↦ decide (D.InNontrivialSCC r.head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        simp [hAcyc r.head]
      cases k' with
      | lfp =>
        simp only [lexPosConstraintsSCCAt, hfilt, List.map_nil, List.nil_append,
          List.flatten_eq_nil_iff, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact fun sub hsub ↦ ih sub hsub (d + 1)
      | gfp =>
        simp only [lexPosConstraintsSCCAt, hfilt, List.map_nil, List.nil_append,
          List.flatten_eq_nil_iff, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact fun sub hsub ↦ ih sub hsub d
  have hNegEmpty : ∀ D' : DefNFFD α, ∀ d, lexNegConstraintsSCCAt D d D' = [] := by
    intro D'
    induction D' using DefNFFD.ind with
    | hmk k' rs' ds' ih =>
      intro d
      have hfilt : (rs'.filter fun r ↦ decide (D.InNontrivialSCC r.head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        simp [hAcyc r.head]
      cases k' with
      | gfp =>
        simp only [lexNegConstraintsSCCAt, hfilt, List.map_nil, List.nil_append,
          List.flatten_eq_nil_iff, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact fun sub hsub ↦ ih sub hsub (d + 1)
      | lfp =>
        simp only [lexNegConstraintsSCCAt, hfilt, List.map_nil, List.nil_append,
          List.flatten_eq_nil_iff, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact fun sub hsub ↦ ih sub hsub d
  rw [proposition_4_8_lex_scc_equiv D hWF I]
  constructor
  · rintro ⟨v, hv⟩
    exact ((lexDLSCC_models_iff D ⟨I, v⟩).mp hv).1
  · intro hComp
    refine ⟨fun _ ↦ 0, (lexDLSCC_models_iff D ⟨I, fun _ ↦ 0⟩).mpr ⟨hComp, ?_, ?_⟩⟩
    · rw [hPosEmpty D 0, DLTheory.models_iff]; intro _ h; cases h
    · rw [hNegEmpty D 0, DLTheory.models_iff]; intro _ h; cases h

end Papers.arxiv_1007_3819
