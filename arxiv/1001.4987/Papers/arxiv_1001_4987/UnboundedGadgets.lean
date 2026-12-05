module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.Defs
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Papers.arxiv_1001_4987.Relations
import Papers.arxiv_1001_4987.BISBlowup
import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karp blowup gap and `NAND`/`OR` edge gadgets for unbounded-degree `#CSP`

This module provides the combinatorial foundations for `#SAT ≤_AP #CSP(Γ)` when `Γ` is non-affine
and `Γ ⊄ IM-conj`:

* `karpGraph` and `computableInPolyTime_karpGraph`: indexed graph `(n, m, E)` with `1 ≤ m ≤ n`
  extracted from Karp's `SAT.toIndependentSet`.
* `blowupISCount` and `blowupISCount_gap`: independent-set count of the `(n + 10)`-blowup graph
  exhibiting an exponential `2^(B*m - 1)` vs `2^(B*m - 10)` gap between `SAT` and `¬SAT`.
* `NandOrEdgeGadget` and `exists_nandOrEdgeGadget`: exact multiplicity-1 implementation of either
  `rNand` or `rOr` using two pin ports `(z₀, z₁) = (0, 1)` and at most `4` auxiliary variables.

## Main results

* `Papers.arxiv_1001_4987.karpGraph_spec`
* `Papers.arxiv_1001_4987.computableInPolyTime_karpGraph`
* `Papers.arxiv_1001_4987.blowupISCount_gap`
* `Papers.arxiv_1001_4987.exists_nandOrEdgeGadget`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Normalized Karp graph and its `B`-blowup independent-set gap -/

/-- Normalize a CNF formula so it has at least one clause and every clause is nonempty, preserving
satisfiability. -/
private def normCNF (φ : CNF ℕ) : CNF ℕ :=
  if φ.isEmpty then [[(0, true)]]
  else if φ.any List.isEmpty then [[(0, true)], [(0, false)]]
  else φ

private theorem normCNF_mem_SAT_iff (φ : CNF ℕ) : normCNF φ ∈ SAT ↔ φ ∈ SAT := by
  unfold normCNF
  by_cases hemp : φ.isEmpty = true
  · have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp only [List.isEmpty_nil, ↓reduceIte, SAT, Set.mem_ofPred_eq, CNF.Satisfiable]
    exact ⟨fun _ => ⟨fun _ => false, by simp [CNF.eval]⟩,
      fun _ => ⟨fun _ => true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩⟩
  · have hne : φ.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hcl : φ.any List.isEmpty = true
    · simp only [hcl, ↓reduceIte, SAT, Set.mem_ofPred_eq, CNF.Satisfiable]
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hcl
      have hcnil : c = [] := List.isEmpty_iff.mp hce
      subst hcnil
      constructor
      · rintro ⟨σ, hσ⟩
        simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval] at hσ
        cases h : σ 0 <;> simp [h] at hσ
      · rintro ⟨σ, hσ⟩
        have := List.all_eq_true.mp hσ [] hc
        simp [Clause.eval] at this
    · have hclf : φ.any List.isEmpty = false := Bool.eq_false_iff.mpr hcl
      simp [hclf]

private theorem normCNF_nonempty (φ : CNF ℕ) :
    1 ≤ (normCNF φ).length ∧ ∀ cl ∈ normCNF φ, 1 ≤ cl.length := by
  unfold normCNF
  split_ifs with h1 h2
  · simp
  · simp
  · have hne : φ ≠ [] := fun h => h1 (by simp [h])
    refine ⟨List.length_pos_of_ne_nil hne, fun cl hcl => ?_⟩
    by_contra hlt
    have hcl0 : cl = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact h2 (List.any_eq_true.mpr ⟨cl, hcl, by simp [hcl0]⟩)

/-- Canonical indexed graph extracted from Karp's `SAT.toIndependentSet (normCNF φ)`:
returns `(n, m, E)` where `1 ≤ m ≤ n` and `E` lists all distinct adjacent vertex-index pairs. -/
def karpGraph (φ : CNF ℕ) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  let ψ := normCNF φ
  let G := (SAT.toIndependentSet ψ).graph
  let V := G.vertices
  let n := V.length
  let E := (List.range n).flatMap fun a =>
    ((List.range n).filter fun b =>
      decide (a < b) &&
        (G.edges.contains (V.getD a 0, V.getD b 0) ||
          G.edges.contains (V.getD b 0, V.getD a 0))).map fun b => (a, b)
  ((n, ψ.length), E)

private theorem nodup_zipIdx {α : Type*} (l : List α) (k : ℕ) : (l.zipIdx k).Nodup := by
  induction l generalizing k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.zipIdx_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (k + 1)⟩
    have := List.mem_zipIdx hmem
    omega

theorem karpGraph_spec (φ : CNF ℕ) :
    let res := karpGraph φ
    let n := res.1.1
    let m := res.1.2
    let E := res.2
    1 ≤ m ∧ m ≤ n ∧
    ∃ hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2,
      (φ ∈ SAT → ∃ S : Finset (Fin n), S.card = m ∧
        ∀ e (he : e ∈ E), ¬ (⟨e.1, (hE e he).1⟩ ∈ S ∧ ⟨e.2, (hE e he).2.1⟩ ∈ S)) ∧
      (φ ∉ SAT → ∀ S : Finset (Fin n),
        (∀ e (he : e ∈ E),
          ¬ (⟨e.1, (hE e he).1⟩ ∈ S ∧ ⟨e.2, (hE e he).2.1⟩ ∈ S)) → S.card < m) := by
  classical
  set ψ := normCNF φ
  set G := (SAT.toIndependentSet ψ).graph
  set V := G.vertices
  set n := V.length
  set m := ψ.length
  set E := (karpGraph φ).2
  have hV_nd : V.Nodup := by
    have hocc_nd : ((occurrences ψ).map Occurrence.vertex).Nodup := by
      simp only [occurrences, List.map_flatMap, List.map_map, Function.comp_def]
      refine List.nodup_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
      · refine List.Nodup.map_on ?_ (nodup_zipIdx c.1 0)
        intro x hx y hy hxy
        have hpos : x.2 = y.2 := (Nat.pair_eq_pair.mp hxy).2
        have hx' := List.mem_zipIdx_iff_getElem?.mp hx
        have hy' := List.mem_zipIdx_iff_getElem?.mp hy
        rw [hpos] at hx'
        have hfst : x.1 = y.1 := Option.some.inj (hx'.symm.trans hy')
        exact Prod.ext hfst hpos
      · refine (nodup_zipIdx ψ 0).pairwise_of_forall_ne fun c₁ hc₁ c₂ hc₂ hne => ?_
        intro v hv₁ hv₂
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv₁
        obtain ⟨y, _, hxy⟩ := List.mem_map.mp hv₂
        have hc_eq : c₁.2 = c₂.2 := (Nat.pair_eq_pair.mp hxy).1.symm
        have h1 := List.mem_zipIdx_iff_getElem?.mp hc₁
        have h2 := List.mem_zipIdx_iff_getElem?.mp hc₂
        rw [hc_eq] at h1
        exact hne (Prod.ext (Option.some.inj (h1.symm.trans h2)) hc_eq)
    exact hocc_nd
  obtain ⟨hm1, hcl_ne⟩ := normCNF_nonempty φ
  have hm_le_n : m ≤ n := by
    let occ0 (i : Fin m) : Occurrence ℕ :=
      ⟨i.val, 0, ψ[i.val][0]'(hcl_ne ψ[i.val] (List.getElem_mem i.2))⟩
    have hocc_mem : ∀ i : Fin m, (occ0 i).vertex ∈ V := fun i =>
      List.mem_map.mpr ⟨occ0 i,
        mem_occurrences.mpr ⟨i.2, hcl_ne ψ[i.val] (List.getElem_mem i.2), rfl⟩, rfl⟩
    let f : Fin m → Fin n := fun i =>
      ⟨V.idxOf (occ0 i).vertex, List.idxOf_lt_length_iff.mpr (hocc_mem i)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : V.idxOf (occ0 i).vertex = V.idxOf (occ0 j).vertex := congrArg Fin.val hij
      have hi_lt := (f i).2
      have hj_lt := (f j).2
      have hv1 : V[V.idxOf (occ0 i).vertex]'hi_lt = (occ0 i).vertex := List.getElem_idxOf hi_lt
      have hv2 : V[V.idxOf (occ0 j).vertex]'hj_lt = (occ0 j).vertex := List.getElem_idxOf hj_lt
      have heq_v : (occ0 i).vertex = (occ0 j).vertex := by
        rw [← hv1, ← hv2]; simp only [hval]
      simp only [Occurrence.vertex, occ0] at heq_v
      exact Fin.ext (Nat.pair_eq_pair.mp heq_v).1
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  have hE_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hbr, hfilt⟩ := List.mem_filter.mp hb
    have hlt : a < b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hfilt).1
    exact ⟨List.mem_range.mp ha, List.mem_range.mp hbr, by omega⟩
  have hE_adj : ∀ {a b : Fin n}, a ≠ b →
      (G.toSimpleGraph.Adj V[a.val] V[b.val] ↔ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)) := by
    intro a b hab
    have hneV : V[a.val] ≠ V[b.val] := fun h =>
      hab (Fin.ext ((List.Nodup.getElem_inj_iff hV_nd).mp h))
    have hmem_pair : ∀ (x y : Fin n), x.val < y.val →
        ((x.val, y.val) ∈ E ↔ (V[x.val], V[y.val]) ∈ G.edges ∨ (V[y.val], V[x.val]) ∈ G.edges) := by
      intro x y hxy
      simp only [E, karpGraph, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem, Prod.mk.injEq]
      constructor
      · rintro ⟨a', ha', b', ⟨hb', _, hedge⟩, rfl, rfl⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.2, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem y.2] at hedge
      · intro hedge
        refine ⟨x.val, x.2, y.val, ⟨y.2, hxy, ?_⟩, rfl, rfl⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.2, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem y.2]
    rw [Graph.toSimpleGraph_adj]
    simp only [hneV, ne_eq, not_false_eq_true, true_and]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hnot : (b.val, a.val) ∉ E := fun h => by
        obtain ⟨a', _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨b', hb', hp⟩ := List.mem_map.mp hm
        obtain ⟨_, hflt⟩ := List.mem_filter.mp hb'
        have hlt' : a' < b' := of_decide_eq_true ((Bool.and_eq_true _ _).mp hflt).1
        have h1 : a' = b.val := congrArg Prod.fst hp
        have h2 : b' = a.val := congrArg Prod.snd hp
        omega
      rw [hmem_pair a b hlt]; simp [hnot]
    · have hnot : (a.val, b.val) ∉ E := fun h => by
        obtain ⟨a', _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨b', hb', hp⟩ := List.mem_map.mp hm
        obtain ⟨_, hflt⟩ := List.mem_filter.mp hb'
        have hlt' : a' < b' := of_decide_eq_true ((Bool.and_eq_true _ _).mp hflt).1
        have h1 : a' = a.val := congrArg Prod.fst hp
        have h2 : b' = b.val := congrArg Prod.snd hp
        omega
      rw [hmem_pair b a hgt, or_comm]; simp [hnot]
  refine ⟨hm1, hm_le_n, hE_lt, fun hsat => ?_, fun hunsat S hSind => ?_⟩
  · have hψsat : ψ ∈ SAT := (normCNF_mem_SAT_iff φ).mpr hsat
    have his := (SAT.toIndependentSet_mem_iff ψ).mpr hψsat
    obtain ⟨T, hTV, hTind, hTcard⟩ := mem_IndependentSet_iff.mp his
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => V[i.val] ∈ T
    have hScard : S.card = m := by
      change S.card = (SAT.toIndependentSet ψ).m
      rw [← hTcard]
      refine Finset.card_bij (fun i _ => V[i.val]) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i _ j _ h => Fin.ext ((List.Nodup.getElem_inj_iff hV_nd).mp h)) (fun v hv => ?_)
      have hvV : v ∈ V := hTV v hv
      have hi : V.idxOf v < n := List.idxOf_lt_length_iff.mpr hvV
      refine ⟨⟨V.idxOf v, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, List.getElem_idxOf hi⟩
      rw [List.getElem_idxOf hi]; exact hv
    refine ⟨S, hScard, ?_⟩
    rintro e he ⟨h1, h2⟩
    obtain ⟨h1lt, h2lt, hne⟩ := hE_lt e he
    have ha : V[e.1]'h1lt ∈ T := (Finset.mem_filter.mp h1).2
    have hb : V[e.2]'h2lt ∈ T := (Finset.mem_filter.mp h2).2
    have hneV : V[e.1]'h1lt ≠ V[e.2]'h2lt := fun h =>
      hne ((List.Nodup.getElem_inj_iff hV_nd).mp h)
    have hadj : G.toSimpleGraph.Adj (V[e.1]'h1lt) (V[e.2]'h2lt) :=
      (@hE_adj ⟨e.1, h1lt⟩ ⟨e.2, h2lt⟩ (Fin.ne_of_val_ne hne)).mpr (Or.inl he)
    exact hTind ha hb hneV hadj
  · by_contra hge
    push Not at hge
    let T : Finset ℕ := S.image fun i : Fin n => V[i.val]
    have hTV : ∀ v ∈ T, v ∈ G.vertices := fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact List.getElem_mem i.2
    have hTind : G.toSimpleGraph.IsIndepSet (T : Set ℕ) := by
      intro u hu v hv huv hadj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => huv (congrArg (fun k : Fin n => V[k.val]) h)
      rcases (hE_adj hij).mp hadj with h1 | h2
      · exact hSind (i.val, j.val) h1 ⟨hi, hj⟩
      · exact hSind (j.val, i.val) h2 ⟨hj, hi⟩
    have hTcard : T.card = S.card :=
      Finset.card_image_of_injective S fun i j h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hV_nd).mp h)
    obtain ⟨σ, hσ⟩ := SAT.exists_card_add_countUnsat_le hTV hTind
    have hm_eq : (karpGraph φ).1.2 = ψ.length := rfl
    have h0 : ψ.countUnsat σ = 0 := by omega
    have hev : ψ.eval σ = true := by
      rw [CNF.eval, List.all_eq_true]
      intro cl hcl
      by_contra hf
      have hpos : 0 < ψ.countUnsat σ :=
        List.countP_pos_iff.mpr ⟨cl, hcl, by simp [Bool.eq_false_iff.mpr hf]⟩
      omega
    exact hunsat ((normCNF_mem_SAT_iff φ).mp ⟨σ, hev⟩)

theorem computableInPolyTime_karpGraph :
    ComputableInPolyTime karpGraph encCNF
      (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat))) := by
  have hnorm : ComputableInPolyTime normCNF encCNF encCNF := by
    have h1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool :=
      ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))
    have h2 : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool :=
      ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
        ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp
          (ComputableInPolyTime.snd _ _))
    exact h1.ite' (.const [[(0, true)]]) (h2.ite' (.const [[(0, true)], [(0, false)]])
      ComputableInPolyTime.id')
  have hG : ComputableInPolyTime (fun φ : CNF ℕ => (SAT.toIndependentSet (normCNF φ)).graph)
      encCNF encGraph :=
    (encIndependentSetInstance_graph_polyTime SAT.computableInPolyTime_toIndependentSet).comp
      hnorm
  have hV : ComputableInPolyTime
      (fun φ : CNF ℕ => (SAT.toIndependentSet (normCNF φ)).graph.vertices)
      encCNF (encList encNat) :=
    encGraph_vertices_polyTime hG
  have hEraw : ComputableInPolyTime
      (fun φ : CNF ℕ => (SAT.toIndependentSet (normCNF φ)).graph.edges)
      encCNF (encList (encPair encNat encNat)) := encGraph_edges_polyTime hG
  have hn : ComputableInPolyTime
      (fun φ : CNF ℕ => (SAT.toIndependentSet (normCNF φ)).graph.vertices.length)
      encCNF encUnary := (ComputableInPolyTime.length encNat).comp hV
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => (normCNF φ).length) encCNF encUnary :=
    CNF.computableInPolyTime_length hnorm
  have hrng : ComputableInPolyTime
      (fun φ : CNF ℕ => List.range (SAT.toIndependentSet (normCNF φ)).graph.vertices.length)
      encCNF (encList encNat) := computableInPolyTime_rangeNat.comp hn
  let adjPred (p : CNF ℕ × ℕ) (b : ℕ) : Bool :=
    decide (p.2 < b) &&
      ((SAT.toIndependentSet (normCNF p.1)).graph.edges.contains
        ((SAT.toIndependentSet (normCNF p.1)).graph.vertices.getD p.2 0,
          (SAT.toIndependentSet (normCNF p.1)).graph.vertices.getD b 0) ||
       (SAT.toIndependentSet (normCNF p.1)).graph.edges.contains
        ((SAT.toIndependentSet (normCNF p.1)).graph.vertices.getD b 0,
          (SAT.toIndependentSet (normCNF p.1)).graph.vertices.getD p.2 0))
  have hinner : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        ((List.range (SAT.toIndependentSet (normCNF p.1)).graph.vertices.length).filter
          (adjPred p)).map fun b => (p.2, b))
      (encPair encCNF encNat) (encList (encPair encNat encNat)) := by
    have hV1 := hV.comp (ComputableInPolyTime.fst encCNF encNat)
    have hE1 := hEraw.comp (ComputableInPolyTime.fst encCNF encNat)
    have hrng1 := hrng.comp (ComputableInPolyTime.fst encCNF encNat)
    have hpred : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ => adjPred q.1 q.2)
        (encPair (encPair encCNF encNat) encNat) encBool := by
      have ha : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.2)
          (encPair (encPair encCNF encNat) encNat) encNat :=
        (ComputableInPolyTime.snd encCNF encNat).comp
          (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
      have hb := ComputableInPolyTime.snd (encPair encCNF encNat) encNat
      have hV2 : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ => (SAT.toIndependentSet (normCNF q.1.1)).graph.vertices)
          (encPair (encPair encCNF encNat) encNat) (encList encNat) :=
        hV1.comp (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
      have hE2 := hE1.comp (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
      have hVa := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hV2 ha
      have hVb := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hV2 hb
      have hc1 := ComputableInPolyTime.contains hE2 (hVa.prod hVb)
      have hc2 := ComputableInPolyTime.contains hE2 (hVb.prod hVa)
      exact (ComputableInPolyTime.binary_lt' ha hb).bool_and' (hc1.bool_or' hc2)
    have hfilt := ComputableInPolyTime.filterWithInput hrng1 hpred
    exact ComputableInPolyTime.mapWithInput hfilt
      (((ComputableInPolyTime.snd encCNF encNat).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  exact (hn.prod hm).prod (ComputableInPolyTime.flatMapWithInput hrng hinner)

theorem blowIdx_lt {n B a : ℕ} (ha : a < n) {i : ℕ} (hi : i < B) :
    a * B + i < n * B := by
  calc a * B + i < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ n * B := Nat.mul_le_mul_right B (by omega)

/-- Number of independent sets in the `B`-blowup of a graph `(n, E)` with either `rNand`
(`useOr = false`) or `rOr` (`useOr = true`) on every blown-up edge. -/
noncomputable def blowupISCount (useOr : Bool) (n B : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Fin (n * B) → Bool =>
    ∀ e (he : e ∈ E) (i j : Fin B),
      if useOr then
        σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∨
        σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true
      else
        ¬ (σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∧
          σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true)).card

theorem blowupISCount_eq_card (useOr : Bool) (n B : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    [DecidablePred fun σ : Fin (n * B) → Bool =>
      ∀ e (he : e ∈ E) (i j : Fin B),
        if useOr then
          σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∨
          σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true
        else
          ¬ (σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∧
            σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true)] :
    blowupISCount useOr n B E hE =
      (Finset.univ.filter fun σ : Fin (n * B) → Bool =>
        ∀ e (he : e ∈ E) (i j : Fin B),
          if useOr then
            σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∨
            σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true
          else
            ¬ (σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∧
              σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true)).card := by
  classical
  unfold blowupISCount
  congr 1; ext σ; simp

theorem blowupISCount_or_eq_nand (n B : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    blowupISCount true n B E hE = blowupISCount false n B E hE := by
  classical
  unfold blowupISCount
  refine Finset.card_bij (fun σ _ => fun x => !σ x) (fun σ hσ => ?_)
    (fun σ₁ _ σ₂ _ h => funext fun x => by
      have := congrFun h x; cases h1 : σ₁ x <;> cases h2 : σ₂ x <;> simp_all)
    (fun σ hσ => ⟨fun x => !σ x, ?_, funext fun x => by simp⟩)
  · rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, fun e he i j => ?_⟩
    have h := hσ.2 e he i j
    simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  · rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, fun e he i j => ?_⟩
    have h := hσ.2 e he i j
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1 : σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = false
    · left; simp [h1]
    · right
      have h1t : σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true :=
        Bool.eq_true_of_not_eq_false h1
      have h2f : σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = false :=
        Bool.eq_false_iff.mpr fun h2t => h ⟨h1t, h2t⟩
      simp [h2f]

theorem blowupISCount_gap (useOr : Bool) {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    let B := n + 10
    ((∃ S : Finset (Fin n), S.card = m ∧
        ∀ e (he : e ∈ E), ¬ (⟨e.1, (hE e he).1⟩ ∈ S ∧ ⟨e.2, (hE e he).2⟩ ∈ S)) →
      2 ^ (B * m - 1) ≤ blowupISCount useOr n B E hE) ∧
    ((∀ S : Finset (Fin n),
        (∀ e (he : e ∈ E), ¬ (⟨e.1, (hE e he).1⟩ ∈ S ∧ ⟨e.2, (hE e he).2⟩ ∈ S)) → S.card < m) →
      blowupISCount useOr n B E hE ≤ 2 ^ (B * m - 10)) := by
  classical
  have hfalse :
      let B := n + 10
      ((∃ S : Finset (Fin n), S.card = m ∧
          ∀ e (he : e ∈ E), ¬ (⟨e.1, (hE e he).1⟩ ∈ S ∧ ⟨e.2, (hE e he).2⟩ ∈ S)) →
        2 ^ (B * m - 1) ≤ blowupISCount false n B E hE) ∧
      ((∀ S : Finset (Fin n),
          (∀ e (he : e ∈ E), ¬ (⟨e.1, (hE e he).1⟩ ∈ S ∧ ⟨e.2, (hE e he).2⟩ ∈ S)) → S.card < m) →
        blowupISCount false n B E hE ≤ 2 ^ (B * m - 10)) := by
    intro B
    have hB_pos : 0 < B := by omega
    constructor
    · rintro ⟨S, hScard, hSind⟩
      set NE : Finset (Fin B → Bool) := Finset.univ.filter fun f => ∃ i, f i = true
      have hNE : NE.card = 2 ^ B - 1 := by
        have h1 : NE = Finset.univ.erase (fun _ => false) := by
          ext f; simp only [NE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true, ne_eq]
          constructor
          · rintro ⟨i, hi⟩ heq; have := congrFun heq i; simp [hi] at this
          · intro hne; by_contra hall; push Not at hall
            exact hne (funext fun i => Bool.eq_false_iff.mpr (hall i))
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      let embed : (S → (Fin B → Bool)) → (Fin (n * B) → Bool) := fun g x =>
        if h : ⟨x.val / B, (Nat.div_lt_iff_lt_mul hB_pos).mpr x.2⟩ ∈ S then
          g ⟨⟨x.val / B, (Nat.div_lt_iff_lt_mul hB_pos).mpr x.2⟩, h⟩
            ⟨x.val % B, Nat.mod_lt _ hB_pos⟩
        else false
      have hinj : Set.InjOn embed (Fintype.piFinset fun _ : S => NE) := by
        intro g₁ _ g₂ _ heq
        funext ⟨a, ha⟩ i
        have hxlt : a.val * B + i.val < n * B := blowIdx_lt a.2 i.2
        have hdiv : (a.val * B + i.val) / B = a.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt i.2, add_zero]
        have hmod : (a.val * B + i.val) % B = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        have h1 := congrFun heq ⟨a.val * B + i.val, hxlt⟩
        have ha_eq : (⟨(a.val * B + i.val) / B, (Nat.div_lt_iff_lt_mul hB_pos).mpr hxlt⟩ : Fin n) =
            a := Fin.ext hdiv
        have hi_eq : (⟨(a.val * B + i.val) % B, Nat.mod_lt _ hB_pos⟩ : Fin B) = i := Fin.ext hmod
        dsimp only [embed] at h1
        simp only [ha_eq, hi_eq, ha, ↓reduceDIte] at h1
        exact h1
      have hsub : (Fintype.piFinset fun _ : S => NE).image embed ⊆
          Finset.univ.filter fun σ : Fin (n * B) → Bool =>
            ∀ e (he : e ∈ E) (i j : Fin B),
              ¬ (σ ⟨e.1 * B + i.val, blowIdx_lt (hE e he).1 i.2⟩ = true ∧
                σ ⟨e.2 * B + j.val, blowIdx_lt (hE e he).2 j.2⟩ = true) := by
        intro σ hσ
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hσ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun e he i j ⟨h1, h2⟩ => ?_⟩
        have hd1 : (e.1 * B + i.val) / B = e.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt i.2, add_zero]
        have hd2 : (e.2 * B + j.val) / B = e.2 := by
          rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt j.2, add_zero]
        dsimp only [embed] at h1 h2
        have h1S : ⟨e.1, (hE e he).1⟩ ∈ S := by
          by_contra hnot
          have heq1 : (⟨(e.1 * B + i.val) / B,
              (Nat.div_lt_iff_lt_mul hB_pos).mpr (blowIdx_lt (hE e he).1 i.2)⟩ : Fin n) =
              ⟨e.1, (hE e he).1⟩ := Fin.ext hd1
          rw [heq1] at h1
          simp [hnot] at h1
        have h2S : ⟨e.2, (hE e he).2⟩ ∈ S := by
          by_contra hnot
          have heq2 : (⟨(e.2 * B + j.val) / B,
              (Nat.div_lt_iff_lt_mul hB_pos).mpr (blowIdx_lt (hE e he).2 j.2)⟩ : Fin n) =
              ⟨e.2, (hE e he).2⟩ := Fin.ext hd2
          rw [heq2] at h2
          simp [hnot] at h2
        exact hSind e he ⟨h1S, h2S⟩
      have hcard_ge : (2 ^ B - 1) ^ m ≤ blowupISCount false n B E hE := by
        unfold blowupISCount
        simp only [Bool.false_eq_true, ↓reduceIte]
        calc (2 ^ B - 1) ^ m
            = (Fintype.piFinset fun _ : S => NE).card := by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                hScard, hNE]
          _ = ((Fintype.piFinset fun _ : S => NE).image embed).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hbern : ∀ k : ℕ, 2 ^ (B * k) ≤ (2 ^ B - 1) ^ k + k * 2 ^ (B * k) / 2 ^ B := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h2B : 1 ≤ 2 ^ B := Nat.one_le_two_pow
          have hstep : 2 ^ (B * (k + 1)) = 2 ^ B * 2 ^ (B * k) := by
            rw [mul_add, mul_one, pow_add, mul_comm]
          have hpow : (2 ^ B - 1) ^ (k + 1) = (2 ^ B - 1) * (2 ^ B - 1) ^ k := by
            rw [pow_succ, mul_comm]
          have hdiv : (k + 1) * 2 ^ (B * (k + 1)) / 2 ^ B = (k + 1) * 2 ^ (B * k) := by
            rw [hstep, show (k + 1) * (2 ^ B * 2 ^ (B * k)) = 2 ^ B * ((k + 1) * 2 ^ (B * k))
              by ring, Nat.mul_div_cancel_left _ (by positivity)]
          have hle_pow : (2 ^ B - 1) ^ k ≤ 2 ^ (B * k) := by
            rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.sub_le _ _) k
          have hmul : 2 ^ B * 2 ^ (B * k) ≤
              2 ^ B * (2 ^ B - 1) ^ k + 2 ^ B * (k * 2 ^ (B * k) / 2 ^ B) := by
            rw [← mul_add]; exact Nat.mul_le_mul_left _ ih
          have hdiv_mul : 2 ^ B * (k * 2 ^ (B * k) / 2 ^ B) ≤ k * 2 ^ (B * k) :=
            Nat.mul_div_le _ _
          have hsub' : 2 ^ B * (2 ^ B - 1) ^ k =
              (2 ^ B - 1) * (2 ^ B - 1) ^ k + (2 ^ B - 1) ^ k := by
            have := Nat.sub_add_cancel h2B
            calc 2 ^ B * (2 ^ B - 1) ^ k = (2 ^ B - 1 + 1) * (2 ^ B - 1) ^ k := by rw [this]
              _ = (2 ^ B - 1) * (2 ^ B - 1) ^ k + (2 ^ B - 1) ^ k := by ring
          rw [hdiv, hstep, hpow]
          have : (k + 1) * 2 ^ (B * k) = k * 2 ^ (B * k) + 2 ^ (B * k) := by ring
          omega
      have hb := hbern m
      have hBm : B * m = B + B * (m - 1) := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.mul_succ]; ring
      have hdiv : m * 2 ^ (B * m) / 2 ^ B = m * 2 ^ (B * (m - 1)) := by
        rw [hBm, pow_add, show m * (2 ^ B * 2 ^ (B * (m - 1))) = 2 ^ B * (m * 2 ^ (B * (m - 1)))
          by ring, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv] at hb
      have h2m' : 2 * m ≤ 2 ^ B := by
        have hm2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        calc 2 * m ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hm2
          _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2_half : 2 * (m * 2 ^ (B * (m - 1))) ≤ 2 ^ (B * m) := by
        rw [hBm, pow_add, ← mul_assoc]; exact Nat.mul_le_mul_right _ h2m'
      have hpow2 : 2 * 2 ^ (B * m - 1) = 2 ^ (B * m) := by
        have hpos : 1 ≤ B * m := Nat.mul_pos (by omega) hm1
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
    · intro hno
      unfold blowupISCount
      simp only [Bool.false_eq_true, ↓reduceIte]
      set Sol := Finset.univ.filter fun σ : Fin (n * B) → Bool =>
        ∀ e (he : e ∈ E) (i j : Fin B),
          ¬ (σ ⟨e.1 * B + i.val, by
            have := (hE e he).1
            calc e.1 * B + i.val < e.1 * B + B := by omega
              _ = (e.1 + 1) * B := by ring
              _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ = true ∧
            σ ⟨e.2 * B + j.val, by
            have := (hE e he).2
            calc e.2 * B + j.val < e.2 * B + B := by omega
              _ = (e.2 + 1) * B := by ring
              _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ = true)
      let supp (σ : Fin (n * B) → Bool) : Finset (Fin n) :=
        Finset.univ.filter fun a : Fin n => ∃ i : Fin B,
          σ ⟨a.val * B + i.val, by
            calc a.val * B + i.val < a.val * B + B := by omega
              _ = (a.val + 1) * B := by ring
              _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ = true
      have hsupp_ind : ∀ σ ∈ Sol,
          ∀ e (he : e ∈ E), ¬ (⟨e.1, (hE e he).1⟩ ∈ supp σ ∧ ⟨e.2, (hE e he).2⟩ ∈ supp σ) := by
        intro σ hσ e he ⟨h1, h2⟩
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp h2).2
        exact (Finset.mem_filter.mp hσ).2 e he i j ⟨hi, hj⟩
      have hfiber : ∀ S : Finset (Fin n), S.card ≤ m - 1 →
          (Sol.filter fun σ => supp σ = S).card ≤ 2 ^ (B * (m - 1)) := by
        intro S hScard
        let restrict : (Fin (n * B) → Bool) → (S × Fin B → Bool) := fun σ p =>
          σ ⟨p.1.1.val * B + p.2.val, by
            calc p.1.1.val * B + p.2.val < p.1.1.val * B + B := by omega
              _ = (p.1.1.val + 1) * B := by ring
              _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩
        have hinj : Set.InjOn restrict (Sol.filter fun σ => supp σ = S) := by
          intro σ₁ h1 σ₂ h2 heq
          have hs1 : supp σ₁ = S := (Finset.mem_filter.mp h1).2
          have hs2 : supp σ₂ = S := (Finset.mem_filter.mp h2).2
          funext x
          let a : Fin n := ⟨x.val / B, (Nat.div_lt_iff_lt_mul hB_pos).mpr x.2⟩
          let i : Fin B := ⟨x.val % B, Nat.mod_lt _ hB_pos⟩
          have hdm : a.val * B + i.val = x.val := by
            have := Nat.div_add_mod x.val B; rw [mul_comm] at this; omega
          by_cases ha : a ∈ S
          · have h := congrFun heq (⟨a, ha⟩, i)
            dsimp only [restrict] at h
            have hx_eq : (⟨a.val * B + i.val, blowIdx_lt a.2 i.2⟩ : Fin (n * B)) = x := Fin.ext hdm
            rwa [hx_eq] at h
          · have h1f : σ₁ x = false := by
              by_contra ht
              have h1t := Bool.eq_true_of_not_eq_false ht
              have hmem : a ∈ supp σ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by
                convert h1t using 2; exact Fin.ext hdm⟩
              rw [hs1] at hmem; exact ha hmem
            have h2f : σ₂ x = false := by
              by_contra ht
              have h2t := Bool.eq_true_of_not_eq_false ht
              have hmem : a ∈ supp σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by
                convert h2t using 2; exact Fin.ext hdm⟩
              rw [hs2] at hmem; exact ha hmem
            exact h1f.trans h2f.symm
        calc (Sol.filter fun σ => supp σ = S).card
            = ((Sol.filter fun σ => supp σ = S).image restrict).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (S × Fin B → Bool)).card := Finset.card_le_univ _
          _ = 2 ^ (S.card * B) := by
              simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
                Fintype.card_coe, Fintype.card_fin]
          _ ≤ 2 ^ (B * (m - 1)) := by
              rw [mul_comm S.card B]
              exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left B hScard)
      set GoodS : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card ≤ m - 1
      have hmaps : ∀ σ ∈ Sol, supp σ ∈ GoodS := fun σ hσ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hno (supp σ) (hsupp_ind σ hσ); omega⟩
      have hexp : n + B * (m - 1) = B * m - 10 := by
        have hBm : B * m = B + B * (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp [Nat.mul_succ]; ring
        omega
      calc Sol.card
          = ∑ S ∈ GoodS, (Sol.filter fun σ => supp σ = S).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _S ∈ GoodS, 2 ^ (B * (m - 1)) :=
            Finset.sum_le_sum fun S hS => hfiber S (Finset.mem_filter.mp hS).2
        _ = GoodS.card * 2 ^ (B * (m - 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ n * 2 ^ (B * (m - 1)) := by
            refine Nat.mul_le_mul_right _ ?_
            calc GoodS.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
                  Finset.card_filter_le _ _
              _ = 2 ^ n := by simp [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        _ = 2 ^ (B * m - 10) := by rw [← pow_add, hexp]
  cases useOr
  · exact hfalse
  · simpa only [blowupISCount_or_eq_nand] using hfalse

/-! ### `NandOrEdgeGadget`: exact multiplicity-1 `rNand` or `rOr` with two pin ports -/

/-- A binary edge gadget over `Rel` on `2` pins (`0 = z₀, 1 = z₁`), `2` edge ports (`2 = x, 3 = y`),
and `aux` auxiliary variables (`4, ..., 4 + aux - 1`) that at `(z₀, z₁) = (0, 1)` implements either
`rNand` (`useOr = false`) or `rOr` (`useOr = true`) with exact multiplicity `1`. -/
structure NandOrEdgeGadget {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) where
  /-- Whether the gadget implements `rOr` (`true`) or `rNand` (`false`) at `(z₀, z₁) = (0, 1)`. -/
  useOr : Bool
  /-- Number of internal auxiliary variables (`4, ..., 4 + aux - 1`). -/
  aux : ℕ
  /-- Underlying `CSP Rel ℕ` gadget formula on pin, edge, and auxiliary variables. -/
  formula : CSP Rel ℕ
  wf : formula.WellFormed arity
  vars_lt : ∀ v ∈ formula.vars, v < 4 + aux
  spec_01 : ∀ x y : Bool,
    (Finset.univ.filter fun τ : Fin aux → Bool =>
      formula.eval sem (fun v =>
        if v = 0 then false else if v = 1 then true
        else if v = 2 then x else if v = 3 then y
        else if h : v - 4 < aux then τ ⟨v - 4, h⟩ else false) = true).card =
    if (if useOr then (x || y) else !(x && y)) then 1 else 0

/-- Build a single-constraint `rNand` or `rOr` (0 aux vars) from a 4-way column map on `r₀`. -/
def mkZeroAuxEdge {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (useOr : Bool) (r₀ : Rel) (col : Fin (arity r₀) → Fin 4)
    (hspec : ∀ x y : Bool,
      (fun k => match col k with | 0 => false | 1 => true | 2 => x | 3 => y) ∈
        langRel arity sem r₀ ↔ (if useOr then (x || y) else !(x && y)) = true) :
    NandOrEdgeGadget arity sem where
  useOr := useOr
  aux := 0
  formula := [⟨r₀, List.ofFn fun k => (col k).val⟩]
  wf := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; simp
  vars_lt := fun v hv => by
    simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_ofFn] at hv
    obtain ⟨k, rfl⟩ := hv
    exact (col k).2
  spec_01 := fun x y => by
    have hev : ∀ τ : Fin 0 → Bool,
        CSP.eval sem
          (fun v => if v = 0 then false else if v = 1 then true
            else if v = 2 then x else if v = 3 then y
            else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false)
          ([⟨r₀, List.ofFn fun k => (col k).val⟩] : CSP Rel ℕ) = true ↔
        (if useOr then (x || y) else !(x && y)) = true := fun τ => by
      rw [← hspec x y, mem_langRel]
      simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Constraint.eval]
      refine Eq.to_iff (congrArg (fun l => sem r₀ l = true) ?_)
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
      have hcol : ∀ c : Fin 4,
          (if c.val = 0 then false else if c.val = 1 then true
            else if c.val = 2 then x else if c.val = 3 then y
            else if h : c.val - 4 < 0 then τ ⟨c.val - 4, h⟩ else false) =
          match c with | 0 => false | 1 => true | 2 => x | 3 => y := by
        intro c; fin_cases c <;> rfl
      exact hcol (col ⟨k, by simpa using hk1⟩)
    by_cases h : (if useOr then (x || y) else !(x && y)) = true
    · simp only [h, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun τ : Fin 0 → Bool =>
          CSP.eval sem (fun v => if v = 0 then false else if v = 1 then true
            else if v = 2 then x else if v = 3 then y
            else if h : v - 4 < 0 then τ ⟨v - 4, h⟩ else false)
            ([⟨r₀, List.ofFn fun k => (col k).val⟩] : CSP Rel ℕ) = true) = Finset.univ := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hev τ).mpr h
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · have hf : (if useOr then (x || y) else !(x && y)) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ _; rw [hev]; exact h

/-- Every finite non-affine constraint language `Γ ⊄ IM-conj` admits a `NandOrEdgeGadget`. -/
theorem exists_nandOrEdgeGadget {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool}
    (hNotIM : ∃ r₀ : Rel, ¬ IsIMConj (langRel arity sem r₀))
    (hNotAff : ∃ r₁ : Rel, ¬ IsAffine (langRel arity sem r₁)) :
    Nonempty (NandOrEdgeGadget arity sem) := by
  classical
  obtain ⟨r₀, hr₀⟩ := hNotIM
  have hr₀_ne : (langRel arity sem r₀).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hr₀ (hemp ▸ isIMConj_empty)
  have hfail := mt (isIMConj_iff_and_or_closed hr₀_ne).mpr hr₀
  simp only [not_and_or, not_forall] at hfail
  have hor_or_neq :
      Nonempty (NandOrEdgeGadget arity sem) ∨
      ∃ colNeq : Fin (arity r₀) → Fin 4,
        ∀ x y : Bool,
          (fun k => match colNeq k with | 0 => false | 1 => true | 2 => x | 3 => y) ∈
            langRel arity sem r₀ ↔ x ≠ y := by
    rcases hfail with ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · let col : Fin (arity r₀) → Fin 4 := fun k =>
        match a k, b k with
        | false, false => 0
        | true, true => 1
        | true, false => 2
        | false, true => 3
      have h00 : (fun k => match col k with | 0 => false | 1 => true | 2 => false | 3 => false) =
          fun k => a k && b k := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      have h10 : (fun k => match col k with | 0 => false | 1 => true | 2 => true | 3 => false) =
          a := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      have h01 : (fun k => match col k with | 0 => false | 1 => true | 2 => false | 3 => true) =
          b := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      have h11 : (fun k => match col k with | 0 => false | 1 => true | 2 => true | 3 => true) =
          fun k => a k || b k := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      by_cases hor_in : (fun k => a k || b k) ∈ langRel arity sem r₀
      · left; exact ⟨mkZeroAuxEdge true r₀ col fun x y => by
          cases x <;> cases y <;> simp [h00, h10, h01, h11, ha, hb, hab, hor_in]⟩
      · right; exact ⟨col, fun x y => by
          cases x <;> cases y <;> simp [h00, h10, h01, h11, ha, hb, hab, hor_in]⟩
    · let col : Fin (arity r₀) → Fin 4 := fun k =>
        match a k, b k with
        | false, false => 0
        | true, true => 1
        | true, false => 2
        | false, true => 3
      have h00 : (fun k => match col k with | 0 => false | 1 => true | 2 => false | 3 => false) =
          fun k => a k && b k := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      have h10 : (fun k => match col k with | 0 => false | 1 => true | 2 => true | 3 => false) =
          a := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      have h01 : (fun k => match col k with | 0 => false | 1 => true | 2 => false | 3 => true) =
          b := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      have h11 : (fun k => match col k with | 0 => false | 1 => true | 2 => true | 3 => true) =
          fun k => a k || b k := by funext k; dsimp only [col]; cases a k <;> cases b k <;> rfl
      by_cases hand_in : (fun k => a k && b k) ∈ langRel arity sem r₀
      · left; exact ⟨mkZeroAuxEdge false r₀ col fun x y => by
          cases x <;> cases y <;> simp [h00, h10, h01, h11, ha, hb, hab, hand_in]⟩
      · right; exact ⟨col, fun x y => by
          cases x <;> cases y <;> simp [h00, h10, h01, h11, ha, hb, hab, hand_in]⟩
  rcases hor_or_neq with hG | ⟨colNeq, hNeq⟩
  · exact hG
  obtain ⟨r₁, hr₁⟩ := hNotAff
  have hpoly := mt (isAffine_iff_parity (langRel arity sem r₁)).mpr hr₁
  simp only [Cslib.Logic.IsPolymorphism, Cslib.parity, Finset.mem_coe, not_forall] at hpoly
  obtain ⟨M, hMrows, hMout⟩ := hpoly
  let a : Fin (arity r₁) → Bool := fun k => M 0 k
  let b : Fin (arity r₁) → Bool := fun k => M 1 k
  let c : Fin (arity r₁) → Bool := fun k => M 2 k
  have ha : a ∈ langRel arity sem r₁ := hMrows 0
  have hb : b ∈ langRel arity sem r₁ := hMrows 1
  have hc : c ∈ langRel arity sem r₁ := hMrows 2
  have hpar3 : ∀ g : Fin 3 → Bool, Cslib.parity 3 g = (g 0 ^^ g 1 ^^ g 2) := fun g => by
    have hg : g = fun j : Fin 3 => match j with | 0 => g 0 | 1 => g 1 | 2 => g 2 := by
      funext j; fin_cases j <;> rfl
    rw [hg]; cases g 0 <;> cases g 1 <;> cases g 2 <;> decide
  have habc : (fun k => a k ^^ b k ^^ c k) ∉ langRel arity sem r₁ := by
    intro h; apply hMout
    convert h using 1
    funext k
    change Cslib.parity 3 (fun j : Fin 3 => M j k) = _
    rw [hpar3]
  let tup (u v w : Bool) : Fin (arity r₁) → Bool := fun k =>
    match a k, b k, c k with
    | false, false, false => false
    | true, true, true => true
    | true, false, false => u
    | false, true, true => !u
    | false, true, false => v
    | true, false, true => !v
    | false, false, true => w
    | true, true, false => !w
  have ht100 : tup true false false ∈ langRel arity sem r₁ := by
    convert ha using 1; funext k; simp only [tup]; cases a k <;> cases b k <;> cases c k <;> rfl
  have ht010 : tup false true false ∈ langRel arity sem r₁ := by
    convert hb using 1; funext k; simp only [tup]; cases a k <;> cases b k <;> cases c k <;> rfl
  have ht001 : tup false false true ∈ langRel arity sem r₁ := by
    convert hc using 1; funext k; simp only [tup]; cases a k <;> cases b k <;> cases c k <;> rfl
  have ht111 : tup true true true ∉ langRel arity sem r₁ := by
    intro h; apply habc
    convert h using 1; funext k; simp only [tup]; cases a k <;> cases b k <;> cases c k <;> rfl
  let neqC (p q : ℕ) : Constraint Rel ℕ :=
    ⟨r₀, List.ofFn fun k =>
      match colNeq k with | 0 => 0 | 1 => 1 | 2 => p | 3 => q⟩
  have hneqC_eval : ∀ (σ : ℕ → Bool) (p q : ℕ), σ 0 = false → σ 1 = true →
      ((neqC p q).eval sem σ = true ↔ σ p ≠ σ q) := by
    intro σ p q h0 h1
    rw [← hNeq (σ p) (σ q), mem_langRel, Constraint.eval]
    refine Eq.to_iff (congrArg (fun l => sem r₀ l = true) ?_)
    refine List.ext_getElem (by simp [neqC]) fun k hk1 hk2 => ?_
    simp only [neqC, List.getElem_map, List.getElem_ofFn]
    have hc : colNeq ⟨k, by simpa [neqC] using hk1⟩ = 0 ∨
        colNeq ⟨k, by simpa [neqC] using hk1⟩ = 1 ∨
        colNeq ⟨k, by simpa [neqC] using hk1⟩ = 2 ∨
        colNeq ⟨k, by simpa [neqC] using hk1⟩ = 3 := by
      rcases colNeq ⟨k, by simpa [neqC] using hk1⟩ with ⟨_|_|_|_|_, hlt⟩ <;> simp_all; omega
    rcases hc with h | h | h | h <;> rw [h] <;> simp [h0, h1]
  have hne_iff : ∀ u v : Bool, u ≠ v ↔ v = !u := by decide
  have hfin4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := fun t => by
    rcases t with ⟨_|_|_|_|_, hlt⟩ <;> simp_all; omega
  have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := fun t => by
    rcases t with ⟨_|_|_|_, hlt⟩ <;> simp_all; omega
  let mkPinned (useOr : Bool) (pos : Fin 3) (bConst : Bool)
      (hspec : ∀ x y : Bool,
        (match pos with
          | 0 => tup bConst x y
          | 1 => tup x bConst y
          | 2 => tup x y bConst) ∈ langRel arity sem r₁ ↔
        (if useOr then (x || y) else !(x && y)) = true) :
      NandOrEdgeGadget arity sem := by
    let pU := match pos with | 0 => (if bConst then 1 else 0) | 1 => 2 | 2 => 2
    let pU' := match pos with | 0 => (if bConst then 0 else 1) | 1 => 4 | 2 => 4
    let pV := match pos with | 0 => 2 | 1 => (if bConst then 1 else 0) | 2 => 3
    let pV' := match pos with | 0 => 4 | 1 => (if bConst then 0 else 1) | 2 => 5
    let pW := match pos with | 0 => 3 | 1 => 3 | 2 => (if bConst then 1 else 0)
    let pW' := match pos with | 0 => 5 | 1 => 5 | 2 => (if bConst then 0 else 1)
    let cMain : Constraint Rel ℕ :=
      ⟨r₁, List.ofFn fun k =>
        match a k, b k, c k with
        | false, false, false => 0
        | true, true, true => 1
        | true, false, false => pU
        | false, true, true => pU'
        | false, true, false => pV
        | true, false, true => pV'
        | false, false, true => pW
        | true, true, false => pW'⟩
    let F : CSP Rel ℕ := [neqC 2 4, neqC 3 5, cMain]
    refine ⟨useOr, 2, F, ?_, ?_, fun x y => ?_⟩
    · intro cl hcl
      simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl <;> simp [neqC, cMain]
    · intro v hv
      simp only [F, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        neqC, cMain, List.mem_ofFn] at hv
      rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases hfin4 (colNeq k) with h | h | h | h <;> rw [h] <;> decide
      · rcases hfin4 (colNeq k) with h | h | h | h <;> rw [h] <;> decide
      · rcases hfin3 pos with rfl | rfl | rfl <;> cases bConst <;>
          cases a k <;> cases b k <;> cases c k <;>
          dsimp only [pU, pU', pV, pV', pW, pW'] <;> decide
    · have hev : ∀ τ : Fin 2 → Bool,
          F.eval sem (fun v => if v = 0 then false else if v = 1 then true
            else if v = 2 then x else if v = 3 then y
            else if h : v - 4 < 2 then τ ⟨v - 4, h⟩ else false) = true ↔
          (τ 0 = !x ∧ τ 1 = !y ∧ (if useOr then (x || y) else !(x && y)) = true) := by
        intro τ
        let σ : ℕ → Bool := fun v => if v = 0 then false else if v = 1 then true
          else if v = 2 then x else if v = 3 then y
          else if h : v - 4 < 2 then τ ⟨v - 4, h⟩ else false
        have hσ0 : σ 0 = false := rfl
        have hσ1 : σ 1 = true := rfl
        have hσ2 : σ 2 = x := rfl
        have hσ3 : σ 3 = y := rfl
        have hσ4 : σ 4 = τ 0 := rfl
        have hσ5 : σ 5 = τ 1 := rfl
        have hmain : τ 0 = !x → τ 1 = !y →
            (cMain.eval sem σ = true ↔ (if useOr then (x || y) else !(x && y)) = true) := by
          intro h4 h5
          rw [← hspec x y, mem_langRel, Constraint.eval]
          refine Eq.to_iff (congrArg (fun l => sem r₁ l = true) ?_)
          refine List.ext_getElem (by simp [cMain]) fun k hk1 hk2 => ?_
          simp only [cMain, List.getElem_map, List.getElem_ofFn, tup]
          have hk' : k < arity r₁ := by simpa [cMain] using hk1
          generalize (⟨k, hk'⟩ : Fin (arity r₁)) = idx
          rcases hfin3 pos with rfl | rfl | rfl <;> cases bConst <;>
            cases ha' : a idx <;> cases hb' : b idx <;> cases hc' : c idx <;>
            simp [pU, pU', pV, pV', pW, pW', hσ0, hσ1, hσ2, hσ3, hσ4, hσ5, h4, h5, ha', hb', hc']
        change F.eval sem σ = true ↔ _
        simp only [F, CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          hneqC_eval σ 2 4 hσ0 hσ1, hneqC_eval σ 3 5 hσ0 hσ1, hσ2, hσ3, hσ4, hσ5,
          hne_iff x (τ 0), hne_iff y (τ 1)]
        exact ⟨fun ⟨h4, h5, hm⟩ => ⟨h4, h5, (hmain h4 h5).mp hm⟩,
          fun ⟨h4, h5, hm⟩ => ⟨h4, h5, (hmain h4 h5).mpr hm⟩⟩
      by_cases h : (if useOr then (x || y) else !(x && y)) = true
      · simp only [h, ↓reduceIte]
        have hfilt : (Finset.univ.filter fun τ : Fin 2 → Bool =>
            F.eval sem (fun v => if v = 0 then false else if v = 1 then true
              else if v = 2 then x else if v = 3 then y
              else if h : v - 4 < 2 then τ ⟨v - 4, h⟩ else false) = true) =
            {fun i : Fin 2 => if i = 0 then !x else !y} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hev, h,
            and_true]
          constructor
          · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
          · rintro rfl; simp
        rw [hfilt, Finset.card_singleton]
      · have hf : (if useOr then (x || y) else !(x && y)) = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro τ _; rw [hev]; tauto
  by_cases h000 : tup false false false ∈ langRel arity sem r₁
  · by_cases h110 : tup true true false ∈ langRel arity sem r₁
    · by_cases h101 : tup true false true ∈ langRel arity sem r₁
      · by_cases h011 : tup false true true ∈ langRel arity sem r₁
        · exact ⟨mkPinned false 2 true fun x y => by
            cases x <;> cases y <;> simp [ht001, h101, h011, ht111]⟩
        · exact ⟨mkPinned false 0 false fun x y => by
            cases x <;> cases y <;> simp [h000, ht010, ht001, h011]⟩
      · exact ⟨mkPinned false 1 false fun x y => by
          cases x <;> cases y <;> simp [h000, ht100, ht001, h101]⟩
    · exact ⟨mkPinned false 2 false fun x y => by
        cases x <;> cases y <;> simp [h000, ht100, ht010, h110]⟩
  · by_cases h110 : tup true true false ∈ langRel arity sem r₁
    · exact ⟨mkPinned true 2 false fun x y => by
        cases x <;> cases y <;> simp [h000, ht100, ht010, h110]⟩
    · by_cases h101 : tup true false true ∈ langRel arity sem r₁
      · exact ⟨mkPinned true 1 false fun x y => by
          cases x <;> cases y <;> simp [h000, ht100, ht001, h101]⟩
      · by_cases h011 : tup false true true ∈ langRel arity sem r₁
        · exact ⟨mkPinned true 0 false fun x y => by
            cases x <;> cases y <;> simp [h000, ht010, ht001, h011]⟩
        · -- `tup = {(1,0,0), (0,1,0), (0,0,1)}` (`1-in-3`): witness `w` yields exact `rNand`!
          let cMain : Constraint Rel ℕ :=
            ⟨r₁, List.ofFn fun k =>
              match a k, b k, c k with
              | false, false, false => 0
              | true, true, true => 1
              | true, false, false => 2
              | false, true, true => 4
              | false, true, false => 3
              | true, false, true => 5
              | false, false, true => 6
              | true, true, false => 7⟩
          let F : CSP Rel ℕ := [neqC 2 4, neqC 3 5, neqC 6 7, cMain]
          refine ⟨⟨false, 4, F, ?_, ?_, fun x y => ?_⟩⟩
          · intro cl hcl
            simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hcl
            rcases hcl with rfl | rfl | rfl | rfl <;> simp [neqC, cMain]
          · intro v hv
            simp only [F, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, neqC, cMain, List.mem_ofFn] at hv
            rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rcases hfin4 (colNeq k) with h | h | h | h <;> rw [h] <;> decide
            · rcases hfin4 (colNeq k) with h | h | h | h <;> rw [h] <;> decide
            · rcases hfin4 (colNeq k) with h | h | h | h <;> rw [h] <;> decide
            · cases a k <;> cases b k <;> cases c k <;> decide
          · have hev : ∀ τ : Fin 4 → Bool,
                F.eval sem (fun v => if v = 0 then false else if v = 1 then true
                  else if v = 2 then x else if v = 3 then y
                  else if h : v - 4 < 4 then τ ⟨v - 4, h⟩ else false) = true ↔
                (τ 0 = !x ∧ τ 1 = !y ∧ τ 2 = !(x || y) ∧ τ 3 = (x || y) ∧ (!(x && y)) = true) := by
              intro τ
              let σ : ℕ → Bool := fun v => if v = 0 then false else if v = 1 then true
                else if v = 2 then x else if v = 3 then y
                else if h : v - 4 < 4 then τ ⟨v - 4, h⟩ else false
              have hσ0 : σ 0 = false := rfl
              have hσ1 : σ 1 = true := rfl
              have hσ2 : σ 2 = x := rfl
              have hσ3 : σ 3 = y := rfl
              have hσ4 : σ 4 = τ 0 := rfl
              have hσ5 : σ 5 = τ 1 := rfl
              have hσ6 : σ 6 = τ 2 := rfl
              have hσ7 : σ 7 = τ 3 := rfl
              have hmain : τ 0 = !x → τ 1 = !y → τ 3 = !τ 2 →
                  (cMain.eval sem σ = true ↔ tup x y (τ 2) ∈ langRel arity sem r₁) := by
                intro h4 h5 h7
                rw [mem_langRel, Constraint.eval]
                refine Eq.to_iff (congrArg (fun l => sem r₁ l = true) ?_)
                refine List.ext_getElem (by simp [cMain]) fun k hk1 hk2 => ?_
                simp only [cMain, List.getElem_map, List.getElem_ofFn, tup]
                set idx : Fin (arity r₁) := ⟨k, by simpa [cMain] using hk1⟩
                cases a idx <;> cases b idx <;> cases c idx <;>
                  simp [hσ0, hσ1, hσ2, hσ3, hσ4, hσ5, hσ6, hσ7, h4, h5, h7]
              have htup_iff : ∀ w : Bool,
                  tup x y w ∈ langRel arity sem r₁ ↔ (!(x && y)) = true ∧ w = !(x || y) := by
                intro w
                cases x <;> cases y <;> cases w <;>
                  simp [h000, ht100, ht010, ht001, h110, h101, h011, ht111]
              change F.eval sem σ = true ↔ _
              simp only [F, CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                hneqC_eval σ 2 4 hσ0 hσ1, hneqC_eval σ 3 5 hσ0 hσ1, hneqC_eval σ 6 7 hσ0 hσ1,
                hσ2, hσ3, hσ4, hσ5, hσ6, hσ7, hne_iff x (τ 0), hne_iff y (τ 1),
                hne_iff (τ 2) (τ 3)]
              constructor
              · rintro ⟨h4, h5, h7, hm⟩
                obtain ⟨hnand, hw⟩ := (htup_iff (τ 2)).mp ((hmain h4 h5 h7).mp hm)
                refine ⟨h4, h5, hw, ?_, hnand⟩
                rw [h7, hw, Bool.not_not]
              · rintro ⟨h4, h5, h6, h7, hnand⟩
                have h7' : τ 3 = !τ 2 := by rw [h7, h6, Bool.not_not]
                exact ⟨h4, h5, h7', (hmain h4 h5 h7').mpr ((htup_iff (τ 2)).mpr ⟨hnand, h6⟩)⟩
            by_cases h : (!(x && y)) = true
            · simp only [Bool.false_eq_true, ↓reduceIte, h]
              have hfilt : (Finset.univ.filter fun τ : Fin 4 → Bool =>
                  F.eval sem (fun v => if v = 0 then false else if v = 1 then true
                    else if v = 2 then x else if v = 3 then y
                    else if h : v - 4 < 4 then τ ⟨v - 4, h⟩ else false) = true) =
                  {fun i : Fin 4 => match i with
                    | 0 => !x | 1 => !y | 2 => !(x || y) | 3 => x || y} := by
                ext τ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  hev, h, and_true]
                constructor
                · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption
                · rintro rfl; simp
              rw [hfilt, Finset.card_singleton]
            · have hf : (!(x && y)) = false := Bool.eq_false_iff.mpr h
              simp only [Bool.false_eq_true, ↓reduceIte, hf]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro τ _; rw [hev]; tauto

end Papers.arxiv_1001_4987
