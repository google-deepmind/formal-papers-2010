module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v2,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.CirculantRing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Circulant Interpolation and `Lemma abEqual` (`Kowalczyk.tex:1397-1399`)

Proves unconditionally under standard Lean axioms that `hol3 a a` is `#P`-hard on general 3-regular
multigraphs for every `a ∈ ℂ \ {0, ±1, ±i}` (`lemma_abEqual`), bypassing the counterexample-refuted
Mathematica claim on Gadget 4 at `Kowalczyk.tex:1401` via the reference ring (`CirculantRing`) and
circulant binary chain interpolation (`M10 a a`, `M11 a a`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationCertificate
  Turing.MultiTapeTM
open scoped Matrix BigOperators

/-- Replace every `targetTag` edge in `G` by a `k`-step circulant binary chain (`useU11`), assigning
tag `0` to all newly created edges. -/
private def substEdgeTagCirculant (useU11 : Bool) (targetTag : ℕ) (G : LabeledReg3Grid) (k : ℕ) :
    LabeledReg3Grid :=
  let m := G.graph.edges.length
  let base := G.graph.vertices.foldl max 0 + 1
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  let newVerts := repEdges.flatMap fun e => (List.range (2 * k)).map (base + 2 * k * e + ·)
  let newEdges := G.graph.edges.zipIdx.flatMap fun q =>
    if G.edgeLabels.getD q.2 0 = targetTag then
      circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2)
    else [q.1]
  let newLabels := G.edgeLabels.flatMap fun t =>
    if t = targetTag then List.replicate (3 * k + 1) 0 else [t]
  { graph := ⟨G.graph.vertices ++ newVerts, newEdges⟩
    edgeLabels := newLabels
    unaryPins := G.unaryPins }

private theorem isValidLabeledReg3Grid_substEdgeTagCirculant (useU11 : Bool) (targetTag : ℕ)
    {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G) (k : ℕ) :
    IsValidLabeledReg3Grid (substEdgeTagCirculant useU11 targetTag G k) := by
  set m := G.graph.edges.length
  set base := G.graph.vertices.foldl max 0 + 1
  set repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  have hVlt : ∀ v ∈ G.graph.vertices, v < base := fun v hv =>
    Nat.lt_succ_of_le (foldl_max_ge_mem hv 0)
  have hrep_nod : repEdges.Nodup := List.nodup_range.filter _
  have hnodNew :
      (repEdges.flatMap fun e => (List.range (2 * k)).map (base + 2 * k * e + ·)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => List.nodup_range.map fun a b h => by omega, ?_⟩
    exact hrep_nod.imp_of_mem fun {e₁ e₂} _ _ hne =>
      List.disjoint_left.mpr fun w hw1 hw2 => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw1
        obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hw2
        have haLt := List.mem_range.mp ha; have hbLt := List.mem_range.mp hb
        by_cases hlt : e₁ < e₂
        · have : 2 * k * (e₁ + 1) ≤ 2 * k * e₂ := Nat.mul_le_mul_left _ hlt
          have : 2 * k * (e₁ + 1) = 2 * k * e₁ + 2 * k := by ring
          omega
        · have hgt : e₂ < e₁ := by omega
          have : 2 * k * (e₂ + 1) ≤ 2 * k * e₁ := Nat.mul_le_mul_left _ hgt
          have : 2 * k * (e₂ + 1) = 2 * k * e₂ + 2 * k := by ring
          omega
  have hnod : (substEdgeTagCirculant useU11 targetTag G k).graph.vertices.Nodup := by
    change (G.graph.vertices ++ _).Nodup
    rw [List.nodup_append]
    refine ⟨hG.1, hnodNew, fun a ha b hb hab => ?_⟩
    subst hab; have := hVlt a ha
    obtain ⟨e, _, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hb'; omega
  have hlen : (substEdgeTagCirculant useU11 targetTag G k).edgeLabels.length =
      (substEdgeTagCirculant useU11 targetTag G k).graph.edges.length := by
    simp only [substEdgeTagCirculant, List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp [hG.2.1]) fun i hi _ => ?_
    have hiLt : i < G.graph.edges.length := by simpa [hG.2.1] using hi
    have hiL : i < G.edgeLabels.length := by rw [hG.2.1]; exact hiLt
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem _ _ hiL]
    split_ifs <;> simp [circChainEdges_length]
  have hend : ∀ e ∈ (substEdgeTagCirculant useU11 targetTag G k).graph.edges,
      e.1 ∈ (substEdgeTagCirculant useU11 targetTag G k).graph.vertices ∧
      e.2 ∈ (substEdgeTagCirculant useU11 targetTag G k).graph.vertices := by
    intro e he
    simp only [substEdgeTagCirculant, List.mem_flatMap] at he ⊢
    obtain ⟨⟨ed, idx⟩, hq, he'⟩ := he
    have hget : G.graph.edges[idx]? = some ed := by
      simpa using List.mem_zipIdx_iff_getElem?.mp hq
    obtain ⟨hidxLt, hEq⟩ := List.getElem?_eq_some_iff.mp hget
    have hedMem : ed ∈ G.graph.edges := by rw [← hEq]; exact List.getElem_mem hidxLt
    obtain ⟨h1, h2⟩ := hG.2.2.1 ed hedMem
    by_cases ht : G.edgeLabels.getD idx 0 = targetTag
    · simp only [ht, ↓reduceIte] at he'
      obtain ⟨he1, he2⟩ := circChainEdges_endpoints useU11 k ed.1 ed.2 (base + 2 * k * idx) he'
      have hidxRep : idx ∈ repEdges := List.mem_filter.mpr
        ⟨List.mem_range.mpr hidxLt, decide_eq_true ht⟩
      have hmemOf : ∀ w, w = ed.1 ∨ w = ed.2 ∨
          (base + 2 * k * idx ≤ w ∧ w < base + 2 * k * idx + 2 * k) →
          w ∈ G.graph.vertices ++ repEdges.flatMap fun e =>
            (List.range (2 * k)).map (base + 2 * k * e + ·) := fun w hw => by
        rcases hw with rfl | rfl | ⟨hlo, hhi⟩
        · exact List.mem_append_left _ h1
        · exact List.mem_append_left _ h2
        · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, hidxRep,
            List.mem_map.mpr ⟨w - (base + 2 * k * idx), List.mem_range.mpr (by omega), by omega⟩⟩)
      exact ⟨hmemOf e.1 he1, hmemOf e.2 he2⟩
    · simp only [ht, ↓reduceIte, List.mem_singleton] at he'; subst he'
      exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
  have hpinMem : ∀ p ∈ (substEdgeTagCirculant useU11 targetTag G k).unaryPins,
      p.1 ∈ (substEdgeTagCirculant useU11 targetTag G k).graph.vertices :=
    fun p hp => List.mem_append_left _ (hG.2.2.2.1 p hp)
  refine ⟨hnod, hlen, hend, hpinMem, fun w hw => ?_⟩
  have hdegGen : ∀ (vs : List ℕ) (w : ℕ),
      vertDeg ⟨vs, (substEdgeTagCirculant useU11 targetTag G k).graph.edges⟩ w =
        vertDeg G.graph w +
          if ∃ e ∈ repEdges, base + 2 * k * e ≤ w ∧ w < base + 2 * k * e + 2 * k then 3 else 0 := by
    intro vs w
    have hsumFlat : ∀ (l : List ((ℕ × ℕ) × ℕ)),
        (∀ q ∈ l, q.1.1 < base ∧ q.1.2 < base) →
        (l.map Prod.snd).Nodup →
        vertDeg ⟨vs, l.flatMap fun q =>
          if G.edgeLabels.getD q.2 0 = targetTag then
            circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2)
          else [q.1]⟩ w =
        vertDeg ⟨vs, l.map Prod.fst⟩ w +
          (l.map fun q =>
            if G.edgeLabels.getD q.2 0 = targetTag ∧
                base + 2 * k * q.2 ≤ w ∧ w < base + 2 * k * q.2 + 2 * k then 3 else 0).sum := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons q t ih =>
          intro hbd hnd
          have hq := hbd q (List.mem_cons_self ..)
          have hnd' := (List.nodup_cons.mp hnd).2
          rw [List.flatMap_cons, vertDeg_append,
            ih (fun r hr => hbd r (List.mem_cons_of_mem _ hr)) hnd']
          simp only [List.map_cons, List.sum_cons]
          have hhead : vertDeg ⟨vs, q.1 :: t.map Prod.fst⟩ w =
              ((if q.1.1 = w then 1 else 0) + (if q.1.2 = w then 1 else 0)) +
                vertDeg ⟨vs, t.map Prod.fst⟩ w := vertDeg_cons vs q.1 (t.map Prod.fst) w
          rw [hhead]
          by_cases ht : G.edgeLabels.getD q.2 0 = targetTag
          · simp only [ht, ↓reduceIte, true_and]
            rw [vertDeg_circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2)
              (by omega) (by omega) vs w]
            simp only [eq_comm (a := w)]; omega
          · simp only [ht, ↓reduceIte, false_and, zero_add]
            simp only [vertDeg_cons, vertDeg_nil, add_zero]
            omega
    have hbdZip : ∀ q ∈ G.graph.edges.zipIdx, q.1.1 < base ∧ q.1.2 < base := fun q hq => by
      have h1 : G.graph.edges[q.2]? = some q.1 := by
        simpa using List.mem_zipIdx_iff_getElem?.mp hq
      obtain ⟨h, hEq⟩ := List.getElem?_eq_some_iff.mp h1
      have hmem : q.1 ∈ G.graph.edges := by rw [← hEq]; exact List.getElem_mem h
      obtain ⟨ha, hb⟩ := hG.2.2.1 q.1 hmem
      exact ⟨hVlt _ ha, hVlt _ hb⟩
    have hndZip : (G.graph.edges.zipIdx.map Prod.snd).Nodup := by
      have hsnd : G.graph.edges.zipIdx.map Prod.snd = List.range G.graph.edges.length :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      rw [hsnd]; exact List.nodup_range
    have hfst : G.graph.edges.zipIdx.map Prod.fst = G.graph.edges :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    have hstep := hsumFlat G.graph.edges.zipIdx hbdZip hndZip
    rw [hfst] at hstep
    dsimp only [substEdgeTagCirculant]
    rw [show vertDeg ⟨vs, G.graph.edges.zipIdx.flatMap fun q =>
        if G.edgeLabels.getD q.2 0 = targetTag then
          circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2)
        else [q.1]⟩ w =
        vertDeg ⟨vs, G.graph.edges⟩ w +
          (G.graph.edges.zipIdx.map fun q =>
            if G.edgeLabels.getD q.2 0 = targetTag ∧
                base + 2 * k * q.2 ≤ w ∧ w < base + 2 * k * q.2 + 2 * k then 3 else 0).sum
        from hstep]
    change vertDeg G.graph w + _ = vertDeg G.graph w + _
    congr 1
    have hzipRange : (G.graph.edges.zipIdx.map fun q =>
        if G.edgeLabels.getD q.2 0 = targetTag ∧
            base + 2 * k * q.2 ≤ w ∧ w < base + 2 * k * q.2 + 2 * k then 3 else 0) =
        ((List.range m).map fun idx =>
          if G.edgeLabels.getD idx 0 = targetTag ∧
              base + 2 * k * idx ≤ w ∧ w < base + 2 * k * idx + 2 * k then 3 else 0) := by
      apply List.ext_getElem (by simp [m]) fun i hi _ => by simp
    rw [hzipRange]
    by_cases hex : ∃ e ∈ repEdges, base + 2 * k * e ≤ w ∧ w < base + 2 * k * e + 2 * k
    · rw [ite_eq_left hex]
      obtain ⟨e₀, he₀, hlo, hhi⟩ := hex
      have he₀Lt : e₀ < m := List.mem_range.mp (List.mem_filter.mp he₀).1
      have he₀Tag : G.edgeLabels.getD e₀ 0 = targetTag :=
        of_decide_eq_true (List.mem_filter.mp he₀).2
      have h3 : ((List.range m).map fun idx =>
          if G.edgeLabels.getD idx 0 = targetTag ∧
              base + 2 * k * idx ≤ w ∧ w < base + 2 * k * idx + 2 * k then 3 else 0) =
          ((List.range m).map fun idx => if idx = e₀ then 3 else 0) := by
        apply List.ext_getElem (by simp) fun i hi _ => ?_
        have hiLt : i < m := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        by_cases hie : i = e₀
        · subst hie; rw [ite_eq_left ⟨he₀Tag, hlo, hhi⟩, ite_eq_left rfl]
        · have hdisj : ¬ (base + 2 * k * i ≤ w ∧ w < base + 2 * k * i + 2 * k) := by
            intro ⟨h1, h2⟩
            by_cases hlt : i < e₀
            · have : 2 * k * (i + 1) ≤ 2 * k * e₀ := Nat.mul_le_mul_left _ hlt
              have : 2 * k * (i + 1) = 2 * k * i + 2 * k := by ring
              omega
            · have hgt : e₀ < i := by omega
              have : 2 * k * (e₀ + 1) ≤ 2 * k * i := Nat.mul_le_mul_left _ hgt
              have : 2 * k * (e₀ + 1) = 2 * k * e₀ + 2 * k := by ring
              omega
          simp [hie, hdisj]
      rw [h3]
      have hgen : ∀ n, ((List.range n).map fun idx => if idx = e₀ then 3 else 0).sum =
          if e₀ < n then 3 else 0 := fun n => by
        induction n with
        | zero => simp
        | succ n ihn =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ihn]
            by_cases h : e₀ = n
            · subst h; simp
            · have hiff : e₀ < n + 1 ↔ e₀ < n := by omega
              simp [Ne.symm h, hiff]
      simpa [he₀Lt] using hgen m
    · rw [ite_eq_right hex]
      apply List.sum_eq_zero; intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
      have hidxLt : idx < m := List.mem_range.mp hidx
      by_cases hc : G.edgeLabels.getD idx 0 = targetTag ∧
          base + 2 * k * idx ≤ w ∧ w < base + 2 * k * idx + 2 * k
      · exact absurd ⟨idx, List.mem_filter.mpr ⟨List.mem_range.mpr hidxLt,
          decide_eq_true hc.1⟩, hc.2.1, hc.2.2⟩ hex
      · exact ite_eq_right hc
  rw [hdegGen]
  rcases List.mem_append.mp hw with hwG | hwN
  · have hlt := hVlt w hwG
    have hnot : ¬ ∃ e ∈ repEdges, base + 2 * k * e ≤ w ∧ w < base + 2 * k * e + 2 * k := by
      rintro ⟨e, _, hlo, _⟩; omega
    rw [ite_eq_right hnot, add_zero]
    exact hG.2.2.2.2 w hwG
  · obtain ⟨e, he, hwN'⟩ := List.mem_flatMap.mp hwN
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hwN'
    have htLt : t < 2 * k := List.mem_range.mp ht
    have hG0 : vertDeg G.graph (base + 2 * k * e + t) = 0 :=
      vertDeg_eq_zero_of_ne _ _ _ fun ed hed => by
        obtain ⟨h1, h2⟩ := hG.2.2.1 ed hed
        have := hVlt _ h1; have := hVlt _ h2; constructor <;> omega
    have hP0 : pinDeg (substEdgeTagCirculant useU11 targetTag G k) (base + 2 * k * e + t) = 0 := by
      rw [pinDeg_eq_countP]
      apply List.countP_eq_zero.mpr; intro p hp
      have h1 := hVlt _ (hG.2.2.2.1 p hp); simp; omega
    have hex : ∃ e' ∈ repEdges, base + 2 * k * e' ≤ base + 2 * k * e + t ∧
        base + 2 * k * e + t < base + 2 * k * e' + 2 * k :=
      ⟨e, he, by omega, by omega⟩
    rw [hG0, hP0, ite_eq_left hex]

private theorem substEdgeTagCirculant_zip (a : ℂ) (useU11 : Bool) (targetTag : ℕ)
    (binSigs : ℕ → SymSig 2) (h0 : binSigs 0 = edgeSig a a) (G : LabeledReg3Grid)
    (k base : ℕ) (fG fG' : ℕ → Bool) (hfG : ∀ v ∈ G.graph.vertices, fG' v = fG v)
    (lE : List ((ℕ × ℕ) × ℕ)) (lL : List ℕ) (hlen : lE.length = lL.length)
    (hmatch : ∀ i (hi : i < lE.length), G.edgeLabels.getD lE[i].2 0 = lL[i]'(by omega))
    (hmem : ∀ q ∈ lE, q.1.1 ∈ G.graph.vertices ∧ q.1.2 ∈ G.graph.vertices) :
    let es := lE.flatMap fun q =>
      if G.edgeLabels.getD q.2 0 = targetTag then
        circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2)
      else [q.1]
    let ls := lL.flatMap fun t => if t = targetTag then List.replicate (3 * k + 1) 0 else [t]
    (es.zipIdx.map fun q =>
      let f := binSigs (ls.getD q.2 0)
      edgeWeight (f 0) (f 1) (f 2) (fG' q.1.1) (fG' q.1.2)).prod =
    (lE.map fun q =>
      if G.edgeLabels.getD q.2 0 = targetTag then
        circChainProd a useU11 k q.1.1 q.1.2 (base + 2 * k * q.2) fG'
      else
        let f := binSigs (G.edgeLabels.getD q.2 0)
        edgeWeight (f 0) (f 1) (f 2) (fG q.1.1) (fG q.1.2)).prod := by
  induction lE generalizing lL with
  | nil => cases lL with | nil => simp | cons _ _ => simp at hlen
  | cons q t ih =>
      cases lL with
      | nil => simp at hlen
      | cons l tl =>
          have hqLab : G.edgeLabels.getD q.2 0 = l := hmatch 0 (by simp)
          have hqMem := hmem q (List.mem_cons_self ..)
          have htl := ih tl (by simpa using hlen)
            (fun i hi => hmatch (i + 1) (by simpa using Nat.succ_lt_succ hi))
            (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
          dsimp only at htl ⊢
          simp only [List.flatMap_cons, List.zipIdx_append, Nat.zero_add, List.map_append,
            List.prod_append, List.map_cons, List.prod_cons]
          set headE := if G.edgeLabels.getD q.2 0 = targetTag then
            circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2) else [q.1]
          set headL := if l = targetTag then List.replicate (3 * k + 1) 0 else [l]
          have hheadLen : headE.length = headL.length := by
            dsimp [headE, headL]; rw [hqLab]; split_ifs <;> simp [circChainEdges_length]
          have htailShift : ((t.flatMap fun q =>
              if G.edgeLabels.getD q.2 0 = targetTag then
                circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2) else [q.1]).zipIdx
                headE.length |>.map fun r =>
              let f := binSigs ((headL ++ tl.flatMap fun t =>
                if t = targetTag then List.replicate (3 * k + 1) 0 else [t]).getD r.2 0)
              edgeWeight (f 0) (f 1) (f 2) (fG' r.1.1) (fG' r.1.2)) =
              ((t.flatMap fun q =>
                if G.edgeLabels.getD q.2 0 = targetTag then
                  circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2) else [q.1]).zipIdx.map
                fun r =>
                let f := binSigs ((tl.flatMap fun t =>
                  if t = targetTag then List.replicate (3 * k + 1) 0 else [t]).getD r.2 0)
                edgeWeight (f 0) (f 1) (f 2) (fG' r.1.1) (fG' r.1.2)) := by
            apply List.ext_getElem (by simp) fun i hi _ => ?_
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            have hgetL : (headL ++ tl.flatMap fun t =>
                if t = targetTag then List.replicate (3 * k + 1) 0 else [t]).getD
                  (headE.length + i) 0 =
                (tl.flatMap fun t =>
                  if t = targetTag then List.replicate (3 * k + 1) 0 else [t]).getD i 0 := by
              rw [hheadLen]
              by_cases hlt : i < (tl.flatMap fun t =>
                  if t = targetTag then List.replicate (3 * k + 1) 0 else [t]).length
              · rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega)]
                simp only [List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hlt]
              · rw [List.getD_eq_default _ _ (by simp only [List.length_append]; omega),
                  List.getD_eq_default _ _ (by omega)]
            rw [hgetL]
          dsimp only at htailShift
          rw [htailShift, htl]; congr 1
          by_cases ht : G.edgeLabels.getD q.2 0 = targetTag
          · have hlEq : l = targetTag := hqLab.symm.trans ht
            have hheadE : headE = circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2) :=
              ite_eq_left ht
            have hheadL : headL = List.replicate (3 * k + 1) 0 := ite_eq_left hlEq
            rw [hheadE, ite_eq_left ht, circChainProd_eq]
            congr 1; apply List.ext_getElem (by simp) fun i hi _ => ?_
            have hiLt : i < (circChainEdges useU11 k q.1.1 q.1.2 (base + 2 * k * q.2)).length := by
              simpa using hi
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            have hget0 : (headL ++ tl.flatMap fun t =>
                if t = targetTag then List.replicate (3 * k + 1) 0 else [t]).getD i 0 = 0 := by
              have hiL : i < headL.length := by rw [← hheadLen, hheadE]; exact hiLt
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hiL]
              simp [hheadL]
            rw [hget0, h0]; rfl
          · have hlNe : l ≠ targetTag := by rwa [← hqLab]
            have hheadE : headE = [q.1] := ite_eq_right ht
            have hheadL : headL = [l] := ite_eq_right hlNe
            rw [hheadE, hheadL, ite_eq_right ht]
            simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one, List.cons_append, List.getD_cons_zero,
              hqLab, hfG _ hqMem.1, hfG _ hqMem.2]

private theorem substEdgeTagCirculant_rhs (a : ℂ) (useU11 : Bool) (targetTag : ℕ)
    (binSigs : ℕ → SymSig 2) (G : LabeledReg3Grid) (k : ℕ)
    (σ : Fin G.graph.vertices.length → Bool) :
    let M := if useU11 then M11 a a else M10 a a
    let m := G.graph.edges.length
    let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
    let T : Finset (Fin m) := Finset.univ.filter fun e => G.edgeLabels.getD e.val 0 = targetTag
    have hrep_lt : ∀ r : Fin repEdges.length, repEdges[r.val] < m ∧
        G.edgeLabels.getD repEdges[r.val] 0 = targetTag := fun r => by
      have hmem := List.mem_filter.mp (List.getElem_mem r.isLt)
      exact ⟨List.mem_range.mp hmem.1, of_decide_eq_true hmem.2⟩
    (G.graph.edges.zipIdx.map fun q =>
      let f := Function.update binSigs targetTag (symSigOfMat (M ^ k * edgeMat a a))
        (G.edgeLabels.getD q.2 0)
      edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ q.1.1) (assignAt G.graph σ q.1.2)).prod =
    (∏ e ∈ Tᶜ,
      let f := binSigs (G.edgeLabels.getD e.val 0)
      edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
        (assignAt G.graph σ G.graph.edges[e.val].2)) *
    (∏ r : Fin repEdges.length,
      (M ^ k * edgeMat a a)
        (boolToFin2 (assignAt G.graph σ (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1))
        (boolToFin2 (assignAt G.graph σ (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2))) := by
  intro M m repEdges T hrep_lt
  have hprodF : (G.graph.edges.zipIdx.map fun q =>
      let f := Function.update binSigs targetTag (symSigOfMat (M ^ k * edgeMat a a))
        (G.edgeLabels.getD q.2 0)
      edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ q.1.1) (assignAt G.graph σ q.1.2)).prod =
      ∏ e : Fin m,
        let f := Function.update binSigs targetTag (symSigOfMat (M ^ k * edgeMat a a))
          (G.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2) := by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp [m]) fun i hi _ => by simp
  rw [hprodF, ← Finset.prod_compl_mul_prod T]
  congr 1
  · refine Finset.prod_congr rfl fun e he => ?_
    have hne : G.edgeLabels.getD e.val 0 ≠ targetTag := by simpa [T] using he
    dsimp only
    rw [Function.update_of_ne hne]
  · let emb : Fin repEdges.length ↪ Fin m :=
      ⟨fun r => ⟨repEdges[r.val], (hrep_lt r).1⟩, fun r₁ r₂ h => by
        have hnodR : repEdges.Nodup := List.nodup_range.filter _
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodR).mp (congrArg Fin.val h))⟩
    have hTmap : T = Finset.univ.map emb := by
      ext e
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro ht
        have hmem : e.val ∈ repEdges := List.mem_filter.mpr
          ⟨List.mem_range.mpr e.isLt, decide_eq_true ht⟩
        obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨r, hr⟩, Fin.ext hre⟩
      · rintro ⟨r, rfl⟩; exact (hrep_lt r).2
    rw [hTmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hsymM : (M ^ k * edgeMat a a) 1 0 = (M ^ k * edgeMat a a) 0 1 := by
      cases useU11
      · have hM10 : M10 a a = !![a ^ 3 + 1, a ^ 2 + a; a ^ 2 + a, a ^ 3 + 1] := by
          ext i j
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · rw [M10_row_zero]
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp [add_comm]
          · rw [M10_row_one]
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp [add_comm]
        have hcirc := circulant_pow_mul_edgeMat (p := a ^ 3 + 1) (q := a ^ 2 + a) (a := a) k
        simp only [M, Bool.false_eq_true, ↓reduceIte, hM10, hcirc]; rfl
      · have hM11 : M11 a a = !![a ^ 3 + a ^ 2, a ^ 2 + a; a ^ 2 + a, a ^ 3 + a ^ 2] := by
          ext i j
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · rw [M11_row_zero]
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> ring
          · rw [M11_row_one]
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp
            ring
        have hcirc := circulant_pow_mul_edgeMat (p := a ^ 3 + a ^ 2) (q := a ^ 2 + a) (a := a) k
        simp only [M, ↓reduceIte, hM11, hcirc]; rfl
    have htag : G.edgeLabels.getD (emb r).val 0 = targetTag := (hrep_lt r).2
    have hupd : Function.update binSigs targetTag (symSigOfMat (M ^ k * edgeMat a a))
        (G.edgeLabels.getD (emb r).val 0) = symSigOfMat (M ^ k * edgeMat a a) := by
      rw [htag, Function.update_self]
    dsimp only
    rw [hupd, edgeWeight_symSigOfMat hsymM]
    change matWeight (M ^ k * edgeMat a a)
      (assignAt G.graph σ (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1)
      (assignAt G.graph σ (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2) = _
    cases assignAt G.graph σ (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1 <;>
      cases assignAt G.graph σ (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2 <;> simp

private theorem substEdgeTagCirculant_splitV (useU11 : Bool) (targetTag : ℕ)
    {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G) (k : ℕ) :
    let G' := substEdgeTagCirculant useU11 targetTag G k
    let m := G.graph.edges.length
    let base := G.graph.vertices.foldl max 0 + 1
    let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
    ∃ splitV : (Fin G.graph.vertices.length → Bool) ×
        (Fin repEdges.length → Fin (2 * k) → Bool) ≃ (Fin G'.graph.vertices.length → Bool),
      (∀ σ τ v, v ∈ G.graph.vertices →
        assignAt G'.graph (splitV (σ, τ)) v = assignAt G.graph σ v) ∧
      (∀ σ τ (r : Fin repEdges.length) (t : Fin (2 * k)),
        assignAt G'.graph (splitV (σ, τ)) (base + 2 * k * repEdges[r.val] + t.val) = τ r t) := by
  intro G' m base repEdges
  have hG'valid := isValidLabeledReg3Grid_substEdgeTagCirculant useU11 targetTag hG k
  have hNewLen :
      (repEdges.flatMap fun e => (List.range (2 * k)).map (base + 2 * k * e + ·)).length =
      repEdges.length * (2 * k) := by
    simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]
  have hVlen : G'.graph.vertices.length = G.graph.vertices.length + repEdges.length * (2 * k) := by
    dsimp only [G', substEdgeTagCirculant]
    rw [List.length_append]
    exact congrArg (G.graph.vertices.length + ·) hNewLen
  let eNew : (Fin repEdges.length → Fin (2 * k) → Bool) ≃
      (Fin (repEdges.length * (2 * k)) → Bool) :=
    { toFun := fun f i =>
        have h2k : 0 < 2 * k := Nat.pos_of_ne_zero fun h => by
          rw [h, Nat.mul_zero] at i; exact i.elim0
        f ⟨i.val / (2 * k),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩
          ⟨i.val % (2 * k), Nat.mod_lt _ h2k⟩
      invFun := fun g r t => g ⟨r.val * (2 * k) + t.val, by
        have : (r.val + 1) * (2 * k) ≤ repEdges.length * (2 * k) :=
          Nat.mul_le_mul_right _ r.isLt
        have : r.val * (2 * k) + 2 * k = (r.val + 1) * (2 * k) := by ring
        omega⟩
      left_inv := fun f => funext fun r => funext fun t => by
        have h2k : 0 < 2 * k := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
        have h1 : (r.val * (2 * k) + t.val) / (2 * k) = r.val := by
          rw [mul_comm, Nat.mul_add_div h2k, Nat.div_eq_of_lt t.isLt, add_zero]
        have h2 : (r.val * (2 * k) + t.val) % (2 * k) = t.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        simp only [h1, h2]
      right_inv := fun g => funext fun i => by
        have h2k : 0 < 2 * k := Nat.pos_of_ne_zero fun h => by
          rw [h, Nat.mul_zero] at i; exact i.elim0
        dsimp only; congr 1; apply Fin.ext
        dsimp only
        rw [mul_comm (i.val / (2 * k)), Nat.div_add_mod] }
  let splitV : (Fin G.graph.vertices.length → Bool) ×
      (Fin repEdges.length → Fin (2 * k) → Bool) ≃ (Fin G'.graph.vertices.length → Bool) :=
    ((Equiv.refl _).prodCongr eNew).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin G.graph.vertices.length)
        (Fin (repEdges.length * (2 * k))) Bool).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hVlen.symm)) (Equiv.refl Bool))
  refine ⟨splitV, fun σ τ v hv => ?_, fun σ τ r t => ?_⟩
  · obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hv
    have hj' : j < G'.graph.vertices.length := by rw [hVlen]; omega
    have hget : G'.graph.vertices[j]'hj' = v := by
      have hjApp : j < (G.graph.vertices ++ repEdges.flatMap fun e =>
          (List.range (2 * k)).map (base + 2 * k * e + ·)).length := hj'
      have hApp : (G.graph.vertices ++ repEdges.flatMap fun e =>
          (List.range (2 * k)).map (base + 2 * k * e + ·))[j]'hjApp = v := by
        rw [List.getElem_append_left hj, hvj]
      exact hApp
    have h1 := assignAt_getElem G'.graph hG'valid.1 (splitV (σ, τ)) ⟨j, hj'⟩
    have h2 := assignAt_getElem G.graph hG.1 σ ⟨j, hj⟩
    rw [hget] at h1; rw [hvj] at h2; rw [h1, h2]
    simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have hc : (finCongr hVlen.symm).symm ⟨j, hj'⟩ = Fin.castAdd _ ⟨j, hj⟩ := Fin.ext rfl
    rw [hc, finSumFinEquiv_symm_apply_castAdd]; rfl
  · have hidx : r.val * (2 * k) + t.val < repEdges.length * (2 * k) := by
      have : (r.val + 1) * (2 * k) ≤ repEdges.length * (2 * k) := Nat.mul_le_mul_right _ r.isLt
      have : r.val * (2 * k) + 2 * k = (r.val + 1) * (2 * k) := by ring
      omega
    have hj' : G.graph.vertices.length + (r.val * (2 * k) + t.val) < G'.graph.vertices.length := by
      rw [hVlen]; omega
    have hflatGet : ∀ (l : List ℕ) (r' : ℕ) (hr' : r' < l.length) (t' : ℕ) (ht' : t' < 2 * k),
        (l.flatMap fun e => (List.range (2 * k)).map (base + 2 * k * e + ·))[r' * (2 * k) + t']'(by
          simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
            List.sum_replicate, smul_eq_mul]
          have : (r' + 1) * (2 * k) ≤ l.length * (2 * k) := Nat.mul_le_mul_right _ hr'
          have : r' * (2 * k) + 2 * k = (r' + 1) * (2 * k) := by ring
          omega) = base + 2 * k * l[r'] + t' := by
      intro l; induction l with
      | nil => intro _ h; exact (Nat.not_lt_zero _ h).elim
      | cons hd tl ih =>
          intro r' hr' t' ht'
          simp only [List.flatMap_cons]
          cases r' with
          | zero =>
              simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
              rw [List.getElem_append_left
                (by simp only [List.length_map, List.length_range]; exact ht')]
              simp
          | succ r' =>
              have hlenH : ((List.range (2 * k)).map (base + 2 * k * hd + ·)).length = 2 * k := by
                simp
              have hmul : (r' + 1) * (2 * k) = r' * (2 * k) + 2 * k := by ring
              rw [List.getElem_append_right (by rw [hlenH, hmul]; omega)]
              have hsub : (r' + 1) * (2 * k) + t' -
                  ((List.range (2 * k)).map (base + 2 * k * hd + ·)).length =
                  r' * (2 * k) + t' := by rw [hlenH, hmul]; omega
              simp only [hsub, List.getElem_cons_succ]
              exact ih r' (Nat.lt_of_succ_lt_succ hr') t' ht'
    have hget : G'.graph.vertices[G.graph.vertices.length + (r.val * (2 * k) + t.val)]'hj' =
        base + 2 * k * repEdges[r.val] + t.val := by
      let nv := repEdges.flatMap fun e => (List.range (2 * k)).map (base + 2 * k * e + ·)
      let idx := G.graph.vertices.length + (r.val * (2 * k) + t.val)
      have hjApp : idx < (G.graph.vertices ++ nv).length := hj'
      have hApp : (G.graph.vertices ++ nv)[idx]'hjApp = base + 2 * k * repEdges[r.val] + t.val := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact hflatGet repEdges r.val r.isLt t.val t.isLt
      exact hApp
    have h1 := assignAt_getElem G'.graph hG'valid.1 (splitV (σ, τ))
      ⟨G.graph.vertices.length + (r.val * (2 * k) + t.val), hj'⟩
    rw [hget] at h1; rw [h1]
    simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have hc : (finCongr hVlen.symm).symm
        ⟨G.graph.vertices.length + (r.val * (2 * k) + t.val), hj'⟩ =
        Fin.natAdd G.graph.vertices.length ⟨r.val * (2 * k) + t.val, hidx⟩ := Fin.ext rfl
    rw [hc, finSumFinEquiv_symm_apply_natAdd]
    change eNew τ ⟨r.val * (2 * k) + t.val, hidx⟩ = τ r t
    have h2k : 0 < 2 * k := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
    have h1' : (r.val * (2 * k) + t.val) / (2 * k) = r.val := by
      rw [mul_comm, Nat.mul_add_div h2k, Nat.div_eq_of_lt t.isLt, add_zero]
    have h2' : (r.val * (2 * k) + t.val) % (2 * k) = t.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    simp only [eNew, Equiv.coe_fn_mk, h1', h2']

private theorem hol3LabeledRaw_substEdgeTagCirculant (a : ℂ) (useU11 : Bool) (targetTag : ℕ)
    (binSigs : ℕ → SymSig 2) (h0 : binSigs 0 = edgeSig a a)
    {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G) (hNoPin : G.unaryPins = []) (k : ℕ) :
    let M := if useU11 then M11 a a else M10 a a
    hol3LabeledRaw binSigs (fun _ => ![0, 0]) (substEdgeTagCirculant useU11 targetTag G k) =
      hol3LabeledRaw (Function.update binSigs targetTag (symSigOfMat (M ^ k * edgeMat a a)))
        (fun _ => ![0, 0]) G := by
  intro M
  set G' := substEdgeTagCirculant useU11 targetTag G k
  set m := G.graph.edges.length
  set base := G.graph.vertices.foldl max 0 + 1
  set repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  have hVlt : ∀ v ∈ G.graph.vertices, v < base := fun v hv =>
    Nat.lt_succ_of_le (foldl_max_ge_mem hv 0)
  have hrep_lt : ∀ r : Fin repEdges.length, repEdges[r.val] < m ∧
      G.edgeLabels.getD repEdges[r.val] 0 = targetTag := fun r => by
    have hmem := List.mem_filter.mp (List.getElem_mem r.isLt)
    exact ⟨List.mem_range.mp hmem.1, of_decide_eq_true hmem.2⟩
  obtain ⟨splitV, hAtG, hAtNew⟩ := substEdgeTagCirculant_splitV useU11 targetTag hG k
  have hNoPin' : G'.unaryPins = [] := hNoPin
  have hDropPins : ∀ (H : LabeledReg3Grid) (bs : ℕ → SymSig 2), H.unaryPins = [] →
      hol3LabeledRaw bs (fun _ => ![0, 0]) H =
        ∑ σ : Fin H.graph.vertices.length → Bool,
          (H.graph.edges.zipIdx.map fun q =>
            let f := bs (H.edgeLabels.getD q.2 0)
            edgeWeight (f 0) (f 1) (f 2)
              (assignAt H.graph σ q.1.1) (assignAt H.graph σ q.1.2)).prod := by
    intro H bs hNP
    rw [hol3LabeledRaw_eq_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp : (∏ k : Fin H.unaryPins.length,
        let u := (fun _ : ℕ => (![0, 0] : SymSig 1)) H.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt H.graph σ H.unaryPins[k.val].1)) = 1 :=
      Finset.prod_eq_one fun j _ => by
        have hlt : j.val < 0 := by rw [← List.length_nil, ← hNP]; exact j.isLt
        exact (Nat.not_lt_zero _ hlt).elim
    rw [hp, mul_one, ← List.prod_ofFn]
    congr 1; apply List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hDropPins G' binSigs hNoPin', hDropPins G _ hNoPin, ← Equiv.sum_comp splitV,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  -- Express edge-product of G' as product over original edges e < m
  have hEdgeProd : ∀ τ : Fin repEdges.length → Fin (2 * k) → Bool,
      (G'.graph.edges.zipIdx.map fun q =>
        let f := binSigs (G'.edgeLabels.getD q.2 0)
        edgeWeight (f 0) (f 1) (f 2) (assignAt G'.graph (splitV (σ, τ)) q.1.1)
          (assignAt G'.graph (splitV (σ, τ)) q.1.2)).prod =
      (∏ e : Fin m,
        if G.edgeLabels.getD e.val 0 = targetTag then
          circChainProd a useU11 k G.graph.edges[e.val].1 G.graph.edges[e.val].2
            (base + 2 * k * e.val) (assignAt G'.graph (splitV (σ, τ)))
        else
          let f := binSigs (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
            (assignAt G.graph σ G.graph.edges[e.val].2)) := by
    intro τ
    have hmain := substEdgeTagCirculant_zip a useU11 targetTag binSigs h0 G k base
      (assignAt G.graph σ) (assignAt G'.graph (splitV (σ, τ))) (hAtG σ τ)
      G.graph.edges.zipIdx G.edgeLabels (by rw [List.length_zipIdx, hG.2.1.symm])
      (fun i hi => by
        have hiLt : i < G.edgeLabels.length := by rw [hG.2.1]; simpa using hi
        rw [List.getElem_zipIdx]; simp only [Nat.zero_add]
        exact List.getD_eq_getElem G.edgeLabels 0 hiLt)
      (fun q hq => by
        have h1 : G.graph.edges[q.2]? = some q.1 := by
          simpa using List.mem_zipIdx_iff_getElem?.mp hq
        obtain ⟨h, hEq⟩ := List.getElem?_eq_some_iff.mp h1
        exact hG.2.2.1 q.1 (by rw [← hEq]; exact List.getElem_mem h))
    exact hmain.trans (by
      rw [← List.prod_ofFn]
      congr 1; apply List.ext_getElem (by simp [m]) fun i hi _ => by simp)
  simp_rw [hEdgeProd]
  -- Split the product over Fin m into targetTag edges (indexed by repEdges) and non-target edges
  let T : Finset (Fin m) := Finset.univ.filter fun e => G.edgeLabels.getD e.val 0 = targetTag
  have hSplitProd : ∀ τ : Fin repEdges.length → Fin (2 * k) → Bool,
      (∏ e : Fin m,
        if G.edgeLabels.getD e.val 0 = targetTag then
          circChainProd a useU11 k G.graph.edges[e.val].1 G.graph.edges[e.val].2
            (base + 2 * k * e.val) (assignAt G'.graph (splitV (σ, τ)))
        else
          let f := binSigs (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
            (assignAt G.graph σ G.graph.edges[e.val].2)) =
      (∏ e ∈ Tᶜ,
        let f := binSigs (G.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2)) *
      (∏ r : Fin repEdges.length,
        circChainProd a useU11 k (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1
          (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2
          (base + 2 * k * repEdges[r.val]) (fun w =>
            if h : base + 2 * k * repEdges[r.val] ≤ w ∧
                w < base + 2 * k * repEdges[r.val] + 2 * k then
              τ r ⟨w - (base + 2 * k * repEdges[r.val]), by omega⟩
            else assignAt G.graph σ w)) := by
    intro τ
    rw [← Finset.prod_compl_mul_prod T]
    congr 1
    · refine Finset.prod_congr rfl fun e he => ?_
      have hne : G.edgeLabels.getD e.val 0 ≠ targetTag := by
        simpa [T] using he
      rw [ite_eq_right hne]
    · let emb : Fin repEdges.length ↪ Fin m :=
        ⟨fun r => ⟨repEdges[r.val], (hrep_lt r).1⟩, fun r₁ r₂ h => by
          have hnodR : repEdges.Nodup := List.nodup_range.filter _
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnodR).mp (congrArg Fin.val h))⟩
      have hTmap : T = Finset.univ.map emb := by
        ext e
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro ht
          have hmem : e.val ∈ repEdges := List.mem_filter.mpr
            ⟨List.mem_range.mpr e.isLt, decide_eq_true ht⟩
          obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp hmem
          exact ⟨⟨r, hr⟩, Fin.ext hre⟩
        · rintro ⟨r, rfl⟩; exact (hrep_lt r).2
      rw [hTmap, Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hrTag : G.edgeLabels.getD (emb r).val 0 = targetTag := (hrep_lt r).2
      rw [ite_eq_left hrTag]
      dsimp only [emb, Function.Embedding.coeFn_mk]
      rw [circChainProd_eq, circChainProd_eq]
      congr 1; apply List.map_congr_left; intro ed hed
      obtain ⟨he1, he2⟩ := circChainEdges_endpoints useU11 k _ _ _ hed
      obtain ⟨huM, hvM⟩ := hG.2.2.1 _ (List.getElem_mem (hrep_lt r).1)
      have hEqW : ∀ w,
          (w = (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1 ∨
           w = (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2 ∨
           (base + 2 * k * repEdges[r.val] ≤ w ∧ w < base + 2 * k * repEdges[r.val] + 2 * k)) →
          assignAt G'.graph (splitV (σ, τ)) w =
            if h : base + 2 * k * repEdges[r.val] ≤ w ∧
                w < base + 2 * k * repEdges[r.val] + 2 * k then
              τ r ⟨w - (base + 2 * k * repEdges[r.val]), by omega⟩
            else assignAt G.graph σ w := fun w hw => by
        rcases hw with rfl | rfl | ⟨hlo, hhi⟩
        · have hlt := hVlt _ huM
          split_ifs with h
          · omega
          · exact hAtG σ τ _ huM
        · have hlt := hVlt _ hvM
          split_ifs with h
          · omega
          · exact hAtG σ τ _ hvM
        · split_ifs with h
          · have hwEq :
                w = base + 2 * k * repEdges[r.val] + (w - (base + 2 * k * repEdges[r.val])) :=
              by omega
            conv_lhs => rw [hwEq]
            exact hAtNew σ τ r ⟨w - (base + 2 * k * repEdges[r.val]), by omega⟩
          · exact (h ⟨hlo, hhi⟩).elim
      rw [hEqW ed.1 he1, hEqW ed.2 he2]
  simp_rw [hSplitProd]
  have hswap := (Fintype.prod_sum (fun (r : Fin repEdges.length) (x : Fin (2 * k) → Bool) =>
      circChainProd a useU11 k (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1
        (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2
        (base + 2 * k * repEdges[r.val]) fun w =>
        if h : base + 2 * k * repEdges[r.val] ≤ w ∧
            w < base + 2 * k * repEdges[r.val] + 2 * k then
          x ⟨w - (base + 2 * k * repEdges[r.val]), by omega⟩
        else assignAt G.graph σ w)).symm
  rw [← Finset.mul_sum, hswap, substEdgeTagCirculant_rhs a useU11 targetTag binSigs G k σ]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  obtain ⟨huM, hvM⟩ := hG.2.2.1 _ (List.getElem_mem (hrep_lt r).1)
  have huLt : (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).1 < base + 2 * k * repEdges[r.val] :=
    by have := hVlt _ huM; omega
  have hvLt : (G.graph.edges[repEdges[r.val]]'(hrep_lt r).1).2 < base + 2 * k * repEdges[r.val] :=
    by have := hVlt _ hvM; omega
  exact circChainProd_sum a useU11 k _ _ (base + 2 * k * repEdges[r.val]) huLt hvLt
    (assignAt G.graph σ)

private theorem circChainEdges_eq_flatMap (useU11 : Bool) (k u v vb : ℕ) :
    circChainEdges useU11 k u v vb =
      if k = 0 then [(u, v)]
      else
        ((List.range k).flatMap fun j =>
          let prev := if j = 0 then u else if useU11 then vb + 2 * (j - 1) else vb + 2 * j - 1
          if useU11 then [(prev, vb + 2 * j), (vb + 2 * j, vb + 2 * j + 1),
            (vb + 2 * j + 1, vb + 2 * j + 1)]
          else [(prev, vb + 2 * j), (vb + 2 * j, vb + 2 * j + 1),
            (vb + 2 * j, vb + 2 * j + 1)]) ++
        [(if useU11 then vb + 2 * (k - 1) else vb + 2 * k - 1, v)] := by
  induction k generalizing u vb with
  | zero => rfl
  | succ k ih =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      cases useU11
      · rw [circChainEdges_succ_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        cases k with
        | zero => simp [List.range_one]
        | succ k =>
            have hrange : List.range (k + 2) = 0 :: (List.range (k + 1)).map (· + 1) :=
              List.range_succ_eq_map (n := k + 1)
            rw [hrange, List.flatMap_cons, List.flatMap_map]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, List.cons_append, List.nil_append]
            congr 1; congr 1; congr 1
            congr 1
            · apply List.flatMap_congr; intro j _
              cases j with
              | zero => simp
              | succ j =>
                  have h2 : vb + 2 + 2 * (j + 1) = vb + 2 * (j + 1 + 1) := by omega
                  simp [h2]
            · simp [show vb + 2 + 2 * (k + 1) - 1 = vb + 2 * (k + 2) - 1 by omega]
      · rw [circChainEdges_succ_true]
        simp only [↓reduceIte]
        rw [ih]
        cases k with
        | zero => simp [List.range_one]
        | succ k =>
            have hrange : List.range (k + 2) = 0 :: (List.range (k + 1)).map (· + 1) :=
              List.range_succ_eq_map (n := k + 1)
            rw [hrange, List.flatMap_cons, List.flatMap_map]
            simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, List.cons_append, List.nil_append]
            congr 1; congr 1; congr 1
            congr 1
            · apply List.flatMap_congr; intro j _
              cases j with
              | zero => simp
              | succ j =>
                  have h1 : vb + 2 + 2 * j = vb + 2 * (j + 1) := by omega
                  have h2 : vb + 2 + 2 * (j + 1) = vb + 2 * (j + 1 + 1) := by omega
                  simp [h1, h2]
            · simp [show vb + 2 + 2 * k = vb + 2 * (k + 1) by omega]

private theorem computableInPolyTime_circChainEdges (useU11 : Bool) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => circChainEdges useU11 p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encUnary)
      (encList (encPair encNat encNat)) := by
  let encIn := encPair (encPair (encPair encNat encNat) encNat) encUnary
  have hU : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encIn encNat := by fun_prop
  have hV : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) encIn encNat := by fun_prop
  have hVb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) encIn encNat := by fun_prop
  have hKu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encIn encUnary := by fun_prop
  have hKb := ComputableInPolyTime.unary_to_binary.comp hKu
  have hZero := ComputableInPolyTime.decide_eq' hKb (ComputableInPolyTime.const 0)
  have hBaseCase := ComputableInPolyTime.cons' (hU.prod hV) (ComputableInPolyTime.const [])
  have hBody : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.range p.2).flatMap fun j =>
          let prev := if j = 0 then p.1.1.1 else
            if useU11 then p.1.2 + 2 * (j - 1) else p.1.2 + 2 * j - 1
          if useU11 then [(prev, p.1.2 + 2 * j), (p.1.2 + 2 * j, p.1.2 + 2 * j + 1),
            (p.1.2 + 2 * j + 1, p.1.2 + 2 * j + 1)]
          else [(prev, p.1.2 + 2 * j), (p.1.2 + 2 * j, p.1.2 + 2 * j + 1),
            (p.1.2 + 2 * j, p.1.2 + 2 * j + 1)])
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hKu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1) encJ encIn :=
      ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2) encJ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h2J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hJ)
    have hW0 := ComputableInPolyTime.binary_add.comp ((hVb.comp hP).prod h2J)
    have hW1 := ComputableInPolyTime.binary_add.comp (hW0.prod (ComputableInPolyTime.const 1))
    have hJ0 := ComputableInPolyTime.decide_eq' hJ (ComputableInPolyTime.const 0)
    have hJm1 := ComputableInPolyTime.binary_sub.comp (hJ.prod (ComputableInPolyTime.const 1))
    have hPrevAlt : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          if useU11 then q.1.1.2 + 2 * (q.2 - 1) else q.1.1.2 + 2 * q.2 - 1) encJ encNat := by
      cases useU11
      · exact ComputableInPolyTime.binary_sub.comp (hW0.prod (ComputableInPolyTime.const 1))
      · exact ComputableInPolyTime.binary_add.comp
          ((hVb.comp hP).prod (ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.const 2).prod hJm1)))
    have hPrev := ComputableInPolyTime.ite' hJ0 (hU.comp hP) hPrevAlt
    cases useU11
    · convert ComputableInPolyTime.cons' (hPrev.prod hW0)
        (ComputableInPolyTime.cons' (hW0.prod hW1)
          (ComputableInPolyTime.cons' (hW0.prod hW1) (ComputableInPolyTime.const []))) using 1
      funext q; simp
    · convert ComputableInPolyTime.cons' (hPrev.prod hW0)
        (ComputableInPolyTime.cons' (hW0.prod hW1)
          (ComputableInPolyTime.cons' (hW1.prod hW1) (ComputableInPolyTime.const []))) using 1
      funext q; simp
  have hLast : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        [(if useU11 then p.1.2 + 2 * (p.2 - 1) else p.1.2 + 2 * p.2 - 1, p.1.1.2)])
      encIn (encList (encPair encNat encNat)) := by
    have hKm1 := ComputableInPolyTime.binary_sub.comp (hKb.prod (ComputableInPolyTime.const 1))
    have h2K := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hKb)
    have hEnd : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          if useU11 then p.1.2 + 2 * (p.2 - 1) else p.1.2 + 2 * p.2 - 1) encIn encNat := by
      cases useU11
      · exact ComputableInPolyTime.binary_sub.comp
          ((ComputableInPolyTime.binary_add.comp (hVb.prod h2K)).prod
            (ComputableInPolyTime.const 1))
      · exact ComputableInPolyTime.binary_add.comp
          (hVb.prod (ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.const 2).prod hKm1)))
    exact ComputableInPolyTime.cons' (hEnd.prod hV) (ComputableInPolyTime.const [])
  convert ComputableInPolyTime.ite' hZero hBaseCase
    (ComputableInPolyTime.listAppend' hBody hLast) using 1
  funext p; rw [circChainEdges_eq_flatMap]; simp

private theorem computableInPolyTime_substEdgeTagCirculant (useU11 : Bool) (targetTag : ℕ) :
    ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ =>
        substEdgeTagCirculant useU11 targetTag p.1 p.2)
      (encPair encLabeledReg3Grid encUnary) encLabeledReg3Grid := by
  let encIn := encPair encLabeledReg3Grid encUnary
  have hG : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.1)
      encIn encLabeledReg3Grid := ComputableInPolyTime.fst _ _
  have hKu : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hKb := ComputableInPolyTime.unary_to_binary.comp hKu
  have hGr : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.1.graph) encIn encGraph := by
    fun_prop
  have hVs := encGraph_vertices_polyTime hGr
  have hEs := encGraph_edges_polyTime hGr
  have hEls : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.1.edgeLabels)
      encIn (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.1.unaryPins)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hBase := ComputableInPolyTime.binary_add.comp
    ((computableInPolyTime_listMax.comp hVs).prod (ComputableInPolyTime.const 1))
  have h2Ku := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hKu)
  have h2Kb := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hKb)
  have h3Kp1u := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hKu)).prod
      (ComputableInPolyTime.const 1))
  have hM := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hRepEdges : ComputableInPolyTime
      (fun p : LabeledReg3Grid × ℕ =>
        (List.range p.1.graph.edges.length).filter fun e =>
          decide (p.1.edgeLabels.getD e 0 = targetTag))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hM) ?_
    have hGet := listGetD_binary_encList (0 : ℕ) (hEls.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.decide_eq' hGet (ComputableInPolyTime.const targetTag)
  have hNewVerts : ComputableInPolyTime
      (fun p : LabeledReg3Grid × ℕ =>
        ((List.range p.1.graph.edges.length).filter fun e =>
          decide (p.1.edgeLabels.getD e 0 = targetTag)).flatMap fun e =>
          (List.range (2 * p.2)).map (p.1.graph.vertices.foldl max 0 + 1 + 2 * p.2 * e + ·))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hRepEdges ?_
    let encE := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (LabeledReg3Grid × ℕ) × ℕ => q.1) encE encIn :=
      ComputableInPolyTime.fst _ _
    have hE : ComputableInPolyTime (fun q : (LabeledReg3Grid × ℕ) × ℕ => q.2) encE encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hVb := ComputableInPolyTime.binary_add.comp
      ((hBase.comp hP).prod (ComputableInPolyTime.binary_mul.comp ((h2Kb.comp hP).prod hE)))
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' (h2Ku.comp hP)) ?_
    exact ComputableInPolyTime.binary_add.comp
      ((hVb.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have hNewEdges : ComputableInPolyTime
      (fun p : LabeledReg3Grid × ℕ =>
        p.1.graph.edges.zipIdx.flatMap fun q =>
          if p.1.edgeLabels.getD q.2 0 = targetTag then
            circChainEdges useU11 p.2 q.1.1 q.1.2
              (p.1.graph.vertices.foldl max 0 + 1 + 2 * p.2 * q.2)
          else [q.1])
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hEs) ?_
    let encQ := encPair encIn (encPair (encPair encNat encNat) encUnary)
    have hP : ComputableInPolyTime (fun r : (LabeledReg3Grid × ℕ) × ((ℕ × ℕ) × ℕ) => r.1)
        encQ encIn := ComputableInPolyTime.fst _ _
    have hEd : ComputableInPolyTime (fun r : (LabeledReg3Grid × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1)
        encQ (encPair encNat encNat) := by fun_prop
    have hIdx : ComputableInPolyTime (fun r : (LabeledReg3Grid × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.2)
        encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hCond := ComputableInPolyTime.decide_eq'
      (listGetD_binary_encList (0 : ℕ) (hEls.comp hP) hIdx)
      (ComputableInPolyTime.const targetTag)
    have hVb := ComputableInPolyTime.binary_add.comp
      ((hBase.comp hP).prod (ComputableInPolyTime.binary_mul.comp ((h2Kb.comp hP).prod hIdx)))
    have hThen := (computableInPolyTime_circChainEdges useU11).comp
      ((hEd.prod hVb).prod (hKu.comp hP))
    have hElse := ComputableInPolyTime.cons' hEd (ComputableInPolyTime.const [])
    convert ComputableInPolyTime.ite' hCond hThen hElse using 1
    funext r; simp
  have hNewLabels : ComputableInPolyTime
      (fun p : LabeledReg3Grid × ℕ =>
        p.1.edgeLabels.flatMap fun t =>
          if t = targetTag then List.replicate (3 * p.2 + 1) 0 else [t])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hEls ?_
    let encT := encPair encIn encNat
    have hP : ComputableInPolyTime (fun q : (LabeledReg3Grid × ℕ) × ℕ => q.1) encT encIn :=
      ComputableInPolyTime.fst _ _
    have hT : ComputableInPolyTime (fun q : (LabeledReg3Grid × ℕ) × ℕ => q.2) encT encNat :=
      ComputableInPolyTime.snd _ _
    have hCond := ComputableInPolyTime.decide_eq' hT (ComputableInPolyTime.const targetTag)
    have hThen := ComputableInPolyTime.replicate (encA := encNat) (h3Kp1u.comp hP)
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hElse := ComputableInPolyTime.cons' hT (ComputableInPolyTime.const [])
    convert ComputableInPolyTime.ite' hCond hThen hElse using 1
    funext q; simp
  exact encLabeledReg3Grid_mk_polyTime
    (encGraph_mk_polyTime (ComputableInPolyTime.listAppend' hVs hNewVerts) hNewEdges)
    hNewLabels hPins

private theorem hol3LabeledRaw_poly_circulantEdgeTag (binSigs : ℕ → SymSig 2)
    {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G) (hNoPin : G.unaryPins = [])
    (targetTag : ℕ) :
    let n := G.edgeLabels.countP fun t => decide (t = targetTag)
    ∃ z : Fin (n + 1) → ℂ, ∀ x y : ℂ,
      hol3LabeledRaw (Function.update binSigs targetTag ![x, y, x]) (fun _ => ![0, 0]) G =
        ∑ j : Fin (n + 1), z j * x ^ j.val * y ^ (n - j.val) := by
  classical
  intro n
  let T : Finset (Fin G.graph.edges.length) :=
    Finset.univ.filter fun e => G.edgeLabels.getD e.val 0 = targetTag
  have hTcard : T.card = n := by
    have hlist : ∀ (l : List ℕ),
        (Finset.univ.filter fun i : Fin l.length => l[i.val] = targetTag).card =
        l.countP fun t => decide (t = targetTag) := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
          rw [List.countP_cons]
          let S := Finset.univ.filter fun i : Fin (a :: t).length => (a :: t)[i.val] = targetTag
          let S' := Finset.univ.filter fun i : Fin t.length => t[i.val] = targetTag
          have hcard : S.card = (if a = targetTag then 1 else 0) + S'.card := by
            let emb : Fin t.length ↪ Fin (a :: t).length := Fin.succEmb _
            have hS : S = (if a = targetTag then {0} else ∅) ∪ S'.map emb := by
              ext i; cases i using Fin.cases with
              | zero => by_cases h : a = targetTag <;> simp [S, emb, h]
              | succ j => by_cases h : a = targetTag <;> simp [S, S', emb, h]
            have hdisj : Disjoint (if a = targetTag then ({0} : Finset (Fin (a :: t).length))
                else ∅) (S'.map emb) := by
              split_ifs <;> simp [emb]
            rw [hS, Finset.card_union_of_disjoint hdisj, Finset.card_map]
            split_ifs <;> simp
          rw [hcard, ih]; by_cases h : a = targetTag <;> simp [h]; omega
    have hEeq : G.edgeLabels.length = G.graph.edges.length := hG.2.1
    dsimp only [n]
    rw [← hlist G.edgeLabels]
    refine Finset.card_bij (fun e _ => ⟨e.val, by rw [hEeq]; exact e.isLt⟩) ?_ ?_ ?_
    · intro e he
      have ht := (Finset.mem_filter.mp he).2
      have hlt : e.val < G.edgeLabels.length := by rw [hEeq]; exact e.isLt
      rw [List.getD_eq_getElem _ _ hlt] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    · intro e₁ _ e₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin G.edgeLabels.length → ℕ) h)
    · intro i hi
      have hlt : i.val < G.graph.edges.length := by rw [← hEeq]; exact i.isLt
      refine ⟨⟨i.val, hlt⟩, ?_, Fin.ext rfl⟩
      have ht := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [List.getD_eq_getElem _ _ i.isLt]; exact ht⟩
  let sameCnt (σ : Fin G.graph.vertices.length → Bool) : Fin (n + 1) :=
    ⟨(T.filter fun e =>
        assignAt G.graph σ G.graph.edges[e.val].1 = assignAt G.graph σ G.graph.edges[e.val].2).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hTcard.le)⟩
  let z : Fin (n + 1) → ℂ := fun j =>
    ∑ σ ∈ Finset.univ.filter (fun σ => sameCnt σ = j),
      ∏ e ∈ Tᶜ,
        let f := binSigs (G.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2)
  refine ⟨z, fun x y => ?_⟩
  rw [hol3LabeledRaw_eq_sum]
  have hdrop : (∑ σ : Fin G.graph.vertices.length → Bool,
      (∏ e : Fin G.graph.edges.length,
        let f := Function.update binSigs targetTag ![x, y, x] (G.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2)) *
      (∏ k : Fin G.unaryPins.length,
        let u := (fun _ : ℕ => (![0, 0] : SymSig 1)) G.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1))) =
      ∑ σ : Fin G.graph.vertices.length → Bool,
        (∏ e ∈ Tᶜ,
          let f := binSigs (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
            (assignAt G.graph σ G.graph.edges[e.val].2)) *
          x ^ (sameCnt σ).val * y ^ (n - (sameCnt σ).val) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp : (∏ k : Fin G.unaryPins.length,
        let u := (fun _ : ℕ => (![0, 0] : SymSig 1)) G.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1)) = 1 :=
      Finset.prod_eq_one fun j _ => by
        have hlt : j.val < 0 := by rw [← List.length_nil, ← hNoPin]; exact j.isLt
        exact (Nat.not_lt_zero _ hlt).elim
    rw [hp, mul_one, ← Finset.prod_compl_mul_prod T, mul_assoc]
    congr 1
    · refine Finset.prod_congr rfl fun e he => ?_
      have hne : G.edgeLabels.getD e.val 0 ≠ targetTag := by simpa [T] using he
      rw [Function.update_of_ne hne]
    · have hprodT : (∏ e ∈ T,
          let f := Function.update binSigs targetTag ![x, y, x] (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
            (assignAt G.graph σ G.graph.edges[e.val].2)) =
          ∏ e ∈ T, if assignAt G.graph σ G.graph.edges[e.val].1 =
              assignAt G.graph σ G.graph.edges[e.val].2 then x else y := by
        refine Finset.prod_congr rfl fun e he => ?_
        have ht : G.edgeLabels.getD e.val 0 = targetTag := (Finset.mem_filter.mp he).2
        rw [ht, Function.update_self]
        cases assignAt G.graph σ G.graph.edges[e.val].1 <;>
          cases assignAt G.graph σ G.graph.edges[e.val].2 <;> simp
      rw [hprodT, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcomp : (T.filter fun e => ¬ assignAt G.graph σ G.graph.edges[e.val].1 =
          assignAt G.graph σ G.graph.edges[e.val].2).card = n - (sameCnt σ).val := by
        have hsum := Finset.card_filter_add_card_filter_not (s := T)
          (p := fun e => assignAt G.graph σ G.graph.edges[e.val].1 =
            assignAt G.graph σ G.graph.edges[e.val].2)
        rw [hTcard] at hsum; dsimp [sameCnt]; omega
      rw [hcomp]
  rw [hdrop]
  calc ∑ σ : Fin G.graph.vertices.length → Bool,
        (∏ e ∈ Tᶜ, let f := binSigs (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
            (assignAt G.graph σ G.graph.edges[e.val].2)) *
          x ^ (sameCnt σ).val * y ^ (n - (sameCnt σ).val)
      = ∑ j : Fin (n + 1), ∑ σ ∈ Finset.univ.filter (fun σ => sameCnt σ = j),
          (∏ e ∈ Tᶜ, let f := binSigs (G.edgeLabels.getD e.val 0)
            edgeWeight (f 0) (f 1) (f 2) (assignAt G.graph σ G.graph.edges[e.val].1)
              (assignAt G.graph σ G.graph.edges[e.val].2)) *
            x ^ j.val * y ^ (n - j.val) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := sameCnt) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ hσ => ?_
          rw [(Finset.mem_filter.mp hσ).2]
    _ = ∑ j : Fin (n + 1), z j * x ^ j.val * y ^ (n - j.val) := by
          refine Finset.sum_congr rfl fun j _ => by simp only [z, Finset.sum_mul]

private theorem peelCirculantEdgeTag (a : ℂ) (useU11 : Bool)
    (hE : HasDistinctNormNonzeroEigs (if useU11 then M11 a a else M10 a a))
    (hNonEig : ∀ c : ℂ, (if useU11 then M11 a a else M10 a a) *ᵥ ![a, 1] ≠ c • ![a, 1])
    (binSigs : ℕ → SymSig 2) (targetTag : ℕ) (rest : List ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a a) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3EdgeTags (targetTag :: rest) (Function.update binSigs targetTag ![x, y, x]))
      (hol3EdgeTags rest binSigs) := by
  let M := if useU11 then M11 a a else M10 a a
  let n : LabeledReg3Grid → ℕ := fun G => G.edgeLabels.countP fun t => decide (t = targetTag)
  let ok : LabeledReg3Grid → Bool := fun G =>
    isValidLabeledReg3GridBool G && guardEdgeTags (targetTag :: rest) G
  let query : LabeledReg3Grid × ℕ → LabeledReg3Grid := fun p =>
    if ok p.1 then substEdgeTagCirculant useU11 targetTag p.1 (min p.2 (n p.1))
    else invalidLabeledReg3Grid
  have hn : ComputableInPolyTime n encLabeledReg3Grid encUnary := by
    have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
        encLabeledReg3Grid (encList encNat) := by fun_prop
    exact ComputableInPolyTime.countPWithInput hEls
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const targetTag))
  have hok : ComputableInPolyTime ok encLabeledReg3Grid encBool :=
    ComputableInPolyTime.bool_and.comp
      (computableInPolyTime_isValidLabeledReg3GridBool.prod
        (computableInPolyTime_guardEdgeTags (targetTag :: rest)))
  have hquery : ComputableInPolyTime query (encPair encLabeledReg3Grid encNat)
      encLabeledReg3Grid := by
    have hmin := computableInPolyTime_min_unary
      (hn.comp (ComputableInPolyTime.fst encLabeledReg3Grid encNat))
      (ComputableInPolyTime.snd encLabeledReg3Grid encNat)
    have hsub := (computableInPolyTime_substEdgeTagCirculant useU11 targetTag).comp
      ((ComputableInPolyTime.fst encLabeledReg3Grid encNat).prod hmin)
    exact ComputableInPolyTime.ite' (hok.comp (ComputableInPolyTime.fst _ _)) hsub
      (ComputableInPolyTime.const invalidLabeledReg3Grid)
  have hs0 : (![a, (1 : ℂ)] : Fin 2 → ℂ) ≠ 0 := fun h => by
    have := congrFun h 1; simp at this
  obtain ⟨hdet, α, β, hα, hβ, hnorm⟩ := hE
  have hα0 : α ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hα; exact hdet (by simpa using hα)
  have hβ0 : β ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hβ; exact hdet (by simpa using hβ)
  have hrat := ratio_not_root_of_unity_of_norm_ne hα0 hβ0 hnorm
  have hli : ∀ G (k l : Fin (n G + 1)), k ≠ l →
      (M ^ k.val *ᵥ ![a, 1]) 0 * (M ^ l.val *ᵥ ![a, 1]) 1 -
        (M ^ k.val *ᵥ ![a, 1]) 1 * (M ^ l.val *ᵥ ![a, 1]) 0 ≠ 0 := fun _ k l hkl =>
    pairwiseLinIndep_pow_fin2 hdet hα hβ hrat hs0 hNonEig k.val l.val (Fin.val_ne_of_ne hkl)
  refine BSSOracleReducible.of_homLagrange_2x2 M ![a, 1] x y n query hn hquery hli fun G => ?_
  by_cases hOk : ok G = true
  · have hG : IsValidLabeledReg3Grid G :=
      (isValidLabeledReg3GridBool_eq_true_iff G).mp ((Bool.and_eq_true ..).mp hOk).1
    have hTg : guardEdgeTags (targetTag :: rest) G = true := ((Bool.and_eq_true ..).mp hOk).2
    obtain ⟨hNoPin, hmemG⟩ := (guardEdgeTags_eq_true_iff (targetTag :: rest) G).mp hTg
    obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_circulantEdgeTag binSigs hG hNoPin targetTag
    refine ⟨z, ?_, fun k => ?_⟩
    · rw [hol3EdgeTags_of_true hTg, hol3Labeled_of_valid hG]; exact hz x y
    · have hkLe : k.val ≤ n G := Nat.le_of_lt_succ k.isLt
      have hG' := isValidLabeledReg3Grid_substEdgeTagCirculant useU11 targetTag hG k.val
      have hTg' : guardEdgeTags rest (substEdgeTagCirculant useU11 targetTag G k.val) = true := by
        rw [guardEdgeTags_eq_true_iff]
        refine ⟨hNoPin, fun l hl => ?_⟩
        obtain ⟨t, ht, hl'⟩ := List.mem_flatMap.mp hl
        by_cases hEq : t = targetTag
        · simp only [hEq, ↓reduceIte] at hl'
          exact Or.inl (List.eq_of_mem_replicate hl')
        · simp only [hEq, ↓reduceIte, List.mem_singleton] at hl'; subst hl'
          rcases hmemG l ht with rfl | hmem'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hmem' with hEq' | hR
            · exact absurd hEq' hEq
            · exact Or.inr hR
      simp only [query, hOk, ↓reduceIte, Nat.min_eq_left hkLe]
      rw [hol3EdgeTags_of_true hTg', hol3Labeled_of_valid hG',
        hol3LabeledRaw_substEdgeTagCirculant a useU11 targetTag binSigs h0 hG hNoPin k.val]
      have hSymEq : symSigOfMat (M ^ k.val * edgeMat a a) =
          ![(M ^ k.val *ᵥ ![a, 1]) 0, (M ^ k.val *ᵥ ![a, 1]) 1, (M ^ k.val *ᵥ ![a, 1]) 0] := by
        cases useU11
        · have hM10 : M10 a a = !![a ^ 3 + 1, a ^ 2 + a; a ^ 2 + a, a ^ 3 + 1] := by
            ext i j
            rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
            · rw [M10_row_zero]
              rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp [add_comm]
            · rw [M10_row_one]
              rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp [add_comm]
          have hcirc := circulant_pow_mul_edgeMat (p := a ^ 3 + 1) (q := a ^ 2 + a) (a := a) k.val
          simp only [M, Bool.false_eq_true, ↓reduceIte, hM10, hcirc]
          ext i; fin_cases i <;> rfl
        · have hM11 : M11 a a = !![a ^ 3 + a ^ 2, a ^ 2 + a; a ^ 2 + a, a ^ 3 + a ^ 2] := by
            ext i j
            rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
            · rw [M11_row_zero]
              rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> ring
            · rw [M11_row_one]
              rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp
              ring
          have hcirc := circulant_pow_mul_edgeMat (p := a ^ 3 + a ^ 2) (q := a ^ 2 + a) (a := a)
            k.val
          simp only [M, ↓reduceIte, hM11, hcirc]
          ext i; fin_cases i <;> rfl
      rw [hSymEq]; exact hz _ _
  · have hOkF : ok G = false := Bool.eq_false_iff.mpr hOk
    refine ⟨fun _ => 0, ?_, fun k => ?_⟩
    · simp only [zero_mul, Finset.sum_const_zero]
      by_cases hTg : guardEdgeTags (targetTag :: rest) G = true
      · have hInv : ¬ IsValidLabeledReg3Grid G := fun hG =>
          hOk (by simp [ok, (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG, hTg])
        rw [hol3EdgeTags_of_true hTg, hol3Labeled_of_not_valid hInv]
      · rw [hol3EdgeTags_of_false (Bool.eq_false_iff.mpr hTg)]
    · simp only [query, hOkF, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [hol3EdgeTags_invalid]

/-! ### `Lemma abEqual` (`Kowalczyk.tex:1397-1399`) -/

/-- **Lemma `abEqual`** (`Kowalczyk.tex:1397-1399`, repaired for all `a ∈ ℂ \ {0, ±1, ±i}`):
For every complex `a ∉ {0, 1, -1, i, -i}`, `hol3 a a` is `#P`-hard on general 3-regular
multigraphs. -/
theorem lemma_abEqual {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1)
    (haI : a ≠ Complex.I) (hamI : a ≠ -Complex.I) :
    BSSSharpPHard encGraph (hol3 a a) := by
  have hab0 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  have hab1 : a * a ≠ 1 := fun h => by
    have hfac : (a - 1) * (a + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact ha1 (sub_eq_zero.mp h1)
    · exact ham1 (eq_neg_of_add_eq_zero_left h1)
  have habm1 : a * a ≠ -1 := fun h => by
    have hfac : (a - Complex.I) * (a + Complex.I) = 0 := by linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact haI (sub_eq_zero.mp h1)
    · exact hamI (eq_neg_of_add_eq_zero_left h1)
  let x1 := (a * a + 1) / (1 - a * a); let y1 := -a ^ 2 * (a * a + 1) / (1 - a * a)
  let x2 := -(a ^ 2)⁻¹; let y2 := a⁻¹ * (1 + a * a)⁻¹
  let x3 := -a / (a * a - 1); let y3 := a / (a * a - 1)
  let u0 : ℕ → SymSig 1 := fun _ => ![0, 0]
  let u1 := Function.update u0 1 ![x1, y1]
  let u2 := Function.update u1 2 ![x2, y2]
  let u3 := Function.update u2 3 ![x3, y3]
  let b0 : ℕ → SymSig 2 := fun _ => edgeSig a a
  let b1 := Function.update b0 1 ![x1, y1, x1]
  let b2 := Function.update b1 2 ![x2, y2, x2]
  let b3 := Function.update b2 3 ![x3, y3, x3]
  let b4 := Function.update b3 4 ![1, 0, 1]
  have hStep1 : BSSOracleReducible ℂ encGraph encLabeledReg3Grid (hol3 0 1)
      (hol3LabeledTags [3, 2, 1] b0 u3) := by
    let g3 : Graph → LabeledReg3Grid := fun G =>
      if isReg3GraphBool G then
        applyGadget3
          ({ graph := G, edgeLabels := List.replicate G.edges.length 1, unaryPins := [] } :
            LabeledReg3Grid)
          1 2 3 4 1 2 3
      else invalidLabeledReg3Grid
    have hg3 : ComputableInPolyTime g3 encGraph encLabeledReg3Grid :=
      ComputableInPolyTime.ite' computableInPolyTime_isReg3GraphBool
        ((computableInPolyTime_applyGadget3 1 2 3 4 1 2 3).comp
          (by
            have hEs := encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
            have hLen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
            exact encLabeledReg3Grid_mk_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
              (ComputableInPolyTime.replicate hLen (ComputableInPolyTime.const (1 : ℕ)))
              (ComputableInPolyTime.const [])))
        (ComputableInPolyTime.const invalidLabeledReg3Grid)
    refine (BSSOracleReducible.refl encLabeledReg3Grid _).preprocess hg3 |>.congr_left fun G => ?_
    by_cases hG : IsReg3Graph G
    · have hb : isReg3GraphBool G = true := (isReg3GraphBool_eq_true_iff G).mpr hG
      let G0 : LabeledReg3Grid :=
        { graph := G, edgeLabels := List.replicate G.edges.length 1, unaryPins := [] }
      have hV0 : IsValidLabeledReg3Grid G0 :=
        ⟨hG.1, by simp [G0], hG.2.1, by simp [G0],
          fun v hv => by simpa [G0] using hG.2.2 v hv⟩
      have h1 : ∀ l ∈ G0.edgeLabels, l = 1 := fun _ hl => List.eq_of_mem_replicate hl
      have hV3 : IsValidLabeledReg3Grid (applyGadget3 G0 1 2 3 4 1 2 3) :=
        isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
          (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
            (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
              (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _ hV0)))
      have hTg : guardTags [3, 2, 1] (applyGadget3 G0 1 2 3 4 1 2 3) = true := by
        rw [guardTags_eq_true_iff]
        constructor
        · intro l hl
          have hsub : ∀ {H : LabeledReg3Grid} {tgt o1 o2 pt x : ℕ},
              x ∈ (subdivideEdgeTag H tgt o1 o2 pt).edgeLabels →
              x = o1 ∨ x = o2 ∨ (x ∈ H.edgeLabels ∧ x ≠ tgt) := fun {H tgt o1 o2 pt x} hx => by
            simp only [subdivideEdgeTag_edgeLabels, List.mem_append, List.mem_map] at hx
            rcases hx with ⟨t, ht, rfl⟩ | hrep
            · by_cases h : t = tgt
              · exact Or.inl (by simp [h])
              · exact Or.inr (Or.inr ⟨by simpa [h] using ht, by simp [h]⟩)
            · exact Or.inr (Or.inl (List.eq_of_mem_replicate hrep))
          rcases hsub hl with rfl | rfl | ⟨hl3, hne4⟩
          · rfl
          · rfl
          · rcases hsub hl3 with rfl | rfl | ⟨hl2, hne3⟩
            · rfl
            · exact absurd rfl hne4
            · rcases hsub hl2 with rfl | rfl | ⟨hl1, hne2⟩
              · exact absurd rfl hne4
              · rfl
              · rcases hsub hl1 with rfl | rfl | ⟨hl0, hne1⟩
                · exact absurd rfl hne2
                · exact absurd rfl hne3
                · exact absurd (h1 l hl0) hne1
        · intro p hp
          have hsubP : ∀ {H : LabeledReg3Grid} {tgt o1 o2 pt : ℕ} {q : ℕ × ℕ},
              q ∈ (subdivideEdgeTag H tgt o1 o2 pt).unaryPins →
              q ∈ H.unaryPins ∨ q.2 = pt := fun {H tgt o1 o2 pt q} hq => by
            simp only [subdivideEdgeTag_unaryPins, List.mem_append, List.mem_map] at hq
            rcases hq with h | ⟨_, _, rfl⟩
            · exact Or.inl h
            · exact Or.inr rfl
          rcases hsubP hp with hp3 | h
          · rcases hsubP hp3 with hp2 | h
            · rcases hsubP hp2 with hp1 | h
              · rcases hsubP hp1 with hp0 | h
                · exact nomatch hp0
                · simp [h]
              · simp [h]
            · simp [h]
          · simp [h]
      dsimp only [Function.comp_apply, g3]
      rw [ite_eq_left hb, hol3_of_isReg3Graph hG]
      change hol3LabeledTags [3, 2, 1] b0 u3 (applyGadget3 G0 1 2 3 4 1 2 3) = hol3Raw 0 1 1 G
      rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_valid hV3]
      symm
      rw [hol3LabeledRaw_applyGadget3 a a x3 y3 x2 y2 x1 y1 b0 u3 1 2 3 rfl
          (by simp [u3, u2, u1]) (by simp [u3, u2]) (by simp [u3]) 1 2 3 4 hV0
          (by decide) (by decide) (by decide) (by decide)
          (fun l hl => by rw [h1 l hl]; decide) (fun l hl => by rw [h1 l hl]; decide)
          (fun l hl => by rw [h1 l hl]; decide),
        gadget3_case1 hab0 hab1 habm1, hol3LabeledRaw_eq_sum, hol3Raw_eq_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hp0 : (∏ k : Fin G0.unaryPins.length,
          let f := u3 G0.unaryPins[k.val].2
          unaryWeight (f 0) (f 1) (assignAt G σ G0.unaryPins[k.val].1)) = 1 :=
        Finset.prod_eq_one fun k _ => (Nat.not_lt_zero k.val k.isLt).elim
      rw [hp0, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hlab : G0.edgeLabels.getD e.val 0 = 1 := by
        rw [List.getD_eq_getElem G0.edgeLabels 0 (by simp [G0])]; simp [G0]
      rw [hlab, Function.update_self]; rfl
    · have hb : isReg3GraphBool G = false :=
        Bool.eq_false_iff.mpr fun h => hG ((isReg3GraphBool_eq_true_iff G).mp h)
      simp only [Function.comp_apply, g3, hb, Bool.false_eq_true, ↓reduceIte]
      rw [hol3_of_not_isReg3Graph hG, hol3LabeledTags_invalid]
  have hStep2 : BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3LabeledTags [3, 2, 1] b0 u3) (hol3EdgeTags [4, 3, 2, 1] b4) := by
    let cond : LabeledReg3Grid → Bool := fun G =>
      isValidLabeledReg3GridBool G && guardTags [3, 2, 1] G
    let idxList : LabeledReg3Grid → List ℕ := fun G => if G.unaryPins.isEmpty then [] else [0]
    have hcond : ComputableInPolyTime cond encLabeledReg3Grid encBool :=
      ComputableInPolyTime.bool_and.comp
        (computableInPolyTime_isValidLabeledReg3GridBool.prod
          (computableInPolyTime_guardTags [3, 2, 1]))
    have hidx : ComputableInPolyTime idxList encLabeledReg3Grid (encList encNat) := by
      have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
          encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
      have hLen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
      have hEmp : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins.isEmpty)
          encLabeledReg3Grid encBool := by
        convert ComputableInPolyTime.decide_eq' hLen (ComputableInPolyTime.const 0) using 1
        funext G; cases h : G.unaryPins <;> simp [h]
      exact ComputableInPolyTime.ite' hEmp (ComputableInPolyTime.const [])
        (ComputableInPolyTime.const [0])
    refine BSSOracleReducible.of_scaled_const_prod_query [(2 : ℂ)⁻¹] cond idxList attachRefRing
      hcond hidx computableInPolyTime_attachRefRing
      (fun G _ idx hidx' => by
        dsimp only [idxList] at hidx'; split_ifs at hidx'
        · exact nomatch hidx'
        · simp only [List.mem_singleton] at hidx'; subst hidx'; decide)
      fun G => ?_
    by_cases hOk : cond G = true
    · have hG : IsValidLabeledReg3Grid G :=
        (isValidLabeledReg3GridBool_eq_true_iff G).mp ((Bool.and_eq_true ..).mp hOk).1
      have hTg : guardTags [3, 2, 1] G = true := ((Bool.and_eq_true ..).mp hOk).2
      have hG' := isValidLabeledReg3Grid_attachRefRing hG
      obtain ⟨hAll0, hPins⟩ := (guardTags_eq_true_iff [3, 2, 1] G).mp hTg
      have hTg' : guardEdgeTags [4, 3, 2, 1] (attachRefRing G) = true := by
        rw [guardEdgeTags_eq_true_iff]
        refine ⟨attachRefRing_unaryPins G, fun l hl => ?_⟩
        rcases attachRefRing_edgeLabels_mem hl with hl | rfl | ⟨p, hp, rfl⟩
        · exact Or.inl (hAll0 l hl)
        · exact Or.inr (by simp)
        · exact Or.inr (List.mem_cons_of_mem 4 (hPins p hp))
      rw [ite_eq_left hOk, hol3LabeledTags_of_true hTg, hol3Labeled_of_valid hG,
        hol3EdgeTags_of_true hTg', hol3Labeled_of_valid hG']
      rw [hol3LabeledRaw_attachRefRing a u3 b4 (by simp [b4, b3, b2, b1, b0]) (by simp [b4])
        (fun t ht => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> simp [b4, b3, b2, b1, u3, u2, u1]) hG hTg]
      dsimp only [idxList]
      cases hEmp : G.unaryPins.isEmpty <;> simp <;> ring
    · have hOkF : cond G = false := Bool.eq_false_iff.mpr hOk
      rw [ite_eq_right (by simp [hOkF])]
      by_cases hTg : guardTags [3, 2, 1] G = true
      · have hInv : ¬ IsValidLabeledReg3Grid G := fun hG =>
          hOk (by simp [cond, (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG, hTg])
        rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_not_valid hInv]
      · rw [hol3LabeledTags_of_false (Bool.eq_false_iff.mpr hTg)]
  have hStep3 : BSSOracleReducible ℂ encLabeledReg3Grid encGraph
      (hol3EdgeTags [4, 3, 2, 1] b4) (hol3 a a) := by
    have hPeel := fun (useU11 : Bool)
        (hE : HasDistinctNormNonzeroEigs (if useU11 then M11 a a else M10 a a))
        (hNE : ∀ c : ℂ, (if useU11 then M11 a a else M10 a a) *ᵥ ![a, 1] ≠ c • ![a, 1]) =>
      let p4 := peelCirculantEdgeTag a useU11 hE hNE b3 4 [3, 2, 1] 1 0
        (by simp [b3, b2, b1, b0])
      let p3 := peelCirculantEdgeTag a useU11 hE hNE b2 3 [2, 1] x3 y3
        (by simp [b2, b1, b0])
      let p2 := peelCirculantEdgeTag a useU11 hE hNE b1 2 [1] x2 y2 (by simp [b1, b0])
      let p1 := peelCirculantEdgeTag a useU11 hE hNE b0 1 [] x1 y1 rfl
      let p0 := hol3EdgeTags_nil_to_hol3 a b0 rfl
      p4.trans (p3.trans (p2.trans (p1.trans p0)))
    rcases abEqual_repaired_circulant_gadget ha0 ha1 ham1 haI hamI with ⟨hE, hNE⟩ | ⟨hE, hNE⟩
    · exact hPeel true hE hNE
    · exact hPeel false hE hNE
  exact hol3_zero_one_sharpPHard.trans (hStep1.trans (hStep2.trans hStep3))

end Papers.arxiv_1001_0464
