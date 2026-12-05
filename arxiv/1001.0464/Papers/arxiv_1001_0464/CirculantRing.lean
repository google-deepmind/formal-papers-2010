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

public import Papers.arxiv_1001_0464.Interpolation
public import Papers.arxiv_1001_0464.RealCaseAlgebra

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reference Ring and Circulant Binary Chains (`attachRefRing`, `circChainEdges`)

Provides the general-graph reference ring (`attachRefRing`), edge-tag guarded Holant
(`hol3EdgeTags`), and `k`-step circulant binary chains (`circChainEdges`, `circChainProd_sum`)
realizing `(M10 a a) ^ k * edgeMat a a` and `(M11 a a) ^ k * edgeMat a a` for the repaired
`Lemma abEqual` reduction (`CirculantInterp.lean`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Edge-Tag Guarded Pin-Free Holant (`hol3EdgeTags`) -/

/-- Boolean guard: no unary pins and every edge label is `0` or in `tags`. -/
@[expose] def guardEdgeTags (tags : List ℕ) (G : LabeledReg3Grid) : Bool :=
  G.unaryPins.isEmpty &&
    (G.edgeLabels.all fun l => decide (l = 0) || tags.any fun t => decide (l = t))

theorem guardEdgeTags_eq_true_iff (tags : List ℕ) (G : LabeledReg3Grid) :
    guardEdgeTags tags G = true ↔
      G.unaryPins = [] ∧ ∀ l ∈ G.edgeLabels, l = 0 ∨ l ∈ tags := by
  simp [guardEdgeTags, List.isEmpty_iff]

/-- Edge-tag guarded pin-free Holant on `LabeledReg3Grid`. -/
@[expose] noncomputable def hol3EdgeTags (tags : List ℕ) (binSigs : ℕ → SymSig 2)
    (G : LabeledReg3Grid) : ℂ :=
  if guardEdgeTags tags G then hol3Labeled binSigs (fun _ => ![0, 0]) G else 0

theorem hol3EdgeTags_of_true {tags : List ℕ} {binSigs : ℕ → SymSig 2} {G : LabeledReg3Grid}
    (h : guardEdgeTags tags G = true) :
    hol3EdgeTags tags binSigs G = hol3Labeled binSigs (fun _ => ![0, 0]) G := by
  simp [hol3EdgeTags, h]

theorem hol3EdgeTags_of_false {tags : List ℕ} {binSigs : ℕ → SymSig 2} {G : LabeledReg3Grid}
    (h : guardEdgeTags tags G = false) :
    hol3EdgeTags tags binSigs G = 0 := by
  simp [hol3EdgeTags, h]

theorem hol3EdgeTags_invalid (tags : List ℕ) (binSigs : ℕ → SymSig 2) :
    hol3EdgeTags tags binSigs invalidLabeledReg3Grid = 0 := by
  simp [hol3EdgeTags, hol3Labeled_of_not_valid not_isValidLabeledReg3Grid_invalid]

theorem computableInPolyTime_guardEdgeTags (tags : List ℕ) :
    ComputableInPolyTime (guardEdgeTags tags) encLabeledReg3Grid encBool := by
  unfold guardEdgeTags
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hemp : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins.isEmpty)
      encLabeledReg3Grid encBool := by
    have hlen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
    convert ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0) using 1
    funext G; cases h : G.unaryPins <;> simp [h]
  have hall : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        G.edgeLabels.all fun l => decide (l = 0) || tags.any fun t => decide (l = t))
      encLabeledReg3Grid encBool := by
    refine ComputableInPolyTime.allWithInput hEls ?_
    have h0 := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd encLabeledReg3Grid encNat) (ComputableInPolyTime.const 0)
    have hany : ComputableInPolyTime
        (fun p : LabeledReg3Grid × ℕ => tags.any fun t => decide (p.2 = t))
        (encPair encLabeledReg3Grid encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encNat)
        (ComputableInPolyTime.const (encOut := encList encNat) tags) ?_
      exact ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encLabeledReg3Grid encNat).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ encNat)
    exact ComputableInPolyTime.bool_or.comp (h0.prod hany)
  exact ComputableInPolyTime.bool_and.comp (hemp.prod hall)

theorem hol3EdgeTags_nil_to_hol3 (a : ℂ) (binSigs : ℕ → SymSig 2)
    (h0 : binSigs 0 = edgeSig a a) :
    BSSOracleReducible ℂ encLabeledReg3Grid encGraph
      (hol3EdgeTags [] binSigs) (hol3 a a) := by
  convert hol3Labeled_to_hol3_of_noPins a a binSigs (fun _ => ![0, 0]) h0 using 1
  funext G
  have hg : guardEdgeTags [] G =
      ((G.edgeLabels.all fun l => decide (l = 0)) && G.unaryPins.isEmpty) := by
    simp [guardEdgeTags, Bool.and_comm]
  simp [hol3EdgeTags, hg]

/-! ### Reference Ring Construction (`attachRefRing`) -/

/-- Replace all `N = G.unaryPins.length` unary pins of `G` by a degree-3 reference cycle of `N`
fresh vertices with tag-`4` equality edges and tag-`t_i` spoke edges (unchanged if `N = 0`). -/
@[expose] def attachRefRing (G : LabeledReg3Grid) : LabeledReg3Grid :=
  let N := G.unaryPins.length
  if N = 0 then G
  else
    let base := G.graph.vertices.foldl max 0 + 1
    let ringVerts := (List.range N).map (base + ·)
    let ringEdges := (List.range N).map fun i =>
      (base + i, base + if i + 1 = N then 0 else i + 1)
    let spokeEdges := G.unaryPins.zipIdx.map fun q => (q.1.1, base + q.2)
    { graph := ⟨G.graph.vertices ++ ringVerts, G.graph.edges ++ ringEdges ++ spokeEdges⟩
      edgeLabels := G.edgeLabels ++ List.replicate N 4 ++ G.unaryPins.map Prod.snd
      unaryPins := [] }

theorem attachRefRing_unaryPins (G : LabeledReg3Grid) :
    (attachRefRing G).unaryPins = [] := by
  unfold attachRefRing; dsimp only
  split_ifs with h
  · exact List.eq_nil_of_length_eq_zero h
  · rfl

theorem attachRefRing_edgeLabels_mem {G : LabeledReg3Grid} {l : ℕ}
    (hl : l ∈ (attachRefRing G).edgeLabels) :
    l ∈ G.edgeLabels ∨ l = 4 ∨ ∃ p ∈ G.unaryPins, p.2 = l := by
  unfold attachRefRing at hl; dsimp only at hl
  split_ifs at hl
  · exact Or.inl hl
  · simp only [List.mem_append, List.mem_map] at hl
    rcases hl with (hl | hl) | ⟨p, hp, rfl⟩
    · exact Or.inl hl
    · exact Or.inr (Or.inl (List.eq_of_mem_replicate hl))
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)

theorem foldl_max_ge_mem {l : List ℕ} {v : ℕ} (hv : v ∈ l) (init : ℕ) :
    v ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact nomatch hv
  | cons a t ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hv with rfl | ht
      · have hge : ∀ (m : List ℕ) (x : ℕ), x ≤ m.foldl max x := fun m => by
          induction m with
          | nil => intro x; exact le_rfl
          | cons b s ihs => intro x; exact (le_max_left x b).trans (ihs (max x b))
        exact (le_max_right init v).trans (hge t (max init v))
      · exact ih ht (max init a)

theorem vertDeg_eq_zero_of_ne (es : List (ℕ × ℕ)) (vs : List ℕ) (v : ℕ)
    (h : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) :
    vertDeg ⟨vs, es⟩ v = 0 :=
  vertDeg_eq_zero_of_forall h

private theorem list_sum_indicator_range (N : ℕ) (f : ℕ → ℕ) (w : ℕ)
    (huniq : ∃ j < N, f j = w ∧ ∀ i < N, f i = w → i = j) :
    ((List.range N).map fun i => if f i = w then 1 else 0).sum = 1 := by
  obtain ⟨j, hj, hfj, honly⟩ := huniq
  have hgen : ∀ m ≤ N, ((List.range m).map fun i => if f i = w then 1 else 0).sum =
      if j < m then 1 else 0 := fun m hm => by
    induction m with
    | zero => simp
    | succ m ih =>
        have hmLt : m < N := Nat.lt_of_succ_le hm
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih hmLt.le]
        by_cases hjm : j = m
        · subst hjm; simp [hfj]
        · have hne : f m ≠ w := fun h => hjm (honly m hmLt h).symm
          have hiff : j < m + 1 ↔ j < m := by omega
          simp [hne, hiff]
  simpa [hj] using hgen N le_rfl

theorem isValidLabeledReg3Grid_attachRefRing {G : LabeledReg3Grid}
    (hG : IsValidLabeledReg3Grid G) :
    IsValidLabeledReg3Grid (attachRefRing G) := by
  unfold attachRefRing
  by_cases hN : G.unaryPins.length = 0
  · simp [hN, hG]
  · simp only [hN, ↓reduceIte]
    set N := G.unaryPins.length
    set base := G.graph.vertices.foldl max 0 + 1
    set ringVerts := (List.range N).map (base + ·)
    set ringEdges := (List.range N).map fun i => (base + i, base + if i + 1 = N then 0 else i + 1)
    set spokeEdges := G.unaryPins.zipIdx.map fun q => (q.1.1, base + q.2)
    have hVlt : ∀ v ∈ G.graph.vertices, v < base := fun v hv =>
      Nat.lt_succ_of_le (foldl_max_ge_mem hv 0)
    have hnod : (G.graph.vertices ++ ringVerts).Nodup := by
      rw [List.nodup_append]
      refine ⟨hG.1, List.nodup_range.map (fun a b h => by omega), fun a ha b hb hab => ?_⟩
      subst hab
      have := hVlt a ha
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hb; omega
    have hlen : (G.edgeLabels ++ List.replicate N 4 ++ G.unaryPins.map Prod.snd).length =
        (G.graph.edges ++ ringEdges ++ spokeEdges).length := by
      simp [ringEdges, spokeEdges, N, hG.2.1]
    have hend : ∀ e ∈ G.graph.edges ++ ringEdges ++ spokeEdges,
        e.1 ∈ G.graph.vertices ++ ringVerts ∧ e.2 ∈ G.graph.vertices ++ ringVerts := by
      intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · obtain ⟨h1, h2⟩ := hG.2.2.1 e he
        exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        have hiLt : i < N := List.mem_range.mp hi
        have hnxt : (if i + 1 = N then 0 else i + 1) < N := by split_ifs <;> omega
        exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
          List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hnxt, rfl⟩)⟩
      · obtain ⟨⟨p, idx⟩, hp, rfl⟩ := List.mem_map.mp he
        have hget : G.unaryPins[idx]? = some p := by
          simpa using List.mem_zipIdx_iff_getElem?.mp hp
        obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp hget
        have hpMem : p ∈ G.unaryPins := by rw [← hEq]; exact List.getElem_mem hlt
        exact ⟨List.mem_append_left _ (hG.2.2.2.1 p hpMem),
          List.mem_append_right _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hlt, rfl⟩)⟩
    refine ⟨hnod, hlen, hend, by simp, fun v hv => ?_⟩
    simp only [pinDeg_nil, add_zero]
    rw [vertDeg_append, vertDeg_append]
    rcases List.mem_append.mp hv with hvG | hvR
    · have hvLt : v < base := hVlt v hvG
      have hring0 : vertDeg ⟨G.graph.vertices ++ ringVerts, ringEdges⟩ v = 0 :=
        vertDeg_eq_zero_of_ne _ _ _ fun e he => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp he; constructor <;> omega
      have hspoke : vertDeg ⟨G.graph.vertices ++ ringVerts, spokeEdges⟩ v = pinDeg G v := by
        rw [vertDeg_eq_sum_edges, pinDeg_eq_countP]
        have hmap : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
            ((l.zipIdx off).map (fun q => (q.1.1, base + q.2)) |>.map
              fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum =
            l.countP (fun p => decide (p.1 = v)) := fun l => by
          induction l with
          | nil => intro _; simp
          | cons a t ih =>
              intro off
              simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.countP_cons,
                show base + off ≠ v by omega, ↓reduceIte, add_zero, ih (off + 1)]
              by_cases h : a.1 = v <;> simp [h]; omega
        exact hmap G.unaryPins 0
      rw [hring0, hspoke, add_zero]
      exact hG.2.2.2.2 v hvG
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvR
      have hiLt : i < N := List.mem_range.mp hi
      have hG0 : vertDeg ⟨G.graph.vertices ++ ringVerts, G.graph.edges⟩ (base + i) = 0 :=
        vertDeg_eq_zero_of_ne _ _ _ fun e he => by
          obtain ⟨h1, h2⟩ := hG.2.2.1 e he
          have := hVlt _ h1; have := hVlt _ h2; constructor <;> omega
      have hring : vertDeg ⟨G.graph.vertices ++ ringVerts, ringEdges⟩ (base + i) = 2 := by
        rw [vertDeg_eq_sum_edges]
        have hsplit : ∀ l : List (ℕ × ℕ),
            (l.map fun e => (if e.1 = base + i then 1 else 0) +
              (if e.2 = base + i then 1 else 0)).sum =
            (l.map fun e => if e.1 = base + i then 1 else 0).sum +
            (l.map fun e => if e.2 = base + i then 1 else 0).sum := fun l => by
          induction l with | nil => simp | cons a t ih => simp [ih]; omega
        rw [hsplit]
        simp only [ringEdges, List.map_map, Function.comp_def]
        have hf : ((List.range N).map fun j => if base + j = base + i then 1 else 0).sum = 1 :=
          list_sum_indicator_range N (fun j => base + j) (base + i)
            ⟨i, hiLt, rfl, fun j _ hj => by omega⟩
        have hs : ((List.range N).map fun j =>
            if base + (if j + 1 = N then 0 else j + 1) = base + i then 1 else 0).sum = 1 := by
          refine list_sum_indicator_range N (fun j => base + if j + 1 = N then 0 else j + 1)
            (base + i) ?_
          by_cases hi0 : i = 0
          · subst hi0
            refine ⟨N - 1, by omega, by simp [show N - 1 + 1 = N by omega], fun j hj hEq => ?_⟩
            split_ifs at hEq with h1 <;> omega
          · refine ⟨i - 1, by omega, ?_, fun j hj hEq => ?_⟩
            · simp [show i - 1 + 1 = i by omega, show i ≠ N by omega]
            · split_ifs at hEq with h1 <;> omega
        omega
      have hspoke : vertDeg ⟨G.graph.vertices ++ ringVerts, spokeEdges⟩ (base + i) = 1 := by
        rw [vertDeg_eq_sum_edges]
        have hzip : spokeEdges.map (fun e => (if e.1 = base + i then 1 else 0) +
            (if e.2 = base + i then 1 else 0)) =
            (List.range N).map (fun j => if base + j = base + i then 1 else 0) := by
          apply List.ext_getElem (by simp [spokeEdges, N]) fun j hj _ => ?_
          have hjLt : j < N := by simpa [spokeEdges, N] using hj
          simp only [spokeEdges, List.getElem_map, List.getElem_zipIdx, List.getElem_range,
            Nat.zero_add]
          have hmem : G.unaryPins[j].1 ∈ G.graph.vertices :=
            hG.2.2.2.1 _ (List.getElem_mem hjLt)
          have hne : G.unaryPins[j].1 ≠ base + i := by have := hVlt _ hmem; omega
          simp [hne]
        rw [hzip]
        exact list_sum_indicator_range N (fun j => base + j) (base + i)
          ⟨i, hiLt, rfl, fun j _ hj => by omega⟩
      rw [hG0, hring, hspoke]

theorem hol3LabeledRaw_attachRefRing (a : ℂ) (u : ℕ → SymSig 1) (binSigs : ℕ → SymSig 2)
    (h0 : binSigs 0 = edgeSig a a) (h4 : binSigs 4 = ![1, 0, 1])
    (hu : ∀ t ∈ ([3, 2, 1] : List ℕ), binSigs t = ![u t 0, u t 1, u t 0])
    {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G)
    (hTg : guardTags [3, 2, 1] G = true) :
    hol3LabeledRaw binSigs (fun _ => ![0, 0]) (attachRefRing G) =
      (if G.unaryPins.isEmpty then (1 : ℂ) else 2) *
        hol3LabeledRaw (fun _ => edgeSig a a) u G := by
  obtain ⟨hAll0, hPins⟩ := (guardTags_eq_true_iff [3, 2, 1] G).mp hTg
  unfold attachRefRing
  by_cases hN : G.unaryPins.length = 0
  · have hEmp : G.unaryPins = [] := List.eq_nil_of_length_eq_zero hN
    have hIsEmp : G.unaryPins.isEmpty = true := by rw [hEmp]; rfl
    simp only [hN, ↓reduceIte, hIsEmp, one_mul]
    rw [hol3LabeledRaw_eq_sum, hol3LabeledRaw_eq_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp1 : (∏ k : Fin G.unaryPins.length,
        let f := (fun _ : ℕ => (![0, 0] : SymSig 1)) (G.unaryPins[k.val].2)
        unaryWeight (f 0) (f 1) (assignAt G.graph σ G.unaryPins[k.val].1)) = 1 :=
      Finset.prod_eq_one fun k _ => (Nat.not_lt_zero k.val (hN ▸ k.isLt)).elim
    have hp2 : (∏ k : Fin G.unaryPins.length,
        let f := u (G.unaryPins[k.val].2)
        unaryWeight (f 0) (f 1) (assignAt G.graph σ G.unaryPins[k.val].1)) = 1 :=
      Finset.prod_eq_one fun k _ => (Nat.not_lt_zero k.val (hN ▸ k.isLt)).elim
    rw [hp1, hp2, mul_one, mul_one]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hlt : e.val < G.edgeLabels.length := by rw [hG.2.1]; exact e.isLt
    rw [List.getD_eq_getElem _ _ hlt, hAll0 _ (List.getElem_mem hlt), h0]
  · have hNpos : 0 < G.unaryPins.length := Nat.pos_of_ne_zero hN
    have hNotEmp : G.unaryPins.isEmpty = false := by
      cases h : G.unaryPins with | nil => simp [h] at hN | cons _ _ => rfl
    simp only [hN, ↓reduceIte, hNotEmp, Bool.false_eq_true]
    set N := G.unaryPins.length
    set base := G.graph.vertices.foldl max 0 + 1
    set ringVerts := (List.range N).map (base + ·)
    set ringEdges := (List.range N).map fun i => (base + i, base + if i + 1 = N then 0 else i + 1)
    set spokeEdges := G.unaryPins.zipIdx.map fun q => (q.1.1, base + q.2)
    set G' : Graph := ⟨G.graph.vertices ++ ringVerts, G.graph.edges ++ ringEdges ++ spokeEdges⟩
    set labels' := G.edgeLabels ++ List.replicate N 4 ++ G.unaryPins.map Prod.snd
    have hVlen : G'.vertices.length = G.graph.vertices.length + N := by simp [G', ringVerts]
    have hElen : G'.edges.length = G.graph.edges.length + N + N := by
      simp [G', ringEdges, spokeEdges, N]
      omega
    have hVlt : ∀ v ∈ G.graph.vertices, v < base := fun v hv =>
      Nat.lt_succ_of_le (foldl_max_ge_mem hv 0)
    have hnod' : G'.vertices.Nodup := by
      rw [show G'.vertices = G.graph.vertices ++ ringVerts from rfl, List.nodup_append]
      refine ⟨hG.1, List.nodup_range.map (fun a b h => by omega), fun a ha b hb hab => ?_⟩
      subst hab; have := hVlt a ha; obtain ⟨i, _, hi⟩ := List.mem_map.mp hb; omega
    let splitV : (Fin G.graph.vertices.length → Bool) × (Fin N → Bool) ≃
        (Fin G'.vertices.length → Bool) :=
      (Equiv.sumArrowEquivProdArrow (Fin G.graph.vertices.length) (Fin N) Bool).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hVlen.symm)) (Equiv.refl Bool))
    have hAtG : ∀ σ ρ v, v ∈ G.graph.vertices →
        assignAt G' (splitV (σ, ρ)) v = assignAt G.graph σ v := fun σ ρ v hv => by
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < G'.vertices.length := by rw [hVlen]; omega
      have hget : G'.vertices[k]'hk' = v := by
        have hgd : G'.vertices.getD k 0 = v := by
          rw [show G'.vertices = G.graph.vertices ++ ringVerts from rfl,
            List.getD_eq_getElem _ _ (by simp [ringVerts]; omega),
            List.getElem_append_left hk, hvk]
        rw [← List.getD_eq_getElem _ 0 hk', hgd]
      have h1 := assignAt_getElem G' hnod' (splitV (σ, ρ)) ⟨k, hk'⟩
      have h2 := assignAt_getElem G.graph hG.1 σ ⟨k, hk⟩
      rw [hget] at h1; rw [hvk] at h2; rw [h1, h2]
      simp only [splitV, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
        Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
        Function.comp_apply]
      have hc : (finCongr hVlen.symm).symm ⟨k, hk'⟩ = Fin.castAdd N ⟨k, hk⟩ := Fin.ext rfl
      rw [hc, finSumFinEquiv_symm_apply_castAdd]; rfl
    have hAtR : ∀ σ ρ (i : Fin N),
        assignAt G' (splitV (σ, ρ)) (base + i.val) = ρ i := fun σ ρ i => by
      have hk' : G.graph.vertices.length + i.val < G'.vertices.length := by rw [hVlen]; omega
      have hget : G'.vertices[G.graph.vertices.length + i.val]'hk' = base + i.val := by
        have hgd : G'.vertices.getD (G.graph.vertices.length + i.val) 0 = base + i.val := by
          rw [show G'.vertices = G.graph.vertices ++ ringVerts from rfl,
            List.getD_eq_getElem _ _ (by simp [ringVerts]),
            List.getElem_append_right (Nat.le_add_right _ _)]
          simp [ringVerts]
        rw [← List.getD_eq_getElem _ 0 hk', hgd]
      have h1 := assignAt_getElem G' hnod' (splitV (σ, ρ)) ⟨G.graph.vertices.length + i.val, hk'⟩
      rw [hget] at h1; rw [h1]
      simp only [splitV, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
        Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
        Function.comp_apply]
      have hc : (finCongr hVlen.symm).symm ⟨G.graph.vertices.length + i.val, hk'⟩ =
          Fin.natAdd G.graph.vertices.length i := Fin.ext rfl
      rw [hc, finSumFinEquiv_symm_apply_natAdd]; rfl
    let eSplit : (Fin G.graph.edges.length ⊕ Fin N) ⊕ Fin N ≃ Fin G'.edges.length :=
      (finSumFinEquiv.sumCongr (Equiv.refl _)).trans
        (finSumFinEquiv.trans (finCongr hElen.symm))
    have hRaw : hol3LabeledRaw binSigs (fun _ => ![0, 0])
        ⟨G', labels', []⟩ =
        ∑ ρ : Fin N → Bool, ∑ σ : Fin G.graph.vertices.length → Bool,
          (∏ e : Fin G.graph.edges.length,
            edgeWeight a 1 a (assignAt G.graph σ G.graph.edges[e.val].1)
              (assignAt G.graph σ G.graph.edges[e.val].2)) *
          (∏ i : Fin N, if ρ i = ρ ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩
            then (1 : ℂ) else 0) *
          (∏ k : Fin N,
            let t := G.unaryPins[k.val].2
            edgeWeight (u t 0) (u t 1) (u t 0)
              (assignAt G.graph σ G.unaryPins[k.val].1) (ρ k)) := by
      rw [hol3LabeledRaw_eq_sum]
      have hpin0 : ∀ τ : Fin G'.vertices.length → Bool,
          (∏ k : Fin ([] : List (ℕ × ℕ)).length,
            let f := (fun _ : ℕ => (![0, 0] : SymSig 1)) (([] : List (ℕ × ℕ))[k.val].2)
            unaryWeight (f 0) (f 1) (assignAt G' τ ([] : List (ℕ × ℕ))[k.val].1)) = 1 :=
        fun _ => Finset.prod_eq_one fun k _ => (Nat.not_lt_zero k.val k.isLt).elim
      have hdrop : (∑ τ : Fin G'.vertices.length → Bool,
          (∏ e : Fin G'.edges.length,
            let f := binSigs (labels'.getD e.val 0)
            edgeWeight (f 0) (f 1) (f 2) (assignAt G' τ G'.edges[e.val].1)
              (assignAt G' τ G'.edges[e.val].2)) *
          (∏ k : Fin ([] : List (ℕ × ℕ)).length,
            let f := (fun _ : ℕ => (![0, 0] : SymSig 1)) (([] : List (ℕ × ℕ))[k.val].2)
            unaryWeight (f 0) (f 1) (assignAt G' τ ([] : List (ℕ × ℕ))[k.val].1))) =
          ∑ τ : Fin G'.vertices.length → Bool,
            ∏ e : Fin G'.edges.length,
              let f := binSigs (labels'.getD e.val 0)
              edgeWeight (f 0) (f 1) (f 2) (assignAt G' τ G'.edges[e.val].1)
                (assignAt G' τ G'.edges[e.val].2) :=
        Finset.sum_congr rfl fun τ _ => by rw [hpin0 τ, mul_one]
      rw [hdrop, ← Equiv.sum_comp splitV, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type, Fintype.prod_sum_type]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun e _ => ?_
          have hidx : (eSplit (Sum.inl (Sum.inl e))).val = e.val := rfl
          have hgdE : G'.edges.getD e.val (0, 0) = G.graph.edges[e.val] := by
            rw [List.getD_eq_getElem _ _ (by rw [hElen]; omega)]
            simp only [G', List.append_assoc, List.getElem_append_left e.isLt]
          have hEeq : G'.edges[(eSplit (Sum.inl (Sum.inl e))).val] = G.graph.edges[e.val] := by
            rw [← List.getD_eq_getElem _ (0, 0), hidx, hgdE]
          have hLeq : labels'.getD (eSplit (Sum.inl (Sum.inl e))).val 0 = 0 := by
            have hlt : e.val < G.edgeLabels.length := by rw [hG.2.1]; exact e.isLt
            rw [hidx, List.getD_eq_getElem _ _ (by simp [labels', N, hG.2.1]; omega)]
            simp only [labels', List.append_assoc, List.getElem_append_left hlt]
            exact hAll0 _ (List.getElem_mem hlt)
          obtain ⟨h1, h2⟩ := hG.2.2.1 _ (List.getElem_mem e.isLt)
          rw [hEeq, hLeq, h0, hAtG σ ρ _ h1, hAtG σ ρ _ h2]; rfl
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hidx : (eSplit (Sum.inl (Sum.inr i))).val = G.graph.edges.length + i.val := rfl
          have hgdE : G'.edges.getD (G.graph.edges.length + i.val) (0, 0) =
              (base + i.val, base + if i.val + 1 = N then 0 else i.val + 1) := by
            rw [List.getD_eq_getElem _ _ (by rw [hElen]; omega)]
            simp only [G', List.append_assoc]
            rw [List.getElem_append_right (Nat.le_add_right _ _),
              List.getElem_append_left (by simp [ringEdges])]
            simp [ringEdges]
          have hEeq : G'.edges[(eSplit (Sum.inl (Sum.inr i))).val] =
              (base + i.val, base + if i.val + 1 = N then 0 else i.val + 1) := by
            rw [← List.getD_eq_getElem _ (0, 0), hidx, hgdE]
          have hLeq : labels'.getD (eSplit (Sum.inl (Sum.inr i))).val 0 = 4 := by
            rw [hidx, List.getD_eq_getElem _ _ (by simp [labels', N, hG.2.1]; omega)]
            simp only [labels', List.append_assoc]
            rw [List.getElem_append_right (by rw [hG.2.1]; omega),
              List.getElem_append_left (by rw [hG.2.1]; simp)]
            simp
          rw [hEeq, hLeq, h4, hAtR σ ρ i,
            hAtR σ ρ ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩]
          cases ρ i <;> cases ρ ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩ <;>
            simp
      · refine Finset.prod_congr rfl fun k _ => ?_
        have hidx : (eSplit (Sum.inr k)).val = G.graph.edges.length + N + k.val := rfl
        have hgdE : G'.edges.getD (G.graph.edges.length + N + k.val) (0, 0) =
            (G.unaryPins[k.val].1, base + k.val) := by
          rw [List.getD_eq_getElem _ _ (by rw [hElen]; omega)]
          simp only [G', List.append_assoc]
          rw [List.getElem_append_right (by omega),
            List.getElem_append_right (by simp [ringEdges]; omega)]
          simp [spokeEdges, ringEdges, show G.graph.edges.length + N + k.val -
            G.graph.edges.length - N = k.val by omega]
        have hEeq : G'.edges[(eSplit (Sum.inr k)).val] = (G.unaryPins[k.val].1, base + k.val) := by
          rw [← List.getD_eq_getElem _ (0, 0), hidx, hgdE]
        have hLeq : labels'.getD (eSplit (Sum.inr k)).val 0 = G.unaryPins[k.val].2 := by
          rw [hidx, List.getD_eq_getElem _ _ (by simp [labels', N, hG.2.1]; omega)]
          simp only [labels', List.append_assoc]
          rw [List.getElem_append_right (by rw [hG.2.1]; omega),
            List.getElem_append_right (by rw [hG.2.1]; simp; omega)]
          simp [hG.2.1, show G.graph.edges.length + N + k.val - G.graph.edges.length - N = k.val
            by omega]
        have hpm : G.unaryPins[k.val].1 ∈ G.graph.vertices :=
          hG.2.2.2.1 _ (List.getElem_mem k.isLt)
        rw [hEeq, hLeq, hu _ (hPins _ (List.getElem_mem k.isLt)), hAtG σ ρ _ hpm, hAtR σ ρ k]
        rfl
    change hol3LabeledRaw binSigs (fun _ => ![0, 0]) ⟨G', labels', []⟩ = _
    rw [hRaw]
    let ρF : Fin N → Bool := fun _ => false
    let ρT : Fin N → Bool := fun _ => true
    have hFT : ρF ≠ ρT := fun h => by have := congrFun h ⟨0, hNpos⟩; simp [ρF, ρT] at this
    have hRingZero : ∀ ρ : Fin N → Bool, ρ ≠ ρF → ρ ≠ ρT →
        (∏ i : Fin N, if ρ i = ρ ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩
          then (1 : ℂ) else 0) = 0 := by
      intro ρ hneF hneT
      have hex : ∃ i : Fin N, ρ i ≠ ρ ⟨if i.val + 1 = N then 0 else i.val + 1,
          by split_ifs <;> omega⟩ := by
        by_contra hall; push Not at hall
        have hconst : ∀ (m : ℕ) (hm : m < N), ρ ⟨m, hm⟩ = ρ ⟨0, hNpos⟩ := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
              intro hm
              have hstep := hall ⟨m, by omega⟩
              have hneN : m + 1 ≠ N := by omega
              simp only [hneN, ↓reduceIte] at hstep
              exact hstep.symm.trans (ih (by omega))
        cases h0v : ρ ⟨0, hNpos⟩
        · exact hneF (funext fun i => (hconst i.val i.isLt).trans h0v)
        · exact hneT (funext fun i => (hconst i.val i.isLt).trans h0v)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [ite_eq_right hi₀])
    rw [Finset.sum_eq_add ρF ρT hFT (fun ρ _ hne => by
      simp only [hRingZero ρ hne.1 hne.2, mul_zero, zero_mul, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    have hFsum : (∑ σ : Fin G.graph.vertices.length → Bool,
        (∏ e : Fin G.graph.edges.length,
          edgeWeight a 1 a (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2)) *
        (∏ i : Fin N, if ρF i = ρF ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩
          then (1 : ℂ) else 0) *
        (∏ k : Fin N, let t := G.unaryPins[k.val].2
          edgeWeight (u t 0) (u t 1) (u t 0) (assignAt G.graph σ G.unaryPins[k.val].1) (ρF k))) =
        hol3LabeledRaw (fun _ => edgeSig a a) u G := by
      rw [hol3LabeledRaw_eq_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 : (∏ i : Fin N, if ρF i =
          ρF ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩
          then (1 : ℂ) else 0) = 1 := Finset.prod_eq_one fun _ _ => by simp [ρF]
      rw [h1, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      cases assignAt G.graph σ G.unaryPins[k.val].1 <;> simp [ρF]
    have hTsum : (∑ σ : Fin G.graph.vertices.length → Bool,
        (∏ e : Fin G.graph.edges.length,
          edgeWeight a 1 a (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2)) *
        (∏ i : Fin N, if ρT i = ρT ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩
          then (1 : ℂ) else 0) *
        (∏ k : Fin N, let t := G.unaryPins[k.val].2
          edgeWeight (u t 0) (u t 1) (u t 0) (assignAt G.graph σ G.unaryPins[k.val].1) (ρT k))) =
        hol3LabeledRaw (fun _ => edgeSig a a) u G := by
      let flip : (Fin G.graph.vertices.length → Bool) ≃ (Fin G.graph.vertices.length → Bool) :=
        { toFun := fun σ v => !σ v, invFun := fun σ v => !σ v,
          left_inv := fun σ => funext fun v => Bool.not_not _,
          right_inv := fun σ => funext fun v => Bool.not_not _ }
      have hAtFlip : ∀ σ v, v ∈ G.graph.vertices →
          assignAt G.graph (flip σ) v = !assignAt G.graph σ v := fun σ v hv => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        change assignAt G.graph (flip σ) G.graph.vertices[(⟨k, hk⟩ : Fin _).val] =
          !assignAt G.graph σ G.graph.vertices[(⟨k, hk⟩ : Fin _).val]
        rw [assignAt_getElem G.graph hG.1, assignAt_getElem G.graph hG.1]; rfl
      rw [← Equiv.sum_comp flip]
      rw [hol3LabeledRaw_eq_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 : (∏ i : Fin N, if ρT i =
          ρT ⟨if i.val + 1 = N then 0 else i.val + 1, by split_ifs <;> omega⟩
          then (1 : ℂ) else 0) = 1 := Finset.prod_eq_one fun _ _ => by simp [ρT]
      rw [h1, mul_one]
      congr 1
      · refine Finset.prod_congr rfl fun e _ => ?_
        obtain ⟨h1', h2'⟩ := hG.2.2.1 _ (List.getElem_mem e.isLt)
        rw [hAtFlip σ _ h1', hAtFlip σ _ h2', edgeWeight_not]; rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        have hpm := hG.2.2.2.1 _ (List.getElem_mem k.isLt)
        rw [hAtFlip σ _ hpm]
        cases assignAt G.graph σ G.unaryPins[k.val].1 <;> simp [ρT]
    rw [hFsum, hTsum]; ring

theorem computableInPolyTime_attachRefRing :
    ComputableInPolyTime attachRefRing encLabeledReg3Grid encLabeledReg3Grid := by
  unfold attachRefRing
  have hG : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph)
      encLabeledReg3Grid encGraph := by fun_prop
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hNu := (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
  have hNb := ComputableInPolyTime.unary_to_binary.comp hNu
  have hZero := ComputableInPolyTime.decide_eq' hNb (ComputableInPolyTime.const 0)
  have hBase := ComputableInPolyTime.binary_add.comp
    ((computableInPolyTime_listMax.comp hVs).prod (ComputableInPolyTime.const 1))
  have hRange := ComputableInPolyTime.unary_range' hNu
  have hRingVs : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        (List.range G.unaryPins.length).map (G.graph.vertices.foldl max 0 + 1 + ·))
      encLabeledReg3Grid (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hRange ?_
    exact ComputableInPolyTime.binary_add.comp
      ((hBase.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have hRingEs : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        (List.range G.unaryPins.length).map fun i =>
          let base := G.graph.vertices.foldl max 0 + 1
          (base + i, base + if i + 1 = G.unaryPins.length then 0 else i + 1))
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hRange ?_
    let encI := encPair encLabeledReg3Grid encUnary
    have hP : ComputableInPolyTime (fun q : LabeledReg3Grid × ℕ => q.1)
        encI encLabeledReg3Grid := ComputableInPolyTime.fst _ _
    have hI : ComputableInPolyTime (fun q : LabeledReg3Grid × ℕ => q.2) encI encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hIp1 := ComputableInPolyTime.binary_add.comp (hI.prod (ComputableInPolyTime.const 1))
    have hC := ComputableInPolyTime.decide_eq' hIp1 (hNb.comp hP)
    have hNxt := ComputableInPolyTime.ite' hC (ComputableInPolyTime.const (0 : ℕ)) hIp1
    have h1 := ComputableInPolyTime.binary_add.comp ((hBase.comp hP).prod hI)
    have h2 := ComputableInPolyTime.binary_add.comp ((hBase.comp hP).prod hNxt)
    convert h1.prod h2 using 1
    funext q; simp
  have hSpokeEs : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        G.unaryPins.zipIdx.map fun q => (q.1.1, G.graph.vertices.foldl max 0 + 1 + q.2))
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hPins) ?_
    let encQ := encPair encLabeledReg3Grid (encPair (encPair encNat encNat) encUnary)
    have hV1 : ComputableInPolyTime (fun q : LabeledReg3Grid × ((ℕ × ℕ) × ℕ) => q.2.1.1)
        encQ encNat := by fun_prop
    have hV2 : ComputableInPolyTime
        (fun q : LabeledReg3Grid × ((ℕ × ℕ) × ℕ) =>
          q.1.graph.vertices.foldl max 0 + 1 + q.2.2) encQ encNat :=
      ComputableInPolyTime.binary_add.comp
        ((hBase.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    exact hV1.prod hV2
  have hNewGr := encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' hVs hRingVs)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hEs hRingEs) hSpokeEs)
  have hPinTags : ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.unaryPins.map Prod.snd) encLabeledReg3Grid (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hPins
  have hNewEls := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hEls
      (ComputableInPolyTime.replicate hNu (ComputableInPolyTime.const (4 : ℕ))))
    hPinTags
  have hNonEmpty := encLabeledReg3Grid_mk_polyTime hNewGr hNewEls (ComputableInPolyTime.const [])
  convert ComputableInPolyTime.ite' hZero
    (ComputableInPolyTime.id' (encIn := encLabeledReg3Grid)) hNonEmpty using 1
  funext G; simp

/-! ### Circulant Binary Chains (`U10` / `U11`) and Tag Elimination -/

/-- Recursive `k`-step circulant binary chain between endpoints `u` and `v` using `2 * k` fresh
internal vertices `vb, vb + 1, …, vb + 2 * k - 1` (`useU11 = false` for `M10`, `true` for
`M11`). -/
@[expose] def circChainEdges (useU11 : Bool) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, u, v, _ => [(u, v)]
  | k + 1, u, v, vb =>
      if useU11 then
        (u, vb) :: (vb, vb + 1) :: (vb + 1, vb + 1) :: circChainEdges true k vb v (vb + 2)
      else
        (u, vb) :: (vb, vb + 1) :: (vb, vb + 1) :: circChainEdges false k (vb + 1) v (vb + 2)

theorem circChainEdges_zero (useU11 : Bool) (u v vb : ℕ) :
    circChainEdges useU11 0 u v vb = [(u, v)] := rfl

theorem circChainEdges_succ_false (k u v vb : ℕ) :
    circChainEdges false (k + 1) u v vb =
      (u, vb) :: (vb, vb + 1) :: (vb, vb + 1) :: circChainEdges false k (vb + 1) v (vb + 2) := rfl

theorem circChainEdges_succ_true (k u v vb : ℕ) :
    circChainEdges true (k + 1) u v vb =
      (u, vb) :: (vb, vb + 1) :: (vb + 1, vb + 1) :: circChainEdges true k vb v (vb + 2) := rfl

theorem circChainEdges_length (useU11 : Bool) (k u v vb : ℕ) :
    (circChainEdges useU11 k u v vb).length = 3 * k + 1 := by
  induction k generalizing u vb with
  | zero => rfl
  | succ k ih =>
      cases useU11 <;> simp [circChainEdges, ih] <;> omega

theorem circChainEdges_endpoints (useU11 : Bool) (k u v vb : ℕ)
    {e : ℕ × ℕ} (he : e ∈ circChainEdges useU11 k u v vb) :
    (e.1 = u ∨ e.1 = v ∨ (vb ≤ e.1 ∧ e.1 < vb + 2 * k)) ∧
      (e.2 = u ∨ e.2 = v ∨ (vb ≤ e.2 ∧ e.2 < vb + 2 * k)) := by
  induction k generalizing u vb with
  | zero =>
      simp only [circChainEdges, List.mem_singleton] at he; subst he
      exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  | succ k ih =>
      cases useU11
      · simp only [circChainEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | rfl | rfl | htail
        · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨le_rfl, by omega⟩)⟩
        · exact ⟨Or.inr (Or.inr ⟨le_rfl, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        · exact ⟨Or.inr (Or.inr ⟨le_rfl, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        · obtain ⟨h1, h2⟩ := ih (vb + 1) (vb + 2) htail
          refine ⟨?_, ?_⟩
          · rcases h1 with h1 | h1 | ⟨hlo, hhi⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases h2 with h2 | h2 | ⟨hlo, hhi⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · simp only [circChainEdges, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | rfl | rfl | htail
        · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨le_rfl, by omega⟩)⟩
        · exact ⟨Or.inr (Or.inr ⟨le_rfl, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        · exact ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        · obtain ⟨h1, h2⟩ := ih vb (vb + 2) htail
          refine ⟨?_, ?_⟩
          · rcases h1 with h1 | h1 | ⟨hlo, hhi⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases h2 with h2 | h2 | ⟨hlo, hhi⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem vertDeg_circChainEdges (useU11 : Bool) (k u v vb : ℕ)
    (hu : u < vb) (hv : v < vb) (vs : List ℕ) (w : ℕ) :
    vertDeg ⟨vs, circChainEdges useU11 k u v vb⟩ w =
      (if w = u then 1 else 0) + (if w = v then 1 else 0) +
        (if vb ≤ w ∧ w < vb + 2 * k then 3 else 0) := by
  induction k generalizing u vb with
  | zero =>
      simp only [circChainEdges, vertDeg_cons, vertDeg_nil, add_zero, Nat.mul_zero]
      split_ifs <;> omega
  | succ k ih =>
      cases useU11
      · simp only [circChainEdges, Bool.false_eq_true, ↓reduceIte]
        have hstep : vertDeg ⟨vs, (u, vb) :: (vb, vb + 1) :: (vb, vb + 1) ::
            circChainEdges false k (vb + 1) v (vb + 2)⟩ w =
            (if u = w then 1 else 0) + (if vb = w then 1 else 0) +
            ((if vb = w then 1 else 0) + (if vb + 1 = w then 1 else 0)) +
            ((if vb = w then 1 else 0) + (if vb + 1 = w then 1 else 0)) +
            vertDeg ⟨vs, circChainEdges false k (vb + 1) v (vb + 2)⟩ w := by
          simp only [vertDeg_cons]; omega
        rw [hstep, ih (vb + 1) (vb + 2) (by omega) (by omega)]
        by_cases hw0 : w = vb
        · subst hw0
          simp only [show u ≠ w by omega, show w ≠ u by omega, show w ≠ v by omega,
            show w ≠ w + 1 by omega, show w + 1 ≠ w by omega, show ¬ w + 2 ≤ w by omega,
            false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> omega
        by_cases hw1 : w = vb + 1
        · subst hw1
          simp only [show u ≠ vb + 1 by omega, show vb + 1 ≠ u by omega, show vb ≠ vb + 1 by omega,
            show vb + 1 ≠ v by omega, show ¬ vb + 2 ≤ vb + 1 by omega,
            false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> omega
        · have hiff : (vb ≤ w ∧ w < vb + 2 * (k + 1)) ↔ (vb + 2 ≤ w ∧ w < vb + 2 + 2 * k) := by
            omega
          have h1 : vb ≠ w := fun h => hw0 h.symm
          have h2 : vb + 1 ≠ w := fun h => hw1 h.symm
          simp only [h1, h2, hw1, ↓reduceIte, add_zero, zero_add, hiff,
            show u = w ↔ w = u from eq_comm]
          omega
      · simp only [circChainEdges, ↓reduceIte]
        have hstep : vertDeg ⟨vs, (u, vb) :: (vb, vb + 1) :: (vb + 1, vb + 1) ::
            circChainEdges true k vb v (vb + 2)⟩ w =
            (if u = w then 1 else 0) + (if vb = w then 1 else 0) +
            ((if vb = w then 1 else 0) + (if vb + 1 = w then 1 else 0)) +
            ((if vb + 1 = w then 1 else 0) + (if vb + 1 = w then 1 else 0)) +
            vertDeg ⟨vs, circChainEdges true k vb v (vb + 2)⟩ w := by
          simp only [vertDeg_cons]; omega
        rw [hstep, ih vb (vb + 2) (by omega) (by omega)]
        by_cases hw0 : w = vb
        · subst hw0
          simp only [show u ≠ w by omega, show w ≠ u by omega, show w ≠ v by omega,
            show w + 1 ≠ w by omega, show ¬ w + 2 ≤ w by omega,
            false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> omega
        by_cases hw1 : w = vb + 1
        · subst hw1
          simp only [show u ≠ vb + 1 by omega, show vb + 1 ≠ u by omega, show vb ≠ vb + 1 by omega,
            show vb + 1 ≠ vb by omega, show vb + 1 ≠ v by omega, show ¬ vb + 2 ≤ vb + 1 by omega,
            false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> omega
        · have hiff : (vb ≤ w ∧ w < vb + 2 * (k + 1)) ↔ (vb + 2 ≤ w ∧ w < vb + 2 + 2 * k) := by
            omega
          have h1 : vb ≠ w := fun h => hw0 h.symm
          have h2 : vb + 1 ≠ w := fun h => hw1 h.symm
          simp only [h1, h2, hw0, ↓reduceIte, add_zero, zero_add, hiff,
            show u = w ↔ w = u from eq_comm]
          omega

/-- Evaluate the product of `[a, 1, a]` weights along `circChainEdges` given an assignment `f` on
vertex indices. -/
@[expose] def circChainProd (a : ℂ) (useU11 : Bool) (k u v vb : ℕ) (f : ℕ → Bool) : ℂ :=
  ((circChainEdges useU11 k u v vb).map fun e => edgeWeight a 1 a (f e.1) (f e.2)).prod

theorem circChainProd_eq (a : ℂ) (useU11 : Bool) (k u v vb : ℕ) (f : ℕ → Bool) :
    circChainProd a useU11 k u v vb f =
      ((circChainEdges useU11 k u v vb).map fun e => edgeWeight a 1 a (f e.1) (f e.2)).prod :=
  rfl

theorem circChainProd_sum (a : ℂ) (useU11 : Bool) (k u v vb : ℕ)
    (hu : u < vb) (hv : v < vb) (f : ℕ → Bool) :
    (∑ τ : Fin (2 * k) → Bool,
      circChainProd a useU11 k u v vb (fun w =>
        if h : vb ≤ w ∧ w < vb + 2 * k then τ ⟨w - vb, by omega⟩ else f w)) =
      ((if useU11 then M11 a a else M10 a a) ^ k * edgeMat a a)
        (boolToFin2 (f u)) (boolToFin2 (f v)) := by
  induction k generalizing u vb f with
  | zero =>
      simp only [circChainProd, circChainEdges, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, pow_zero, Matrix.one_mul, Nat.mul_zero]
      have h1 : ∀ w, ¬ (vb ≤ w ∧ w < vb + 0) := fun w h => by omega
      simp only [h1, ↓reduceDIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, pow_zero, one_smul]
      cases f u <;> cases f v <;> simp [edgeMat_row_zero, edgeMat_row_one]
  | succ k ih =>
      let eSplit : (Bool × Bool) × (Fin (2 * k) → Bool) ≃ (Fin (2 * (k + 1)) → Bool) :=
        { toFun := fun ⟨⟨b0, b1⟩, τ⟩ i =>
            if h0 : i.val = 0 then b0
            else if h1 : i.val = 1 then b1
            else τ ⟨i.val - 2, by omega⟩
          invFun := fun ρ => ((ρ ⟨0, by omega⟩, ρ ⟨1, by omega⟩),
            fun i => ρ ⟨i.val + 2, by omega⟩)
          left_inv := fun ⟨⟨b0, b1⟩, τ⟩ => by
            ext1; · rfl
            · funext i; simp
          right_inv := fun ρ => funext fun i => by
            rcases i with ⟨m, hm⟩
            rcases m with _ | _ | m <;> simp }
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      have hstep : ∀ (p : Bool × Bool),
          (∑ τ : Fin (2 * k) → Bool,
            circChainProd a useU11 (k + 1) u v vb (fun w =>
              if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit (p, τ) ⟨w - vb, by omega⟩
              else f w)) =
          (if useU11 then
            edgeWeight a 1 a (f u) p.1 * edgeWeight a 1 a p.1 p.2 * edgeWeight a 1 a p.2 p.2 *
              ((M11 a a) ^ k * edgeMat a a) (boolToFin2 p.1) (boolToFin2 (f v))
          else
            edgeWeight a 1 a (f u) p.1 * edgeWeight a 1 a p.1 p.2 * edgeWeight a 1 a p.1 p.2 *
              ((M10 a a) ^ k * edgeMat a a) (boolToFin2 p.2) (boolToFin2 (f v))) := by
        rintro ⟨b0, b1⟩
        let f' : ℕ → Bool := fun w => if w = vb then b0 else if w = vb + 1 then b1 else f w
        have hfu : f' u = f u := by simp [f', show u ≠ vb by omega, show u ≠ vb + 1 by omega]
        have hfv : f' v = f v := by simp [f', show v ≠ vb by omega, show v ≠ vb + 1 by omega]
        have hf0 : f' vb = b0 := by simp [f']
        have hf1 : f' (vb + 1) = b1 := by simp [f']
        have hEqf : ∀ (τ : Fin (2 * k) → Bool) (w : ℕ),
            (if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
              else f w) =
            (if h : vb + 2 ≤ w ∧ w < vb + 2 + 2 * k then τ ⟨w - (vb + 2), by omega⟩
              else f' w) := fun τ w => by
          by_cases h0 : w = vb
          · rw [h0]; simp [eSplit, f']
          by_cases h1 : w = vb + 1
          · rw [h1]
            have hA : vb ≤ vb + 1 ∧ vb + 1 < vb + 2 * (k + 1) := by omega
            have hB : ¬ (vb + 2 ≤ vb + 1 ∧ vb + 1 < vb + 2 + 2 * k) := by omega
            have hsub : vb + 1 - vb = 1 := by omega
            simp only [hA, hB, ↓reduceDIte, eSplit, Equiv.coe_fn_mk, hsub,
              show (1 : ℕ) ≠ 0 by decide, f', show vb + 1 ≠ vb by omega, ↓reduceIte]
            rfl
          by_cases h2 : vb + 2 ≤ w ∧ w < vb + 2 + 2 * k
          · have h2' : vb ≤ w ∧ w < vb + 2 * (k + 1) := by omega
            have hne0 : w - vb ≠ 0 := by omega
            have hne1 : w - vb ≠ 1 := by omega
            simp only [h2', h2, ↓reduceDIte, eSplit, Equiv.coe_fn_mk, hne0, hne1]
            exact congrArg τ (Fin.ext (by dsimp only; omega))
          · have h2' : ¬ (vb ≤ w ∧ w < vb + 2 * (k + 1)) := fun ⟨ha, hb⟩ =>
              h2 ⟨by omega, by omega⟩
            simp [h2', h2, f', h0, h1]
        have hcongr : ∀ (u' : ℕ) (τ : Fin (2 * k) → Bool),
            circChainProd a useU11 k u' v (vb + 2) (fun w =>
              if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
              else f w) =
            circChainProd a useU11 k u' v (vb + 2) (fun w =>
              if h : vb + 2 ≤ w ∧ w < vb + 2 + 2 * k then τ ⟨w - (vb + 2), by omega⟩
              else f' w) := fun u' τ => by
          simp only [circChainProd]; congr 1; apply List.map_congr_left
          intro e _; rw [hEqf τ e.1, hEqf τ e.2]
        cases useU11
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfact : ∀ τ : Fin (2 * k) → Bool,
              circChainProd a false (k + 1) u v vb (fun w =>
                if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
                else f w) =
              (edgeWeight a 1 a (f u) b0 * edgeWeight a 1 a b0 b1 * edgeWeight a 1 a b0 b1) *
                circChainProd a false k (vb + 1) v (vb + 2) (fun w =>
                  if h : vb + 2 ≤ w ∧ w < vb + 2 + 2 * k then τ ⟨w - (vb + 2), by omega⟩
                  else f' w) := fun τ => by
            have hstep' : circChainProd a false (k + 1) u v vb (fun w =>
                if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
                else f w) =
                edgeWeight a 1 a
                  (if h : vb ≤ u ∧ u < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨u - vb, by omega⟩ else f u)
                  (if h : vb ≤ vb ∧ vb < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb - vb, by omega⟩ else f vb) *
                (edgeWeight a 1 a
                  (if h : vb ≤ vb ∧ vb < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb - vb, by omega⟩ else f vb)
                  (if h : vb ≤ vb + 1 ∧ vb + 1 < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb + 1 - vb, by omega⟩ else f (vb + 1)) *
                (edgeWeight a 1 a
                  (if h : vb ≤ vb ∧ vb < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb - vb, by omega⟩ else f vb)
                  (if h : vb ≤ vb + 1 ∧ vb + 1 < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb + 1 - vb, by omega⟩ else f (vb + 1)) *
                circChainProd a false k (vb + 1) v (vb + 2) (fun w =>
                  if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
                  else f w))) := rfl
            rw [hstep', hcongr (vb + 1) τ]
            have h0' := hEqf τ u; have h1' := hEqf τ vb; have h2' := hEqf τ (vb + 1)
            simp only [show ¬ (vb + 2 ≤ u ∧ u < vb + 2 + 2 * k) by omega,
              show ¬ (vb + 2 ≤ vb ∧ vb < vb + 2 + 2 * k) by omega,
              show ¬ (vb + 2 ≤ vb + 1 ∧ vb + 1 < vb + 2 + 2 * k) by omega, ↓reduceDIte,
              hfu, hf0, hf1] at h0' h1' h2'
            rw [h0', h1', h2']; ring
          simp_rw [hfact, ← Finset.mul_sum]
          rw [ih (vb + 1) (vb + 2) (by omega) (by omega) f']
          simp [hf1, hfv]
        · simp only [↓reduceIte]
          have hfact : ∀ τ : Fin (2 * k) → Bool,
              circChainProd a true (k + 1) u v vb (fun w =>
                if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
                else f w) =
              (edgeWeight a 1 a (f u) b0 * edgeWeight a 1 a b0 b1 * edgeWeight a 1 a b1 b1) *
                circChainProd a true k vb v (vb + 2) (fun w =>
                  if h : vb + 2 ≤ w ∧ w < vb + 2 + 2 * k then τ ⟨w - (vb + 2), by omega⟩
                  else f' w) := fun τ => by
            have hstep' : circChainProd a true (k + 1) u v vb (fun w =>
                if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
                else f w) =
                edgeWeight a 1 a
                  (if h : vb ≤ u ∧ u < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨u - vb, by omega⟩ else f u)
                  (if h : vb ≤ vb ∧ vb < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb - vb, by omega⟩ else f vb) *
                (edgeWeight a 1 a
                  (if h : vb ≤ vb ∧ vb < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb - vb, by omega⟩ else f vb)
                  (if h : vb ≤ vb + 1 ∧ vb + 1 < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb + 1 - vb, by omega⟩ else f (vb + 1)) *
                (edgeWeight a 1 a
                  (if h : vb ≤ vb + 1 ∧ vb + 1 < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb + 1 - vb, by omega⟩ else f (vb + 1))
                  (if h : vb ≤ vb + 1 ∧ vb + 1 < vb + 2 * (k + 1) then
                    eSplit ((b0, b1), τ) ⟨vb + 1 - vb, by omega⟩ else f (vb + 1)) *
                circChainProd a true k vb v (vb + 2) (fun w =>
                  if h : vb ≤ w ∧ w < vb + 2 * (k + 1) then eSplit ((b0, b1), τ) ⟨w - vb, by omega⟩
                  else f w))) := rfl
            rw [hstep', hcongr vb τ]
            have h0' := hEqf τ u; have h1' := hEqf τ vb; have h2' := hEqf τ (vb + 1)
            simp only [show ¬ (vb + 2 ≤ u ∧ u < vb + 2 + 2 * k) by omega,
              show ¬ (vb + 2 ≤ vb ∧ vb < vb + 2 + 2 * k) by omega,
              show ¬ (vb + 2 ≤ vb + 1 ∧ vb + 1 < vb + 2 + 2 * k) by omega, ↓reduceDIte,
              hfu, hf0, hf1] at h0' h1' h2'
            rw [h0', h1', h2']; ring
          simp_rw [hfact, ← Finset.mul_sum]
          rw [ih vb (vb + 2) (by omega) (by omega) f']
          simp [hf0, hfv]
      simp_rw [hstep, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [pow_succ', Matrix.mul_assoc]
      cases useU11 <;> cases f u <;> cases f v <;>
        simp [M10_row_zero, M10_row_one, M11_row_zero, M11_row_one, Matrix.mul_apply,
          Fin.sum_univ_two] <;> ring


end Papers.arxiv_1001_0464
