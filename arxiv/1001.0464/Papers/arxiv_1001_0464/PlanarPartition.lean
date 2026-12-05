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

public import Papers.arxiv_1001_0464.GadgetsUnary

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Data.List.GetD

/-!
# Planar Edge Partitioning and Single-Pin Attachment Surgery

Provides the reusable polynomial-time planar edge-partitioning surgery (`partitionEdgesGraph`,
`partitionEdgesCert`) and single-pin unary attachment (`attachOneUnaryPinGraph`,
`attachOneUnaryPinCert`) shared by unary-tag substitution (`GadgetsSubst`) and edge-subdivision
gadgets (`GadgetsSubdiv`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM

/-! ### List & Degree Helper Lemmas -/

theorem le_foldl_max (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (max acc a)
      refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right acc x).trans h1
      · exact h2 x hx

theorem list_nodup_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (h1 : ∀ a ∈ l, (f a).Nodup)
    (h2 : l.Pairwise fun a b => ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      rw [List.pairwise_cons] at h2
      refine ⟨h1 a (List.mem_cons_self ..),
        ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2.2, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      exact h2.1 b hb x hx hxb

theorem pairwise_zipIdx {α : Type*} (l : List α) :
    l.zipIdx.Pairwise fun a b => a.2 < b.2 := by
  have h : ∀ (l : List α) (n : ℕ), (l.zipIdx n).Pairwise fun a b => a.2 < b.2 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro n
        simp only [List.zipIdx_cons, List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih (n + 1)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
        simp only [List.getElem_zipIdx]
        omega
  exact h l 0

theorem vertDeg_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × ℕ)) (vs : List ℕ) (v : ℕ) :
    vertDeg ⟨vs, l.flatMap f⟩ v = (l.map fun a => vertDeg ⟨vs, f a⟩ v).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, vertDeg_append, List.map_cons, List.sum_cons, ih]

theorem vertDeg_map_eq_of_inj (es : List (ℕ × ℕ)) (f : ℕ → ℕ) (u : ℕ)
    (hinj : ∀ e ∈ es, (f e.1 = f u ↔ e.1 = u) ∧ (f e.2 = f u ↔ e.2 = u))
    (vs1 vs2 : List ℕ) :
    vertDeg ⟨vs1, es.map fun e => (f e.1, f e.2)⟩ (f u) = vertDeg ⟨vs2, es⟩ u := by
  induction es with
  | nil => simp
  | cons e es ih =>
      have he := hinj e (List.mem_cons_self ..)
      have htl := ih (fun e' he' => hinj e' (List.mem_cons_of_mem _ he'))
      rw [List.map_cons, vertDeg_cons, vertDeg_cons]
      simp only [he.1, he.2, htl]

theorem vertDeg_edges_zero_of_ne (es : List (ℕ × ℕ)) (vs : List ℕ) (v : ℕ)
    (hne : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) :
    vertDeg ⟨vs, es⟩ v = 0 :=
  vertDeg_eq_zero_of_forall hne

theorem sum_map_eq_single {α : Type*} (l : List α) (f : α → ℕ) (i : ℕ)
    (hi : i < l.length) (hzero : ∀ j (hj : j < l.length), j ≠ i → f l[j] = 0) :
    (l.map f).sum = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      cases i with
      | zero =>
          have hz : (l.map f).sum = 0 := by
            apply List.sum_eq_zero; intro y hy
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
            exact hzero (j + 1) (by simp; omega) (by omega)
          simp [hz]
      | succ i =>
          have ha : f a = 0 := hzero 0 (by simp) (by omega)
          have htl := ih i (by simp at hi; omega) fun j hj hne =>
            hzero (j + 1) (by simp; omega) (by omega)
          simp [ha, htl]

/-! ### Polynomial-Time Helpers (`listMax`, `div2`, `mod2`) -/

theorem computableInPolyTime_listMax :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
  have hmax : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat :=
    by
      have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat := by
        fun_prop
      have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat := by
        fun_prop
      convert ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' h1 h2) h2 h1 using 1
      funext ⟨a, b⟩
      by_cases h : a < b
      · simp [h, Nat.max_eq_right (Nat.le_of_lt h)]
      · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]
  have hmem : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons a l ih =>
        intro acc
        simp only [List.foldl_cons]
        rcases ih (max acc a) with h | h
        · rw [h]
          by_cases hab : acc ≤ a
          · right; rw [Nat.max_eq_right hab]; exact List.mem_cons_self ..
          · left; exact Nat.max_eq_left (Nat.le_of_not_le hab)
        · exact Or.inr (List.mem_cons_of_mem _ h)
  exact ComputableInPolyTime.foldl' (encA := encNat) (encB := encNat) (encL := encList encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hmax
    (B := fun l => (encList encNat l).length) PolyBounded.self fun l i _ => by
      rcases hmem (l.take i) 0 with h | h
      · rw [h]; change (0 : ℕ).bits.length ≤ _; simp
      · exact length_le_encList_of_mem encNat (List.mem_of_mem_take h)

theorem computableInPolyTime_binary_div2 :
    ComputableInPolyTime (fun n : ℕ => n / 2) encNat encNat := by
  have h := ComputableInPolyTime.binary_shiftRight'
    (ComputableInPolyTime.id' (encIn := encNat)) (ComputableInPolyTime.const 1)
  convert h using 1
  funext n
  simp [Nat.shiftRight_eq_div_pow]

theorem computableInPolyTime_binary_mod2 :
    ComputableInPolyTime (fun n : ℕ => n % 2) encNat encNat := by
  have h := ComputableInPolyTime.binary_and'
    (ComputableInPolyTime.id' (encIn := encNat)) (ComputableInPolyTime.const 1)
  convert h using 1
  funext n
  exact (Nat.and_one_is_mod n).symm

/-! ### Stable Edge Partitioning (`partitionEdgesGraph` / `partitionEdgesCert`) -/

/-- Stable partition order of indices `0, …, flags.length - 1`: `false`-flagged indices first,
followed by `true`-flagged indices. -/
@[expose] def partitionOldOrder (flags : List Bool) : List ℕ :=
  let idxs := List.range flags.length
  (idxs.filter fun i => !flags.getD i false) ++ (idxs.filter fun i => flags.getD i false)

/-- Destination index of edge `i` under the stable partition defined by `flags`. -/
@[expose] def partitionNewPos (flags : List Bool) (i : ℕ) : ℕ :=
  if flags.getD i false then
    flags.countP (fun b => !b) + (flags.take i).countP (fun b => b)
  else
    (flags.take i).countP (fun b => !b)

/-- Reorder the edges of `G` according to `partitionOldOrder flags`. -/
@[expose] def partitionEdgesGraph (G : Graph) (flags : List Bool) : Graph :=
  ⟨G.vertices, (partitionOldOrder flags).map fun i => G.edges.getD i (0, 0)⟩

@[simp] theorem partitionEdgesGraph_vertices (G : Graph) (flags : List Bool) :
    (partitionEdgesGraph G flags).vertices = G.vertices := rfl

theorem partitionEdgesGraph_edges (G : Graph) (flags : List Bool) :
    (partitionEdgesGraph G flags).edges =
      (partitionOldOrder flags).map fun i => G.edges.getD i (0, 0) := rfl

/-- Conjugate rotation certificate `c` through the edge permutation of `flags`. -/
@[expose] def partitionEdgesCert (c : RotationCertificate) (flags : List Bool) :
    RotationCertificate :=
  let oldOrd := partitionOldOrder flags
  ⟨(List.range (2 * flags.length)).map fun d' =>
    let oldD := 2 * oldOrd.getD (d' / 2) 0 + (d' % 2)
    let nextD := c.successor.getD oldD 0
    2 * partitionNewPos flags (nextD / 2) + (nextD % 2)⟩

private theorem countP_range_getD (flags : List Bool) (q : Bool → Bool) :
    ∀ k ≤ flags.length,
      (List.range k).countP (fun j => q (flags.getD j false)) = (flags.take k).countP q := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      rw [List.range_succ, List.countP_append, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega), Option.toList_some, List.countP_append,
        List.countP_singleton, List.countP_singleton,
        List.getD_eq_getElem _ _ (by omega)]

private theorem getElem_filter_range (p : ℕ → Bool) :
    ∀ m i, i < m → p i = true →
      ∃ hlt : (List.range i).countP p < ((List.range m).filter p).length,
        ((List.range m).filter p)[(List.range i).countP p]'hlt = i := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi hp
      rw [List.range_succ, List.filter_append]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · obtain ⟨h1, h2⟩ := ih i hlt hp
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [List.getElem_append_left h1]
        exact h2
      · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil]
        have hlen : ((List.range i).filter p).length = (List.range i).countP p :=
          (List.countP_eq_length_filter ..).symm
        refine ⟨by rw [List.length_append, hlen]; simp, ?_⟩
        rw [List.getElem_append_right (by rw [hlen])]
        simp [hlen]

private theorem countP_not_add_self (l : List Bool) :
    l.countP (fun b => !b) + l.countP (fun b => b) = l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp <;> omega

theorem partitionOldOrder_length (flags : List Bool) :
    (partitionOldOrder flags).length = flags.length := by
  unfold partitionOldOrder
  rw [List.length_append, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    countP_range_getD flags (fun b => !b) _ le_rfl,
    countP_range_getD flags (fun b => b) _ le_rfl, List.take_length]
  exact countP_not_add_self flags

theorem partitionOldOrder_getElem_lt (flags : List Bool) (k : ℕ)
    (hk : k < (partitionOldOrder flags).length) :
    (partitionOldOrder flags)[k] < flags.length := by
  have hmem : (partitionOldOrder flags)[k] ∈ partitionOldOrder flags := List.getElem_mem hk
  unfold partitionOldOrder at hmem
  rcases List.mem_append.mp hmem with h | h
  · exact List.mem_range.mp (List.mem_filter.mp h).1
  · exact List.mem_range.mp (List.mem_filter.mp h).1

theorem partitionNewPos_lt (flags : List Bool) {i : ℕ} (hi : i < flags.length) :
    partitionNewPos flags i < flags.length := by
  unfold partitionNewPos
  have h1 := countP_not_add_self flags
  by_cases hf : flags.getD i false = true
  · rw [ite_eq_left hf]
    have hlt : (flags.take i).countP (fun b => b) < flags.countP (fun b => b) := by
      have hsp := congrArg (List.countP fun b => b) (List.take_append_drop i flags)
      rw [List.countP_append] at hsp
      have hd : flags.drop i = flags[i] :: flags.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hbi : flags[i] = true := by rwa [List.getD_eq_getElem _ _ hi] at hf
      rw [hd, List.countP_cons, hbi] at hsp
      simp at hsp; omega
    omega
  · rw [ite_eq_right hf]
    have hlt : (flags.take i).countP (fun b => !b) < flags.countP (fun b => !b) := by
      have hsp := congrArg (List.countP fun b => !b) (List.take_append_drop i flags)
      rw [List.countP_append] at hsp
      have hd : flags.drop i = flags[i] :: flags.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hbi : flags[i] = false := by
        rw [List.getD_eq_getElem _ _ hi] at hf
        cases h : flags[i]
        · rfl
        · exact (hf h).elim
      rw [hd, List.countP_cons, hbi] at hsp
      simp at hsp; omega
    omega

theorem partitionOldOrder_getElem_partitionNewPos (flags : List Bool) {i : ℕ}
    (hi : i < flags.length) :
    (partitionOldOrder flags)[partitionNewPos flags i]'(by
      rw [partitionOldOrder_length]; exact partitionNewPos_lt flags hi) = i := by
  unfold partitionOldOrder partitionNewPos
  have hlenF : ((List.range flags.length).filter fun j => !flags.getD j false).length =
      flags.countP (fun b => !b) := by
    rw [← List.countP_eq_length_filter, countP_range_getD flags (fun b => !b) _ le_rfl,
      List.take_length]
  by_cases hf : flags.getD i false = true
  · simp only [hf, ↓reduceIte]
    have hcnt := countP_range_getD flags (fun b => b) i (Nat.le_of_lt hi)
    obtain ⟨hlt, hget⟩ := getElem_filter_range (fun j => flags.getD j false) flags.length i hi hf
    rw [List.getElem_append_right (by rw [hlenF]; omega)]
    have hsub : flags.countP (fun b => !b) + (flags.take i).countP (fun b => b) -
        ((List.range flags.length).filter fun j => !flags.getD j false).length =
        (List.range i).countP (fun j => flags.getD j false) := by
      rw [hlenF, ← hcnt]; omega
    exact Eq.trans (by congr 1) hget
  · have hf0 : flags.getD i false = false := Bool.eq_false_iff.mpr hf
    simp only [hf0, Bool.false_eq_true, ↓reduceIte]
    have hnf : (!flags.getD i false) = true := by rw [hf0]; rfl
    have hcnt := countP_range_getD flags (fun b => !b) i (Nat.le_of_lt hi)
    obtain ⟨hlt, hget⟩ :=
      getElem_filter_range (fun j => !flags.getD j false) flags.length i hi hnf
    rw [List.getElem_append_left (by rw [← hcnt]; exact hlt)]
    exact Eq.trans (by congr 1; exact hcnt.symm) hget

/-- Equivalence `Fin flags.length ≃ Fin flags.length` sending old edge index `i` to new edge index
`partitionNewPos flags i` and inverse sending new index `k` to `(partitionOldOrder flags)[k]`. -/
noncomputable def partitionEquiv (flags : List Bool) : Fin flags.length ≃ Fin flags.length :=
  let toF : Fin flags.length → Fin flags.length :=
    fun i => ⟨partitionNewPos flags i.val, partitionNewPos_lt flags i.isLt⟩
  let invF : Fin flags.length → Fin flags.length :=
    fun k => ⟨(partitionOldOrder flags)[k.val]'(by rw [partitionOldOrder_length]; exact k.isLt),
      partitionOldOrder_getElem_lt flags k.val (by rw [partitionOldOrder_length]; exact k.isLt)⟩
  have hleft : Function.LeftInverse invF toF := fun i =>
    Fin.ext (partitionOldOrder_getElem_partitionNewPos flags i.isLt)
  have hbij : Function.Bijective invF :=
    ⟨Finite.injective_iff_surjective.mpr hleft.surjective, hleft.surjective⟩
  have hright : Function.RightInverse invF toF := fun k => by
    apply hbij.1
    rw [hleft (invF k)]
  ⟨toF, invF, hleft, hright⟩

theorem partitionEdgesGraph_edges_eq {G : Graph} {flags : List Bool}
    (hlen : flags.length = G.edges.length) :
    (partitionEdgesGraph G flags).edges =
      ((G.edges.zip flags).filter fun ef => !ef.2).map Prod.fst ++
        ((G.edges.zip flags).filter fun ef => ef.2).map Prod.fst := by
  have hpart : ∀ (q : Bool → Bool),
      ((List.range flags.length).filter fun i => q (flags.getD i false)).map
        (fun i => G.edges.getD i (0, 0)) =
      ((G.edges.zip flags).filter fun ef => q ef.2).map Prod.fst := by
    intro q
    have hzip : G.edges.zip flags =
        (List.range flags.length).map fun i => (G.edges.getD i (0, 0), flags.getD i false) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi _
        simp only [List.length_zip, hlen, min_self] at hi
        simp only [List.getElem_zip, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    rw [hzip, List.filter_map, List.map_map]
    rfl
  simp only [partitionEdgesGraph, partitionOldOrder, List.map_append]
  rw [hpart (fun b => !b), hpart (fun b => b)]

theorem verifyGenusZero_partitionEdges {G : Graph} {c : RotationCertificate} {flags : List Bool}
    (hlen : flags.length = G.edges.length)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hc : verifyGenusZero G c = true) :
    verifyGenusZero (partitionEdgesGraph G flags) (partitionEdgesCert c flags) = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  let r := decode G c hrot
  let H := partitionEdgesGraph G flags
  have hHlen : H.edges.length = flags.length := by
    simp [H, partitionEdgesGraph, partitionOldOrder_length]
  let eEdge : Fin G.edges.length ≃ Fin H.edges.length :=
    (finCongr hlen.symm).trans ((partitionEquiv flags).trans (finCongr hHlen.symm))
  let eDart : Dart G ≃ Dart H := eEdge.prodCongr (Equiv.refl Bool)
  have hEdgeVal : ∀ k : Fin H.edges.length,
      H.edges[k.val] = G.edges[(eEdge.symm k).val] := fun k => by
    simp only [H, partitionEdgesGraph, List.getElem_map]
    have hk' : k.val < (partitionOldOrder flags).length := by
      rw [partitionOldOrder_length, ← hHlen]; exact k.isLt
    have hlt : (partitionOldOrder flags)[k.val]'hk' < G.edges.length := by
      rw [← hlen]; exact partitionOldOrder_getElem_lt flags k.val hk'
    rw [List.getD_eq_getElem _ _ hlt]
    rfl
  have hv : ∀ d : Dart G, (eDart d).vertex = d.vertex := by
    intro d
    rcases d with ⟨i, b⟩
    have h1 := hEdgeVal (eEdge i)
    simp only [Equiv.symm_apply_apply] at h1
    cases b <;> simp [eDart, Dart.vertex, Graph.edgeEndpoint, h1]
  have hvv : ∀ a b : Dart G, (eDart a).vertex = (eDart b).vertex ↔ a.vertex = b.vertex :=
    fun a b => by rw [hv a, hv b]
  have hrev : ∀ a : Dart G, eDart a.reverse = (eDart a).reverse := fun ⟨_, _⟩ => rfl
  have hH_decl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices := by
    rw [endpointsDeclared_iff] at hG ⊢
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    rw [hEdgeVal ⟨k, hk⟩]
    exact hG _ (List.getElem_mem _)
  have hgenH : (r.transport eDart hvv).NumericalGenusZero :=
    numericalGenusZero_transport r eDart hvv hrev hG hH_decl hgen
  have hcert : ofRotation (r.transport eDart hvv) = partitionEdgesCert c flags := by
    rw [ofRotation_eq_iff]
    refine ⟨by simp [partitionEdgesCert, hHlen], fun d' => ?_⟩
    obtain ⟨d, rfl⟩ := eDart.surjective d'
    have hrotTr : (r.transport eDart hvv).rotate (eDart d) = eDart (r.rotate d) := by
      simp [RotationSystem.transport]
    rw [hrotTr]
    have hidx : ∀ x : Dart G, (eDart x).index =
        2 * partitionNewPos flags x.1.val + x.2.toNat := fun ⟨i, b⟩ => rfl
    have hdLt : (eDart d).index < 2 * flags.length := by
      rw [← hHlen]; exact dart_index_lt (eDart d)
    rw [List.getD_eq_getElem _ _ (by simp [partitionEdgesCert, hdLt])]
    simp only [partitionEdgesCert, List.getElem_map, List.getElem_range]
    have hdiv : (eDart d).index / 2 = (eEdge d.1).val := by
      rcases d with ⟨i, b⟩; cases b <;> simp [eDart, Dart.index]; omega
    have hmod : (eDart d).index % 2 = d.2.toNat := by
      rcases d with ⟨i, b⟩; cases b <;> simp [eDart, Dart.index]
    have hOldIdx : (partitionOldOrder flags).getD ((eDart d).index / 2) 0 = d.1.val := by
      rw [hdiv]
      have hlt : (eEdge d.1).val < (partitionOldOrder flags).length := by
        rw [partitionOldOrder_length, ← hHlen]; exact (eEdge d.1).isLt
      rw [List.getD_eq_getElem _ _ hlt]
      have hinv := congrArg Fin.val (eEdge.symm_apply_apply d.1)
      simpa [eEdge, partitionEquiv] using hinv
    have holdD : 2 * (partitionOldOrder flags).getD ((eDart d).index / 2) 0 + (eDart d).index % 2 =
        d.index := by
      rw [hOldIdx, hmod]; rfl
    rw [holdD, ← index_decode_rotate hrot d]
    have hrdiv : (r.rotate d).index / 2 = (r.rotate d).1.val := by
      rcases r.rotate d with ⟨i, b⟩; cases b <;> simp [Dart.index]; omega
    have hrmod : (r.rotate d).index % 2 = (r.rotate d).2.toNat := by
      rcases r.rotate d with ⟨i, b⟩; cases b <;> simp [Dart.index]
    rw [hrdiv, hrmod, hidx (r.rotate d)]
  rw [← hcert]
  exact verifyGenusZero_ofRotation (r.transport eDart hvv) hH_decl hgenH

theorem computableInPolyTime_partitionOldOrder :
    ComputableInPolyTime partitionOldOrder (encList encBool) (encList encNat) := by
  have hLen : ComputableInPolyTime (fun fl : List Bool => fl.length) (encList encBool) encUnary :=
    ComputableInPolyTime.length encBool
  have hIdxs : ComputableInPolyTime (fun fl : List Bool => List.range fl.length)
      (encList encBool) (encList encUnary) := ComputableInPolyTime.range.comp hLen
  have hGet : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair (encList encBool) encUnary) encBool :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _) false
  have hNotGet : ComputableInPolyTime (fun p : List Bool × ℕ => !p.1.getD p.2 false)
      (encPair (encList encBool) encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp hGet
  have hF := ComputableInPolyTime.filterWithInput (test := fun fl i => !fl.getD i false)
    hIdxs hNotGet
  have hT := ComputableInPolyTime.filterWithInput (test := fun fl i => fl.getD i false)
    hIdxs hGet
  have hApp := ComputableInPolyTime.listAppend' hF hT
  convert (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hApp using 1
  funext fl
  simp [partitionOldOrder]

theorem computableInPolyTime_partitionNewPos :
    ComputableInPolyTime (fun p : List Bool × ℕ => partitionNewPos p.1 p.2)
      (encPair (encList encBool) encNat) encNat := by
  let encIn := encPair (encList encBool) encNat
  have hFl : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encIn (encList encBool) := by
    fun_prop
  have hI : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encIn encNat := by fun_prop
  have hLen : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp hFl
  have hCap : ComputableInPolyTime (fun p : List Bool × ℕ => min p.1.length p.2) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hLen hI
  have hCond : ComputableInPolyTime
      (fun p : List Bool × ℕ => p.1.getD (min p.1.length p.2) false) encIn encBool :=
    ComputableInPolyTime.listGetDWithInput hFl hCap false
  have hTake : ComputableInPolyTime
      (fun p : List Bool × ℕ => p.1.take (min p.1.length p.2)) encIn (encList encBool) :=
    ComputableInPolyTime.listTakeWithInput hFl hCap
  have hCntF : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.countP (fun b => !b))
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hFl
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ _))
  have hTakeT : ComputableInPolyTime
      (fun p : List Bool × ℕ => (p.1.take (min p.1.length p.2)).countP (fun b => b))
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hTake (ComputableInPolyTime.snd _ _)
  have hTakeF : ComputableInPolyTime
      (fun p : List Bool × ℕ => (p.1.take (min p.1.length p.2)).countP (fun b => !b))
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hTake
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ _))
  have hTrueBranch : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        p.1.countP (fun b => !b) + (p.1.take (min p.1.length p.2)).countP (fun b => b))
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (hCntF.prod hTakeT))
  have hFalseBranch : ComputableInPolyTime
      (fun p : List Bool × ℕ => (p.1.take (min p.1.length p.2)).countP (fun b => !b))
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hTakeF
  convert ComputableInPolyTime.ite' hCond hTrueBranch hFalseBranch using 1
  funext ⟨fl, i⟩
  unfold partitionNewPos
  have htk : fl.take (min fl.length i) = fl.take i := by
    by_cases h : i ≤ fl.length
    · rw [Nat.min_eq_right h]
    · rw [Nat.min_eq_left (Nat.le_of_not_le h), List.take_length,
        List.take_of_length_le (Nat.le_of_not_le h)]
  have hgd : fl.getD (min fl.length i) false = fl.getD i false := by
    by_cases h : i < fl.length
    · rw [Nat.min_eq_right (Nat.le_of_lt h)]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt h), List.getD_eq_default _ _ le_rfl,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  simp only [htk, hgd]

theorem computableInPolyTime_partitionEdgesCert :
    ComputableInPolyTime (fun p : RotationCertificate × List Bool => partitionEdgesCert p.1 p.2)
      (encPair encRotationCertificate (encList encBool)) encRotationCertificate := by
  let encIn := encPair encRotationCertificate (encList encBool)
  have hC : ComputableInPolyTime (fun p : RotationCertificate × List Bool => p.1.successor)
      encIn (encList encNat) :=
    computableInPolyTime_successor.comp (ComputableInPolyTime.fst _ _)
  have hFl : ComputableInPolyTime (fun p : RotationCertificate × List Bool => p.2)
      encIn (encList encBool) := by fun_prop
  have h2m : ComputableInPolyTime (fun p : RotationCertificate × List Bool => 2 * p.2.length)
      encIn encUnary := by
    have hL := (ComputableInPolyTime.length encBool).comp hFl
    convert ComputableInPolyTime.unary_add.comp (hL.prod hL) using 1
    funext p; simp only [Function.comp_apply]; omega
  have hDarts := ComputableInPolyTime.range.comp h2m
  have hOldOrd := computableInPolyTime_partitionOldOrder.comp hFl
  have hMap := ComputableInPolyTime.mapWithInput
    (list := fun p : RotationCertificate × List Bool => List.range (2 * p.2.length))
    (f := fun (p : RotationCertificate × List Bool) (d' : ℕ) =>
      let oldD := 2 * (partitionOldOrder p.2).getD (d' / 2) 0 + (d' % 2)
      let nextD := p.1.successor.getD oldD 0
      2 * partitionNewPos p.2 (nextD / 2) + (nextD % 2))
    hDarts (by
      let encQ := encPair encIn encUnary
      have hP : ComputableInPolyTime (fun q : (RotationCertificate × List Bool) × ℕ => q.1)
          encQ encIn := ComputableInPolyTime.fst _ _
      have hD : ComputableInPolyTime (fun q : (RotationCertificate × List Bool) × ℕ => q.2)
          encQ encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hDiv := computableInPolyTime_binary_div2.comp hD
      have hMod := computableInPolyTime_binary_mod2.comp hD
      have hOldE := listGetD_binary_encList 0 (hOldOrd.comp hP) hDiv
      have hOldD := ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hOldE)).prod
          hMod)
      have hNextD := listGetD_binary_encList 0 (hC.comp hP) hOldD
      have hNDiv := computableInPolyTime_binary_div2.comp hNextD
      have hNMod := computableInPolyTime_binary_mod2.comp hNextD
      have hNewE := computableInPolyTime_partitionNewPos.comp ((hFl.comp hP).prod hNDiv)
      exact ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hNewE)).prod
          hNMod))
  exact encRotationCertificate_mk_polyTime hMap

/-! ### Single-Pin Unary Attachment Surgery -/

/-- Attach one copy of unary gadget `U` at fresh vertex offset `off` onto an existing degree-1
pendant vertex `p` of `H`, identifying `U.port` with `p`. -/
@[expose] def attachOneUnaryPinGraph (H : Graph) (p : ℕ) (U : RawUnaryGadget) (off : ℕ) : Graph :=
  let nU := U.graph.vertices.length
  let remap (u : ℕ) : ℕ := if u = U.port then p else off + u
  { vertices := H.vertices ++
      ((List.range nU).filter fun u => decide (u ≠ U.port)).map fun u => off + u
    edges := H.edges ++ U.graph.edges.map fun e => (remap e.1, remap e.2) }

@[simp] theorem attachOneUnaryPinGraph_vertices (H : Graph) (p : ℕ) (U : RawUnaryGadget)
    (off : ℕ) :
    (attachOneUnaryPinGraph H p U off).vertices =
      H.vertices ++
        ((List.range U.graph.vertices.length).filter fun u => decide (u ≠ U.port)).map
          fun u => off + u := rfl

@[simp] theorem attachOneUnaryPinGraph_edges (H : Graph) (p : ℕ) (U : RawUnaryGadget) (off : ℕ) :
    (attachOneUnaryPinGraph H p U off).edges =
      H.edges ++ U.graph.edges.map fun e =>
        (if e.1 = U.port then p else off + e.1, if e.2 = U.port then p else off + e.2) := rfl

/-- Rotation certificate update for `attachOneUnaryPinGraph` merging dart `dP` (at `p`) with
`U.portDartIdx`. -/
@[expose] def attachOneUnaryPinCert (mH : ℕ) (cH : RotationCertificate) (dP : ℕ)
    (U : RawUnaryGadget) : RotationCertificate :=
  certSwap (appendDisjointCert mH cH U.cert) dP (2 * mH + U.portDartIdx)

theorem attachOneUnaryPinCert_eq_certSwap (mH : ℕ) (cH : RotationCertificate) (dP : ℕ)
    (U : RawUnaryGadget) :
    attachOneUnaryPinCert mH cH dP U =
      certSwap (appendDisjointCert mH cH U.cert) dP (2 * mH + U.portDartIdx) := rfl

theorem verifyGenusZero_attachOneUnaryPin {H : Graph} {cH : RotationCertificate}
    {p dP off : ℕ} {U : RawUnaryGadget}
    (hH_decl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hp : p ∈ H.vertices)
    (hoff : ∀ v ∈ H.vertices, v < off)
    (hdP : dP < 2 * H.edges.length)
    (hdPV : dartIdxVertex H dP = p)
    (hcH : verifyGenusZero H cH = true)
    (hU : IsValidUnaryGadget U) :
    verifyGenusZero (attachOneUnaryPinGraph H p U off)
      (attachOneUnaryPinCert H.edges.length cH dP U) = true := by
  obtain ⟨hUV, hUport, hUend, _, _, hUdart, hUdartV, hUgen⟩ := hU
  set mH := H.edges.length
  set nU := U.graph.vertices.length
  have hU_decl : ∀ v ∈ U.graph.incidenceVertices, v ∈ U.graph.vertices := by
    rw [endpointsDeclared_iff]; intro e he; rw [hUV]
    exact ⟨List.mem_range.mpr (hUend e he).1, List.mem_range.mpr (hUend e he).2⟩
  let Ush := shiftGraph off U.graph
  have hUsh_decl : ∀ v ∈ Ush.incidenceVertices, v ∈ Ush.vertices :=
    endpoints_declared_relabel U.graph (fun v => off + v) hU_decl
  have hUsh_gen : verifyGenusZero Ush U.cert = true :=
    verifyGenusZero_shiftGraph off hU_decl hUgen
  have hdisj : ∀ v ∈ H.vertices, ∀ w ∈ Ush.vertices, v ≠ w := by
    intro v hv w hw
    have hv' := hoff v hv
    obtain ⟨w0, _, rfl⟩ := List.mem_map.mp hw
    change v ≠ off + w0; omega
  let H1 := appendDisjointGraph H Ush
  let c1 := appendDisjointCert mH cH U.cert
  have hH1_decl : ∀ v ∈ H1.incidenceVertices, v ∈ H1.vertices :=
    endpointsDeclared_appendDisjointGraph hH_decl hUsh_decl
  have hH1_gen : verifyGenusZero H1 c1 = true :=
    verifyGenusZero_appendDisjoint hH_decl hUsh_decl hdisj hcH hUsh_gen
  have hmH1 : H1.edges.length = mH + U.graph.edges.length := by
    simp [H1, Ush, shiftGraph_edges, mH]
  let d1 : Dart H1 := (Dart.indexEquiv H1).symm ⟨dP, by rw [hmH1]; omega⟩
  let d2 : Dart H1 := (Dart.indexEquiv H1).symm ⟨2 * mH + U.portDartIdx, by rw [hmH1]; omega⟩
  have hd1_idx : d1.index = dP := congrArg Fin.val ((Dart.indexEquiv H1).apply_symm_apply _)
  have hd2_idx : d2.index = 2 * mH + U.portDartIdx :=
    congrArg Fin.val ((Dart.indexEquiv H1).apply_symm_apply _)
  have hd1_v : d1.vertex = p := by
    rw [← dartIdxVertex_eq_dart_vertex d1, hd1_idx, dartIdxVertex_eq_ite]
    rw [dartIdxVertex_eq_ite] at hdPV
    have hlt : dP / 2 < H.edges.length := by omega
    have hge : H1.edges[dP / 2]'(by rw [hmH1]; omega) = H.edges[dP / 2] :=
      List.getElem_append_left hlt
    rw [List.getD_eq_getElem _ _ (by rw [hmH1]; omega), hge, ← List.getD_eq_getElem _ _ hlt]
    exact hdPV
  have hd2_v : d2.vertex = off + U.port := by
    rw [← dartIdxVertex_eq_dart_vertex d2, hd2_idx, dartIdxVertex_eq_ite]
    rw [dartIdxVertex_eq_ite] at hUdartV
    have hdiv : (2 * mH + U.portDartIdx) / 2 = mH + U.portDartIdx / 2 := by omega
    have hmod : (2 * mH + U.portDartIdx) % 2 = U.portDartIdx % 2 := by omega
    have hltU : U.portDartIdx / 2 < U.graph.edges.length := by omega
    have hmH1' : (H.edges ++ Ush.edges).length = mH + U.graph.edges.length := hmH1
    have hge : H1.edges[mH + U.portDartIdx / 2]'(by rw [hmH1]; omega) =
        Ush.edges[U.portDartIdx / 2]'(by simpa [Ush, shiftGraph_edges] using hltU) := by
      change (H.edges ++ Ush.edges)[mH + U.portDartIdx / 2]'(by rw [hmH1']; omega) = _
      rw [List.getElem_append_right (by omega)]
      simp [mH]
    rw [hdiv, hmod, List.getD_eq_getElem _ _ (by rw [hmH1]; omega), hge]
    simp only [Ush, shiftGraph_edges, List.getElem_map]
    rw [List.getD_eq_getElem _ _ hltU] at hUdartV
    by_cases hpar : U.portDartIdx % 2 = 0
    · simp only [hpar, ↓reduceIte] at hUdartV ⊢; rw [hUdartV]
    · simp only [hpar, ↓reduceIte] at hUdartV ⊢; rw [hUdartV]
  have hne : d1.vertex ≠ d2.vertex := by
    rw [hd1_v, hd2_v]; have := hoff p hp; omega
  have hnc : ¬ SameComponent H1 d1.vertex d2.vertex := by
    rw [hd1_v, hd2_v]
    refine not_sameComponent_appendDisjoint hH_decl hUsh_decl hdisj hp ?_
    simp only [Ush, shiftGraph_vertices, hUV, List.mem_map, List.mem_range]
    exact ⟨U.port, hUport, rfl⟩
  have hMerge_gen : verifyGenusZero (mergeGraph d1 d2)
      (attachOneUnaryPinCert mH cH dP U) = true := by
    have h := verifyGenusZero_mergeVertices hH1_decl hH1_gen d1 d2 hne hnc
    rwa [hd1_idx, hd2_idx] at h
  have hMerge_decl :=
    endpoints_declared_relabel H1 (Function.update id d2.vertex d1.vertex) hH1_decl
  have hEdgesEq : (mergeGraph d1 d2).edges = (attachOneUnaryPinGraph H p U off).edges := by
    change H1.edges.map (fun e =>
      (Function.update id d2.vertex d1.vertex e.1,
       Function.update id d2.vertex d1.vertex e.2)) = _
    rw [hd1_v, hd2_v]
    simp only [H1, appendDisjointGraph_edges, Ush, shiftGraph_edges, List.map_append, List.map_map,
      Function.comp_def, attachOneUnaryPinGraph]
    congr 1
    · conv_rhs => rw [← List.map_id H.edges]
      refine List.map_congr_left fun e he => ?_
      have h1 := hoff e.1 ((endpointsDeclared_iff H).mp hH_decl e he).1
      have h2 := hoff e.2 ((endpointsDeclared_iff H).mp hH_decl e he).2
      refine Prod.ext ?_ ?_ <;> (dsimp only; rw [Function.update_of_ne (by omega)]; rfl)
    · refine List.map_congr_left fun e _ => ?_
      refine Prod.ext ?_ ?_
      · dsimp only
        by_cases h : e.1 = U.port
        · rw [h]; simp
        · rw [Function.update_of_ne (by omega)]; simp [h]
      · dsimp only
        by_cases h : e.2 = U.port
        · rw [h]; simp
        · rw [Function.update_of_ne (by omega)]; simp [h]
  have hFin_decl : ∀ v ∈ (attachOneUnaryPinGraph H p U off).incidenceVertices,
      v ∈ (attachOneUnaryPinGraph H p U off).vertices := by
    rw [endpointsDeclared_iff]
    intro e he
    simp only [attachOneUnaryPinGraph] at he ⊢
    rcases List.mem_append.mp he with he | he
    · exact ⟨List.mem_append_left _ ((endpointsDeclared_iff H).mp hH_decl e he).1,
        List.mem_append_left _ ((endpointsDeclared_iff H).mp hH_decl e he).2⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have hpt : ∀ u < nU,
          (if u = U.port then p else off + u) ∈ H.vertices ++
            ((List.range nU).filter fun u => decide (u ≠ U.port)).map fun u => off + u := by
        intro u hu
        by_cases h : u = U.port
        · rw [ite_eq_left h]; exact List.mem_append_left _ hp
        · rw [ite_eq_right h]
          exact List.mem_append_right _ (List.mem_map.mpr
            ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true h⟩, rfl⟩)
      exact ⟨hpt e0.1 (hUend e0 he0).1, hpt e0.2 (hUend e0 he0).2⟩
  exact verifyGenusZero_of_edges_eq hEdgesEq hMerge_decl hFin_decl hMerge_gen

end Papers.arxiv_1001_0464
