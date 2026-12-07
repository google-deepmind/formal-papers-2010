module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.GadgetsSubst

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Holant Evaluation and Polynomial-Time Compilation for `substUnaryTag`

Proves:
* `hol3LabeledRaw_substUnaryTag`: exact Holant factorization for unary-tag substitution.
* `hol3LabeledRaw_poly_unaryTag`: homogeneous polynomial expansion in a single unary tag.
* `computableInPolyTime_substUnaryTag{,Cert,Plane}`: polynomial-time compilation of unary-tag
  substitution and its planar rotation-certificate transform.
* `substUnaryTag_toReg3` and `substUnaryTagPlane_toPlaneReg3`: specialization to plain 3-regular
  and planar 3-regular graphs when all edges carry tag `0` and all pins carry `targetTag`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped BigOperators

/-! ### Exact Holant Formula & Polynomial Expansion -/

private theorem exists_substUnaryTag_splitA {G : LabeledReg3Grid} (targetTag : ℕ)
    {U : RawUnaryGadget} (hG : IsValidLabeledReg3Grid G) (hU : IsValidUnaryGadget U) :
    let G' := substUnaryTag G targetTag U
    let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
    let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
    let nU := U.graph.vertices.length
    let remap (k j u : ℕ) : ℕ := if u = U.port then pinVert G k else base + j * nU + u
    ∃ splitA : (Fin G.graph.vertices.length → Bool) × (Fin repIdx.length → (Fin nU → Bool)) ≃
        (Fin G'.graph.vertices.length → Bool),
      (∀ σG σU v, v ∈ G.graph.vertices →
        assignAt G'.graph (splitA (σG, σU)) v = assignAt G.graph σG v) ∧
      (∀ σG σU (j : Fin repIdx.length) (u : Fin nU),
        assignAt G'.graph (splitA (σG, σU)) (remap repIdx[j.val].2 j.val u.val) = σU j u) := by
  have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU
  obtain ⟨hGnod, _, _, _, _⟩ := hG
  have ⟨_, hUport, _, _, _, _, _, _⟩ := hU
  let G' := substUnaryTag G targetTag U
  let maxV := G.graph.vertices.foldl max 0
  let L := G.unaryPins.length
  let base := maxV + 1 + L
  let nU := U.graph.vertices.length
  let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
  let remap (k j u : ℕ) : ℕ := if u = U.port then pinVert G k else base + j * nU + u
  have hGvert_le : ∀ v ∈ G.graph.vertices, v ≤ maxV := (le_foldl_max G.graph.vertices 0).2
  have hrep_lt : ∀ pk ∈ repIdx, pk.2 < L ∧ pk.1 ∈ G.unaryPins := by
    intro pk hpk
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hpk).1
    simp only [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hidx, List.getElem_mem hidx⟩
  have hrep_pw : repIdx.Pairwise fun a b => a.2 < b.2 := (pairwise_zipIdx G.unaryPins).filter _
  let eVert : Fin G.graph.vertices.length ⊕ (Fin repIdx.length × Fin nU) ≃
      Fin G'.graph.vertices.length := by
    let toV : Fin G.graph.vertices.length ⊕ (Fin repIdx.length × Fin nU) → ℕ
      | .inl i => G.graph.vertices[i.val]
      | .inr (j, u) => remap repIdx[j.val].2 j.val u.val
    have htoV_mem : ∀ x, toV x ∈ G'.graph.vertices := by
      intro x
      cases x with
      | inl i => exact List.mem_append_left _ (List.getElem_mem i.isLt)
      | inr ju =>
          obtain ⟨j, u⟩ := ju
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(repIdx[j.val], j.val), ?_, ?_⟩)
          · rw [List.mem_iff_getElem]; exact ⟨j.val, by simp [repIdx], by simp [repIdx]⟩
          · dsimp only [toV, remap]
            by_cases h : u.val = U.port
            · rw [ite_eq_left h]; exact List.mem_cons_self ..
            · rw [ite_eq_right h]
              exact List.mem_cons_of_mem _ (List.mem_map.mpr
                ⟨u.val, List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt, decide_eq_true h⟩, rfl⟩)
    have htoV_inj : Function.Injective toV := by
      intro x y hxy
      cases x with
      | inl i1 =>
          cases y with
          | inl i2 => exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hGnod).mp hxy))
          | inr ju2 =>
              have h1 := hGvert_le _ (List.getElem_mem i1.isLt)
              dsimp only [toV, remap] at hxy
              split_ifs at hxy <;> [rw [pinVert_eq_add] at hxy; skip] <;> omega
      | inr ju1 =>
          cases y with
          | inl i2 =>
              have h2 := hGvert_le _ (List.getElem_mem i2.isLt)
              dsimp only [toV, remap] at hxy
              split_ifs at hxy <;> [rw [pinVert_eq_add] at hxy; skip] <;> omega
          | inr ju2 =>
              obtain ⟨j1, u1⟩ := ju1; obtain ⟨j2, u2⟩ := ju2
              have hj1L := (hrep_lt _ (List.getElem_mem j1.isLt)).1
              have hj2L := (hrep_lt _ (List.getElem_mem j2.isLt)).1
              dsimp only [toV, remap] at hxy
              by_cases hu1 : u1.val = U.port <;> by_cases hu2 : u2.val = U.port
              · simp only [hu1, hu2, ↓reduceIte] at hxy
                have hpk := pinVert_injective G hxy
                have hjEq : j1 = j2 := by
                  by_contra hne
                  rw [List.pairwise_iff_getElem] at hrep_pw
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                  · have := hrep_pw j1.val j2.val j1.isLt j2.isLt hlt; omega
                  · have := hrep_pw j2.val j1.val j2.isLt j1.isLt hgt; omega
                exact congrArg Sum.inr (Prod.ext hjEq (Fin.ext (hu1.trans hu2.symm)))
              · simp only [hu1, hu2, ↓reduceIte, pinVert_eq_add] at hxy; omega
              · simp only [hu1, hu2, ↓reduceIte, pinVert_eq_add] at hxy; omega
              · simp only [hu1, hu2, ↓reduceIte] at hxy
                have hjEq : j1 = j2 := by
                  by_contra hne
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                  · have : (j1.val + 1) * nU ≤ j2.val * nU := Nat.mul_le_mul_right nU (by omega)
                    have : (j1.val + 1) * nU = j1.val * nU + nU := by ring
                    omega
                  · have : (j2.val + 1) * nU ≤ j1.val * nU := Nat.mul_le_mul_right nU (by omega)
                    have : (j2.val + 1) * nU = j2.val * nU + nU := by ring
                    omega
                subst hjEq
                exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (Nat.add_left_cancel hxy)))
    have htoV_surj : ∀ v ∈ G'.graph.vertices, ∃ x, toV x = v := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact ⟨.inl ⟨i, hi⟩, rfl⟩
      · obtain ⟨pkj, hpkj, hvb⟩ := List.mem_flatMap.mp hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpkj
        have hj' : j < repIdx.length := by simpa using hj
        simp only [List.getElem_zipIdx, Nat.zero_add] at hvb
        rcases List.mem_cons.mp hvb with rfl | hvb
        · exact ⟨.inr (⟨j, hj'⟩, ⟨U.port, hUport⟩), by simp [toV, remap, repIdx]⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvb
          have huLt := List.mem_range.mp (List.mem_filter.mp hu).1
          have huNe : u ≠ U.port := of_decide_eq_true (List.mem_filter.mp hu).2
          exact ⟨.inr (⟨j, hj'⟩, ⟨u, huLt⟩), by simp [toV, remap, repIdx, huNe, base, maxV, L, nU]⟩
    let toF : Fin G.graph.vertices.length ⊕ (Fin repIdx.length × Fin nU) →
        Fin G'.graph.vertices.length :=
      fun x => ⟨G'.graph.vertices.idxOf (toV x), List.idxOf_lt_length_iff.mpr (htoV_mem x)⟩
    have htoF_inj : Function.Injective toF := fun x y hxy => by
      have hval : G'.graph.vertices.idxOf (toV x) = G'.graph.vertices.idxOf (toV y) :=
        congrArg Fin.val hxy
      have h1 : G'.graph.vertices[G'.graph.vertices.idxOf (toV x)]'(List.idxOf_lt_length_iff.mpr
          (htoV_mem x)) =
          G'.graph.vertices[G'.graph.vertices.idxOf (toV y)]'(List.idxOf_lt_length_iff.mpr
            (htoV_mem y)) := by
        simp only [hval]
      rw [List.getElem_idxOf, List.getElem_idxOf] at h1
      exact htoV_inj h1
    have htoF_surj : Function.Surjective toF := fun idx => by
      obtain ⟨x, hx⟩ := htoV_surj G'.graph.vertices[idx.val] (List.getElem_mem idx.isLt)
      refine ⟨x, Fin.ext ?_⟩
      change G'.graph.vertices.idxOf (toV x) = idx.val
      rw [hx]
      exact List.Nodup.idxOf_getElem hG'.1 idx.val idx.isLt
    exact Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  let splitA : (Fin G.graph.vertices.length → Bool) × (Fin repIdx.length → (Fin nU → Bool)) ≃
      (Fin G'.graph.vertices.length → Bool) :=
    ((Equiv.refl _).prodCongr (Equiv.curry (Fin repIdx.length) (Fin nU) Bool).symm).trans <|
      (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans
        (Equiv.arrowCongr eVert (Equiv.refl Bool))
  refine ⟨splitA, fun σG σU v hv => ?_, fun σG σU j u => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    change assignAt G'.graph (splitA (σG, σU)) G.graph.vertices[i] =
      assignAt G.graph σG G.graph.vertices[i]
    rw [assignAt_getElem G.graph hGnod σG ⟨i, hi⟩]
    have hget : G'.graph.vertices[(eVert (.inl ⟨i, hi⟩)).val] = G.graph.vertices[i] := by
      change G'.graph.vertices[G'.graph.vertices.idxOf G.graph.vertices[i]]'(by
        exact List.idxOf_lt_length_iff.mpr (List.mem_append_left _ (List.getElem_mem hi))) = _
      exact List.getElem_idxOf _
    rw [← hget, assignAt_getElem G'.graph hG'.1]
    simp [splitA]
  · change assignAt G'.graph (splitA (σG, σU)) (remap repIdx[j.val].2 j.val u.val) = σU j u
    have hget : G'.graph.vertices[(eVert (.inr (j, u))).val] =
        remap repIdx[j.val].2 j.val u.val := by
      exact List.getElem_idxOf _
    rw [← hget, assignAt_getElem G'.graph hG'.1]
    simp [splitA]

theorem hol3LabeledRaw_substUnaryTag (a b : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (h0 : binSigs 0 = edgeSig a b)
    {G : LabeledReg3Grid} (targetTag : ℕ) {U : RawUnaryGadget}
    (hG : IsValidLabeledReg3Grid G) (hU : IsValidUnaryGadget U) :
    hol3LabeledRaw binSigs unarySigs (substUnaryTag G targetTag U) =
      hol3LabeledRaw binSigs
        (Function.update unarySigs targetTag (unaryDanglingSig a b U)) G := by
  have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU
  obtain ⟨splitA, hAssignG, hAssignU⟩ := exists_substUnaryTag_splitA targetTag hG hU
  obtain ⟨_, hGelen, hGend, hGpin, _⟩ := hG
  have ⟨hUV, hUport, hUend, _, _, _, _, _⟩ := hU
  let G' := substUnaryTag G targetTag U
  let maxV := G.graph.vertices.foldl max 0
  let L := G.unaryPins.length
  let base := maxV + 1 + L
  let nU := U.graph.vertices.length
  let mU := U.graph.edges.length
  let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
  let remap (k j u : ℕ) : ℕ := if u = U.port then pinVert G k else base + j * nU + u
  have hrep_lt : ∀ pk ∈ repIdx, pk.2 < L ∧ pk.1 ∈ G.unaryPins := by
    intro pk hpk
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hpk).1
    simp only [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hidx, List.getElem_mem hidx⟩
  have hprodList : ∀ {α : Type} (l : List α) (f : α → ℂ),
      (∏ e : Fin l.length, f l[e.val]) = (l.map f).prod := fun l f => by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
  rw [hol3LabeledRaw_eq_sum, hol3LabeledRaw_eq_sum]
  rw [← Equiv.sum_comp splitA, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σG _ => ?_
  -- Factor the inner sum over σU : Fin r → (Fin nU → Bool)
  have hInnerTerm : ∀ σU : Fin repIdx.length → (Fin nU → Bool),
      (∏ e : Fin G'.graph.edges.length,
        let f := binSigs (G'.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2)
          (assignAt G'.graph (splitA (σG, σU)) G'.graph.edges[e.val].1)
          (assignAt G'.graph (splitA (σG, σU)) G'.graph.edges[e.val].2)) *
      (∏ k : Fin G'.unaryPins.length,
        let u := unarySigs G'.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G'.graph (splitA (σG, σU)) G'.unaryPins[k.val].1)) =
      ((∏ e : Fin G.graph.edges.length,
        let f := binSigs (G.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2)
          (assignAt G.graph σG G.graph.edges[e.val].1)
          (assignAt G.graph σG G.graph.edges[e.val].2)) *
      (∏ k : Fin G'.unaryPins.length,
        let u := unarySigs G'.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G.graph σG G'.unaryPins[k.val].1))) *
      (∏ j : Fin repIdx.length,
        edgeWeight a 1 b (assignAt G.graph σG repIdx[j.val].1.1) (σU j ⟨U.port, hUport⟩) *
          ∏ e : Fin U.graph.edges.length,
            edgeWeight a 1 b (assignAt U.graph (σU j) U.graph.edges[e.val].1)
              (assignAt U.graph (σU j) U.graph.edges[e.val].2)) := by
    intro σU
    have hKeepEq : (∏ k : Fin G'.unaryPins.length,
        let u := unarySigs G'.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G'.graph (splitA (σG, σU)) G'.unaryPins[k.val].1)) =
        ∏ k : Fin G'.unaryPins.length,
          let u := unarySigs G'.unaryPins[k.val].2
          unaryWeight (u 0) (u 1) (assignAt G.graph σG G'.unaryPins[k.val].1) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hAssignG σG σU _ (hGpin _ (List.mem_filter.mp (List.getElem_mem k.isLt)).1)]
    have hEdgeZip : (∏ e : Fin G'.graph.edges.length,
        let f := binSigs (G'.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2)
          (assignAt G'.graph (splitA (σG, σU)) G'.graph.edges[e.val].1)
          (assignAt G'.graph (splitA (σG, σU)) G'.graph.edges[e.val].2)) =
        (∏ e : Fin G.graph.edges.length,
          let f := binSigs (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt G.graph σG G.graph.edges[e.val].1)
            (assignAt G.graph σG G.graph.edges[e.val].2)) *
        (∏ j : Fin repIdx.length,
          edgeWeight a 1 b (assignAt G.graph σG repIdx[j.val].1.1) (σU j ⟨U.port, hUport⟩)) *
        (∏ j : Fin repIdx.length,
          ∏ e : Fin U.graph.edges.length,
            edgeWeight a 1 b (assignAt U.graph (σU j) U.graph.edges[e.val].1)
              (assignAt U.graph (σU j) U.graph.edges[e.val].2)) := by
      have hG'elen : G'.edgeLabels.length = G'.graph.edges.length := hG'.2.1
      have hzipEq :
          (∏ e : Fin G'.graph.edges.length,
            let f := binSigs (G'.edgeLabels.getD e.val 0)
            edgeWeight (f 0) (f 1) (f 2)
              (assignAt G'.graph (splitA (σG, σU)) G'.graph.edges[e.val].1)
              (assignAt G'.graph (splitA (σG, σU)) G'.graph.edges[e.val].2)) =
          ((G'.graph.edges.zip G'.edgeLabels).map fun el =>
            let f := binSigs el.2
            edgeWeight (f 0) (f 1) (f 2)
              (assignAt G'.graph (splitA (σG, σU)) el.1.1)
              (assignAt G'.graph (splitA (σG, σU)) el.1.2)).prod := by
        rw [← List.prod_ofFn]; congr 1
        apply List.ext_getElem
        · simp [hG'elen]
        · intro i hi _
          have hi' : i < G'.graph.edges.length := by simpa using hi
          simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip,
            List.getD_eq_getElem _ _ (by rw [hG'elen]; exact hi')]
      rw [hzipEq]
      have hrepApp : List.replicate (repIdx.length + repIdx.length * mU) 0 =
          List.replicate repIdx.length 0 ++ List.replicate (repIdx.length * mU) 0 := by
        rw [List.replicate_add]
      have hcopyLen : (repIdx.zipIdx.flatMap fun pkj =>
          U.graph.edges.map fun e => (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2)).length =
          repIdx.length * mU := by
        rw [List.length_flatMap]
        have hcon : (repIdx.zipIdx.map fun x =>
            (U.graph.edges.map fun e => (remap x.1.2 x.2 e.1, remap x.1.2 x.2 e.2)).length) =
            List.replicate repIdx.length mU := by
          apply List.ext_getElem <;> simp [mU]
        simpa [Function.comp_def] using congrArg List.sum hcon
      have hG'zip : G'.graph.edges.zip G'.edgeLabels =
          G.graph.edges.zip G.edgeLabels ++
            (repIdx.map fun pk => (pk.1.1, pinVert G pk.2)).zip (List.replicate repIdx.length 0) ++
            (repIdx.zipIdx.flatMap fun pkj =>
              U.graph.edges.map fun e =>
                (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2)).zip
              (List.replicate (repIdx.length * mU) 0) := by
        dsimp only [G']
        rw [substUnaryTag_graph_edges, substUnaryTag_edgeLabels]
        dsimp only
        rw [show List.replicate (repIdx.length + repIdx.length * U.graph.edges.length) 0 = _ from
              hrepApp,
          ← List.append_assoc, List.zip_append (by simp [hGelen, repIdx]),
          List.zip_append (by simp [hGelen])]
      rw [hG'zip, List.map_append, List.map_append, List.prod_append, List.prod_append]
      congr 1
      · congr 1
        · rw [← List.prod_ofFn]; congr 1
          apply List.ext_getElem
          · simp [hGelen]
          · intro i hi _
            have hi' : i < G.graph.edges.length := by simpa [hGelen] using hi
            simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
              List.getD_eq_getElem _ _ (by rw [hGelen]; exact hi')]
            have he := hGend _ (List.getElem_mem hi')
            rw [hAssignG σG σU _ he.1, hAssignG σG σU _ he.2]
        · rw [← List.prod_ofFn]; congr 1
          apply List.ext_getElem
          · simp
          · intro i hi _
            have hi' : i < repIdx.length := by simpa using hi
            simp only [List.getElem_map, List.getElem_zip, List.getElem_replicate,
              List.getElem_ofFn, h0, edgeSig_zero, edgeSig_one, edgeSig_two]
            rw [hAssignG σG σU _ (hGpin _ (hrep_lt _ (List.getElem_mem hi')).2)]
            have hrp : pinVert G repIdx[i].2 = remap repIdx[i].2 i U.port := by simp [remap]
            rw [hrp]
            exact congrArg (edgeWeight a 1 b _) (hAssignU σG σU ⟨i, hi'⟩ ⟨U.port, hUport⟩)
      · have hrep0 : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
            ((l.zip (List.replicate l.length 0)).map fun el =>
              let s := binSigs el.2
              edgeWeight (s 0) (s 1) (s 2)
                (assignAt G'.graph (splitA (σG, σU)) el.1.1)
                (assignAt G'.graph (splitA (σG, σU)) el.1.2)).prod =
            (l.map fun e => edgeWeight a 1 b
              (assignAt G'.graph (splitA (σG, σU)) e.1)
              (assignAt G'.graph (splitA (σG, σU)) e.2)).prod := fun l _ => by
          congr 1; apply List.ext_getElem
          · simp
          · intro i hi _
            have hi' : i < l.length := by simpa using hi
            simp [h0]
        have hprod_flatMap : ∀ {α : Type} (l : List α) (f : α → List ℂ),
            (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := fun l f => by
          induction l with
          | nil => simp
          | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]
        rw [← hcopyLen, hrep0 _ (fun _ => 0), List.map_flatMap, hprod_flatMap, ← List.prod_ofFn]
        congr 1
        apply List.ext_getElem
        · simp
        · intro j hj _
          have hj' : j < repIdx.length := by simpa using hj
          simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
            List.getElem_ofFn, List.map_map]
          rw [hprodList U.graph.edges (fun e =>
            edgeWeight a 1 b (assignAt U.graph (σU ⟨j, hj'⟩) e.1)
              (assignAt U.graph (σU ⟨j, hj'⟩) e.2))]
          congr 1
          refine List.map_congr_left fun e he => ?_
          have h1 := (hUend e he).1; have h2 := (hUend e he).2
          simp only [Function.comp_apply]
          rw [hAssignU σG σU ⟨j, hj'⟩ ⟨e.1, h1⟩, hAssignU σG σU ⟨j, hj'⟩ ⟨e.2, h2⟩,
            assignAt_range U.graph hUV (σU ⟨j, hj'⟩) h1,
            assignAt_range U.graph hUV (σU ⟨j, hj'⟩) h2]
    rw [hKeepEq, hEdgeZip, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun σU _ => hInnerTerm σU, ← Finset.mul_sum]
  let wFactor (j : Fin repIdx.length) (τ : Fin nU → Bool) : ℂ :=
    edgeWeight a 1 b (assignAt G.graph σG repIdx[j.val].1.1) (τ ⟨U.port, hUport⟩) *
      ∏ e : Fin U.graph.edges.length,
        edgeWeight a 1 b (assignAt U.graph τ U.graph.edges[e.val].1)
          (assignAt U.graph τ U.graph.edges[e.val].2)
  have hps : (∑ σU : Fin repIdx.length → Fin nU → Bool, ∏ j : Fin repIdx.length, wFactor j (σU j)) =
      ∏ j : Fin repIdx.length, ∑ τ : Fin nU → Bool, wFactor j τ :=
    (Fintype.prod_sum wFactor).symm
  rw [show (∑ σU : Fin repIdx.length → Fin nU → Bool,
      ∏ j : Fin repIdx.length,
        edgeWeight a 1 b (assignAt G.graph σG repIdx[j.val].1.1) (σU j ⟨U.port, hUport⟩) *
          ∏ e : Fin U.graph.edges.length,
            edgeWeight a 1 b (assignAt U.graph (σU j) U.graph.edges[e.val].1)
              (assignAt U.graph (σU j) U.graph.edges[e.val].2)) =
      ∏ j : Fin repIdx.length, ∑ τ : Fin nU → Bool, wFactor j τ from hps]
  dsimp only [wFactor]
  -- Each factor equals unaryDanglingSig a b U (if σG v then 1 else 0)
  have hFactor : ∀ j : Fin repIdx.length,
      (∑ τ : Fin nU → Bool,
        edgeWeight a 1 b (assignAt G.graph σG repIdx[j.val].1.1) (τ ⟨U.port, hUport⟩) *
          ∏ e : Fin U.graph.edges.length,
            edgeWeight a 1 b (assignAt U.graph τ U.graph.edges[e.val].1)
              (assignAt U.graph τ U.graph.edges[e.val].2)) =
      unaryWeight (unaryDanglingSig a b U 0) (unaryDanglingSig a b U 1)
        (assignAt G.graph σG repIdx[j.val].1.1) := fun j => by
    rw [← unaryDanglingSig_apply a b U hU (assignAt G.graph σG repIdx[j.val].1.1)]
    cases assignAt G.graph σG repIdx[j.val].1.1 <;> rfl
  simp_rw [hFactor]
  -- Combine keepPins and repIdx back into G.unaryPins
  rw [mul_assoc]
  congr 1
  rw [hprodList G'.unaryPins (fun p =>
        unaryWeight (unarySigs p.2 0) (unarySigs p.2 1) (assignAt G.graph σG p.1)),
      hprodList repIdx (fun pk =>
        unaryWeight (unaryDanglingSig a b U 0) (unaryDanglingSig a b U 1)
          (assignAt G.graph σG pk.1.1)),
      hprodList G.unaryPins (fun p =>
        let u := Function.update unarySigs targetTag (unaryDanglingSig a b U) p.2
        unaryWeight (u 0) (u 1) (assignAt G.graph σG p.1))]
  have hrepMap : (repIdx.map fun pk =>
      unaryWeight (unaryDanglingSig a b U 0) (unaryDanglingSig a b U 1)
        (assignAt G.graph σG pk.1.1)) =
      ((G.unaryPins.filter fun p => decide (p.2 = targetTag)).map fun p =>
        let u := Function.update unarySigs targetTag (unaryDanglingSig a b U) p.2
        unaryWeight (u 0) (u 1) (assignAt G.graph σG p.1)) := by
    have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
        ((l.zipIdx off).filter fun pk => decide (pk.1.2 = targetTag)).map
          (fun pk => unaryWeight (unaryDanglingSig a b U 0) (unaryDanglingSig a b U 1)
            (assignAt G.graph σG pk.1.1)) =
        (l.filter fun p => decide (p.2 = targetTag)).map fun p =>
          let u := Function.update unarySigs targetTag (unaryDanglingSig a b U) p.2
          unaryWeight (u 0) (u 1) (assignAt G.graph σG p.1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p l ih =>
          intro off
          simp only [List.zipIdx_cons, List.filter_cons]
          by_cases ht : p.2 = targetTag
          · simp [ht, ih]
          · simp [ht, ih]
    exact hgen G.unaryPins 0
  have hkeepMap : (G'.unaryPins.map fun p =>
      let u := unarySigs p.2
      unaryWeight (u 0) (u 1) (assignAt G.graph σG p.1)) =
      ((G.unaryPins.filter fun p => decide (p.2 ≠ targetTag)).map fun p =>
        let u := Function.update unarySigs targetTag (unaryDanglingSig a b U) p.2
        unaryWeight (u 0) (u 1) (assignAt G.graph σG p.1)) := by
    refine List.map_congr_left fun p hp => ?_
    have hne : p.2 ≠ targetTag := of_decide_eq_true (List.mem_filter.mp hp).2
    simp [Function.update_of_ne hne]
  rw [hrepMap, hkeepMap]
  have hprodPart : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
      ((l.filter fun p => decide (p.2 ≠ targetTag)).map f).prod *
        ((l.filter fun p => decide (p.2 = targetTag)).map f).prod = (l.map f).prod := by
    intro l f
    induction l with
    | nil => simp
    | cons p l ih =>
        simp only [List.filter_cons, List.map_cons, List.prod_cons]
        by_cases h : p.2 = targetTag
        · simp [h, ← ih]; ring
        · simp [h, ← ih]; ring
  exact hprodPart G.unaryPins _

/-- Homogeneous polynomial expansion of `hol3LabeledRaw` in a single unary tag `targetTag` of
multiplicity `r = G.unaryPins.countP (fun p => decide (p.2 = targetTag))`. -/
theorem hol3LabeledRaw_poly_unaryTag (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (G : LabeledReg3Grid) (targetTag : ℕ) :
    let r := G.unaryPins.countP fun p => decide (p.2 = targetTag)
    ∃ z : Fin (r + 1) → ℂ, ∀ x y : ℂ,
      hol3LabeledRaw binSigs (Function.update unarySigs targetTag ![x, y]) G =
        ∑ j : Fin (r + 1), z j * x ^ j.val * y ^ (r - j.val) := by
  intro r
  let repPins := G.unaryPins.filter fun p => decide (p.2 = targetTag)
  let keepPins := G.unaryPins.filter fun p => decide (p.2 ≠ targetTag)
  have hr : repPins.length = r := (List.countP_eq_length_filter ..).symm
  let c0 (σ : Fin G.graph.vertices.length → Bool) : ℕ :=
    (Finset.univ.filter fun k : Fin repPins.length =>
      assignAt G.graph σ repPins[k.val].1 = false).card
  have hc0_le : ∀ σ, c0 σ ≤ r := fun σ => by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin repPins.length))
      (fun k => assignAt G.graph σ repPins[k.val].1 = false)
    simpa [c0, hr] using h1
  let baseW (σ : Fin G.graph.vertices.length → Bool) : ℂ :=
    (∏ e : Fin G.graph.edges.length,
      let f := binSigs (G.edgeLabels.getD e.val 0)
      edgeWeight (f 0) (f 1) (f 2)
        (assignAt G.graph σ G.graph.edges[e.val].1)
        (assignAt G.graph σ G.graph.edges[e.val].2)) *
    (∏ k : Fin keepPins.length,
      let u := unarySigs keepPins[k.val].2
      unaryWeight (u 0) (u 1) (assignAt G.graph σ keepPins[k.val].1))
  refine ⟨fun j => ∑ σ ∈ Finset.univ.filter (fun σ => c0 σ = j.val), baseW σ, fun x y => ?_⟩
  have hprodList : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
      (∏ e : Fin l.length, f l[e.val]) = (l.map f).prod := fun l f => by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
  have hterm : ∀ σ : Fin G.graph.vertices.length → Bool,
      (∏ e : Fin G.graph.edges.length,
        let f := binSigs (G.edgeLabels.getD e.val 0)
        edgeWeight (f 0) (f 1) (f 2)
          (assignAt G.graph σ G.graph.edges[e.val].1)
          (assignAt G.graph σ G.graph.edges[e.val].2)) *
      (∏ k : Fin G.unaryPins.length,
        let u := Function.update unarySigs targetTag ![x, y] G.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1)) =
      baseW σ * x ^ c0 σ * y ^ (r - c0 σ) := by
    intro σ
    let pinW (p : ℕ × ℕ) : ℂ :=
      let u := Function.update unarySigs targetTag ![x, y] p.2
      unaryWeight (u 0) (u 1) (assignAt G.graph σ p.1)
    rw [hprodList G.unaryPins pinW]
    have hprodPart : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
        (l.map f).prod =
          ((l.filter fun p => decide (p.2 ≠ targetTag)).map f).prod *
            ((l.filter fun p => decide (p.2 = targetTag)).map f).prod := by
      intro l f
      induction l with
      | nil => simp
      | cons p l ih =>
          simp only [List.filter_cons, List.map_cons, List.prod_cons]
          by_cases h : p.2 = targetTag
          · simp [h, ih]; ring
          · simp [h, ih]; ring
    rw [hprodPart G.unaryPins pinW]
    have hkeep : keepPins.map pinW =
        keepPins.map fun p =>
          let u := unarySigs p.2
          unaryWeight (u 0) (u 1) (assignAt G.graph σ p.1) := by
      refine List.map_congr_left fun p hp => ?_
      have hne : p.2 ≠ targetTag := of_decide_eq_true (List.mem_filter.mp hp).2
      simp [pinW, Function.update_of_ne hne]
    have hrep : (repPins.map pinW).prod = x ^ c0 σ * y ^ (r - c0 σ) := by
      rw [← hprodList repPins pinW]
      have hite : (∏ k : Fin repPins.length, pinW repPins[k.val]) =
          ∏ k : Fin repPins.length,
            if assignAt G.graph σ repPins[k.val].1 = false then x else y := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have heq : repPins[k.val].2 = targetTag :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem k.isLt)).2
        simp only [pinW, heq, Function.update_self, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        cases assignAt G.graph σ repPins[k.val].1 <;> simp
      rw [hite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcomp : (Finset.univ.filter fun k : Fin repPins.length =>
          ¬ assignAt G.graph σ repPins[k.val].1 = false).card = r - c0 σ := by
        have heqC : (Finset.univ.filter fun k : Fin repPins.length =>
            ¬ assignAt G.graph σ repPins[k.val].1 = false) =
            (Finset.univ.filter fun k : Fin repPins.length =>
              assignAt G.graph σ repPins[k.val].1 = false)ᶜ := by
          ext k; simp
        rw [heqC, Finset.card_compl, Fintype.card_fin]
        exact congrArg (· - c0 σ) hr
      rw [hcomp]
    rw [hkeep, ← hprodList keepPins, hrep]
    dsimp only [baseW]; ring
  rw [hol3LabeledRaw_eq_sum]
  simp_rw [hterm]
  have hfiber : ∀ j : Fin (r + 1),
      (∑ σ ∈ Finset.univ.filter (fun σ => c0 σ = j.val), baseW σ) * x ^ j.val * y ^ (r - j.val) =
        ∑ σ ∈ Finset.univ.filter (fun σ => c0 σ = j.val), baseW σ * x ^ c0 σ * y ^ (r - c0 σ) := by
    intro j
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hc := (Finset.mem_filter.mp hσ).2
    rw [hc]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => (⟨c0 σ, Nat.lt_succ_of_le (hc0_le σ)⟩ :
      Fin (r + 1))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext σ
  simp [Fin.ext_iff]

/-! ### Polynomial-Time Compilation of `substUnaryTag` & `substUnaryTagPlane` -/

theorem computableInPolyTime_substUnaryTag (targetTag : ℕ) :
    ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget =>
        substUnaryTag p.1 targetTag p.2)
      (encPair encLabeledReg3Grid encRawUnaryGadget) encLabeledReg3Grid := by
  let encIn := encPair encLabeledReg3Grid encRawUnaryGadget
  have hG : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.1)
      encIn encLabeledReg3Grid := by fun_prop
  have hU : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.2)
      encIn encRawUnaryGadget := by fun_prop
  have hGgr : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.1.graph)
      encIn encGraph := by fun_prop
  have hGvs := encGraph_vertices_polyTime hGgr
  have hGes := encGraph_edges_polyTime hGgr
  have hGels : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.1.edgeLabels)
      encIn (encList encNat) := by fun_prop
  have hGpins : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.1.unaryPins)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hUgr : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.2.graph)
      encIn encGraph := by fun_prop
  have hUvs := encGraph_vertices_polyTime hUgr
  have hUes := encGraph_edges_polyTime hUgr
  have hUport : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.2.port)
      encIn encNat := by fun_prop
  have hMaxV := computableInPolyTime_listMax.comp hGvs
  have hMaxV1 := ComputableInPolyTime.binary_add.comp (hMaxV.prod (ComputableInPolyTime.const 1))
  have hLu : ComputableInPolyTime (fun p : LabeledReg3Grid × RawUnaryGadget => p.1.unaryPins.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hGpins
  have hLb := ComputableInPolyTime.unary_to_binary.comp hLu
  have hBase := ComputableInPolyTime.binary_add.comp (hMaxV1.prod hLb)
  have hNUu : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget => p.2.graph.vertices.length) encIn encUnary :=
    (ComputableInPolyTime.length encNat).comp hUvs
  have hNUb := ComputableInPolyTime.unary_to_binary.comp hNUu
  have hMUu : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget => p.2.graph.edges.length) encIn encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hUes
  have hRepIdx : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag))
      encIn (encList (encPair (encPair encNat encNat) encUnary)) :=
    ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hGpins)
      (ComputableInPolyTime.decide_eq'
        (by fun_prop) (ComputableInPolyTime.const targetTag))
  have hRepIdxZ :=
    (ComputableInPolyTime.zipIdx (encPair (encPair encNat encNat) encUnary)).comp hRepIdx
  have hKeepPins : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        p.1.unaryPins.filter fun q => decide (q.2 ≠ targetTag))
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.filterWithInput hGpins (by
      have hPin2 : ComputableInPolyTime
          (fun q : (LabeledReg3Grid × RawUnaryGadget) × (ℕ × ℕ) => q.2.2)
          (encPair encIn (encPair encNat encNat)) encNat := by fun_prop
      have hEq := ComputableInPolyTime.decide_eq' hPin2 (ComputableInPolyTime.const targetTag)
      convert ComputableInPolyTime.bool_not.comp hEq using 1
      funext ⟨_, ⟨_, t⟩⟩; by_cases h : t = targetTag <;> simp [h])
  have hNewVerts : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        let base := p.1.graph.vertices.foldl max 0 + 1 + p.1.unaryPins.length
        let nU := p.2.graph.vertices.length
        let repIdx := p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
        repIdx.zipIdx.flatMap fun pkj =>
          pinVert p.1 pkj.1.2 ::
            ((List.range nU).filter fun u => decide (u ≠ p.2.port)).map
              fun u => base + pkj.2 * nU + u)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hRepIdxZ ?_
    let encQ := encPair encIn (encPair (encPair (encPair encNat encNat) encUnary) encUnary)
    have hP : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => q.1) encQ encIn :=
      ComputableInPolyTime.fst _ _
    have hK : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => q.2.1.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hJ : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => q.2.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hPv : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => pinVert q.1.1 q.2.1.2)
        encQ encNat :=
      ComputableInPolyTime.binary_add.comp ((hMaxV1.comp hP).prod hK)
    have hOff := ComputableInPolyTime.binary_add.comp
      ((hBase.comp hP).prod (ComputableInPolyTime.binary_mul.comp (hJ.prod (hNUb.comp hP))))
    have hRng := ComputableInPolyTime.range.comp (hNUu.comp hP)
    have hFlt : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) =>
          (List.range q.1.2.graph.vertices.length).filter fun u => decide (u ≠ q.1.2.port))
        encQ (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hRng (by
        have hU2 : ComputableInPolyTime
            (fun r : ((LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ => r.2)
            (encPair encQ encUnary) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
        have hPort2 := (hUport.comp hP).comp (ComputableInPolyTime.fst encQ encUnary)
        have hEq := ComputableInPolyTime.decide_eq' hU2 hPort2
        convert ComputableInPolyTime.bool_not.comp hEq using 1
        funext ⟨q, u⟩; dsimp only [Function.comp_apply]
        by_cases h : u = q.1.2.port <;> simp [h])
    have hTail : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) =>
          ((List.range q.1.2.graph.vertices.length).filter fun u => decide (u ≠ q.1.2.port)).map
            fun u => q.1.1.graph.vertices.foldl max 0 + 1 + q.1.1.unaryPins.length +
              q.2.2 * q.1.2.graph.vertices.length + u)
        encQ (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (f := fun (q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ)) (u : ℕ) =>
          q.1.1.graph.vertices.foldl max 0 + 1 + q.1.1.unaryPins.length +
            q.2.2 * q.1.2.graph.vertices.length + u)
        hFlt (by
          have hU2 : ComputableInPolyTime
              (fun r : ((LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ => r.2)
              (encPair encQ encUnary) encNat :=
            ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
          exact ComputableInPolyTime.binary_add.comp
            ((hOff.comp (ComputableInPolyTime.fst encQ encUnary)).prod hU2))
    exact ComputableInPolyTime.cons' hPv hTail
  have hDangEdges : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        (p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).map
          fun pk => (pk.1.1, pinVert p.1 pk.2))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hRepIdx ?_
    let encQ := encPair encIn (encPair (encPair encNat encNat) encUnary)
    have hV : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × ((ℕ × ℕ) × ℕ) => q.2.1.1) encQ encNat := by
      fun_prop
    have hK : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × ((ℕ × ℕ) × ℕ) => q.2.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hPv := ComputableInPolyTime.binary_add.comp
      ((hMaxV1.comp (ComputableInPolyTime.fst _ _)).prod hK)
    exact hV.prod hPv
  have hCopyEdges : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        let base := p.1.graph.vertices.foldl max 0 + 1 + p.1.unaryPins.length
        let nU := p.2.graph.vertices.length
        let repIdx := p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
        let remap (k j u : ℕ) : ℕ := if u = p.2.port then pinVert p.1 k else base + j * nU + u
        repIdx.zipIdx.flatMap fun pkj =>
          p.2.graph.edges.map fun e => (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hRepIdxZ ?_
    let encQ := encPair encIn (encPair (encPair (encPair encNat encNat) encUnary) encUnary)
    have hP : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => q.1) encQ encIn :=
      ComputableInPolyTime.fst _ _
    have hK : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => q.2.1.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hJ : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ) => q.2.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hPv := ComputableInPolyTime.binary_add.comp ((hMaxV1.comp hP).prod hK)
    have hOff := ComputableInPolyTime.binary_add.comp
      ((hBase.comp hP).prod (ComputableInPolyTime.binary_mul.comp (hJ.prod (hNUb.comp hP))))
    refine ComputableInPolyTime.mapWithInput (hUes.comp hP) ?_
    let encR := encPair encQ (encPair encNat encNat)
    have hF : ComputableInPolyTime
        (fun r : ((LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ)) × (ℕ × ℕ) => r.1)
        encR encQ := ComputableInPolyTime.fst _ _
    have hRemapPt : ∀ (sel : ℕ × ℕ → ℕ),
        ComputableInPolyTime sel (encPair encNat encNat) encNat →
        ComputableInPolyTime
          (fun r : ((LabeledReg3Grid × RawUnaryGadget) × (((ℕ × ℕ) × ℕ) × ℕ)) × (ℕ × ℕ) =>
            if sel r.2 = r.1.1.2.port then pinVert r.1.1.1 r.1.2.1.2
            else r.1.1.1.graph.vertices.foldl max 0 + 1 + r.1.1.1.unaryPins.length +
              r.1.2.2 * r.1.1.2.graph.vertices.length + sel r.2)
          encR encNat := fun sel hsel => by
      have hS := hsel.comp (ComputableInPolyTime.snd encQ (encPair encNat encNat))
      have hCond := ComputableInPolyTime.decide_eq' hS ((hUport.comp hP).comp hF)
      have hElse := ComputableInPolyTime.binary_add.comp ((hOff.comp hF).prod hS)
      convert ComputableInPolyTime.ite' hCond (hPv.comp hF) hElse using 1
      funext _; simp only [Function.comp_apply, decide_eq_true_eq, pinVert_eq_add]
    exact (hRemapPt Prod.fst (ComputableInPolyTime.fst _ _)).prod
      (hRemapPt Prod.snd (ComputableInPolyTime.snd _ _))
  have hNewG := encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' hGvs hNewVerts)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hGes hDangEdges) hCopyEdges)
  have hRepLen : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        (p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length)
      encIn encUnary :=
    (ComputableInPolyTime.length (encPair (encPair encNat encNat) encUnary)).comp hRepIdx
  have hNewLabels : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RawUnaryGadget =>
        p.1.edgeLabels ++ List.replicate
          ((p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length +
            (p.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length *
              p.2.graph.edges.length) 0)
      encIn (encList encNat) :=
    ComputableInPolyTime.listAppend' hGels
      (ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_add.comp
          (hRepLen.prod (ComputableInPolyTime.unary_mul.comp (hRepLen.prod hMUu))))
        (ComputableInPolyTime.const 0))
  exact encLabeledReg3Grid_mk_polyTime hNewG hNewLabels hKeepPins

private theorem certSwap_length (c : RotationCertificate) (i j : ℕ) :
    (certSwap c i j).successor.length = c.successor.length :=
  length_certSwap c i j

private theorem substUnaryTagCert_fold_polyTime (targetTag : ℕ) :
    ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        let m := p.1.1.graph.edges.length
        let L := p.1.1.unaryPins.length
        let mU := p.2.graph.edges.length
        (p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).zipIdx.foldl
          (fun cCur pkj => attachOneUnaryPinCert (m + L + pkj.2 * mU) cCur
            (2 * (m + pkj.1.2) + 1) p.2)
          p.1.2)
      (encPair encPlaneLabeledReg3Grid encRawUnaryGadget) encRotationCertificate := by
  let encIn := encPair encPlaneLabeledReg3Grid encRawUnaryGadget
  have hC : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.2)
      encIn encRotationCertificate := by fun_prop
  have hU : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.2)
      encIn encRawUnaryGadget := by fun_prop
  have hGes : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.graph.edges)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hGpins : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.unaryPins)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hUes : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.2.graph.edges)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hMu : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.graph.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hGes
  have hMb := ComputableInPolyTime.unary_to_binary.comp hMu
  have hLu : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.unaryPins.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hGpins
  have hLb := ComputableInPolyTime.unary_to_binary.comp hLu
  have hMUu : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.2.graph.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hUes
  have hMUb := ComputableInPolyTime.unary_to_binary.comp hMUu
  have hRepIdx : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag))
      encIn (encList (encPair (encPair encNat encNat) encUnary)) :=
    ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hGpins)
      (ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const targetTag))
  have hRepIdxZ :=
    (ComputableInPolyTime.zipIdx (encPair (encPair encNat encNat) encUnary)).comp hRepIdx
  let stepFn : ((LabeledReg3Grid × RotationCertificate) × RawUnaryGadget) →
      RotationCertificate → (((ℕ × ℕ) × ℕ) × ℕ) → RotationCertificate := fun p cCur pkj =>
    let m := p.1.1.graph.edges.length
    let L := p.1.1.unaryPins.length
    let mU := p.2.graph.edges.length
    attachOneUnaryPinCert (m + L + pkj.2 * mU) cCur (2 * (m + pkj.1.2) + 1) p.2
  have hStep : ComputableInPolyTime
      (fun q : (((LabeledReg3Grid × RotationCertificate) × RawUnaryGadget) × RotationCertificate) ×
          (((ℕ × ℕ) × ℕ) × ℕ) => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encRotationCertificate)
        (encPair (encPair (encPair encNat encNat) encUnary) encUnary))
      encRotationCertificate := by
    let encA := encPair (encPair encNat encNat) encUnary
    let encE := encPair encA encUnary
    let encQ := encPair (encPair encIn encRotationCertificate) encE
    have hP : ComputableInPolyTime (fun q => q.1.1) encQ encIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hCur : ComputableInPolyTime (fun q => q.1.2) encQ encRotationCertificate :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hK : ComputableInPolyTime (fun q => q.2.1.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hJ : ComputableInPolyTime (fun q => q.2.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hM := hMb.comp hP
    have hL := hLb.comp hP
    have hMU := hMUb.comp hP
    have hUC : ComputableInPolyTime (fun q => q.1.1.2.cert) encQ encRotationCertificate :=
      (encRawUnaryGadget_cert_polyTime (hU.comp hP))
    have hUD : ComputableInPolyTime (fun q => q.1.1.2.portDartIdx) encQ encNat :=
      (encRawUnaryGadget_portDartIdx_polyTime (hU.comp hP))
    have hCurM := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_add.comp (hM.prod hL)).prod
        (ComputableInPolyTime.binary_mul.comp (hJ.prod hMU)))
    have hApp := computableInPolyTime_appendDisjointCert.comp (hCurM.prod (hCur.prod hUC))
    have hD1 := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 2).prod
          (ComputableInPolyTime.binary_add.comp (hM.prod hK)))).prod
        (ComputableInPolyTime.const 1))
    have hD2 := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hCurM)).prod hUD)
    convert computableInPolyTime_certSwap.comp (hApp.prod (hD1.prod hD2)) using 1; rfl
  let boundN (S : ℕ) : ℕ := (S + S * S) * (2 * (6 * S + 4) + 1) + 1
  have hBoundPoly : PolyBounded (fun p => (encIn p).length) (fun p => boundN (encIn p).length) := by
    have hpoly : PolynomiallyBounded boundN := by dsimp only [boundN]; fun_prop
    exact PolyBounded.of_polynomiallyBounded (fun p => (encIn p).length) hpoly
  refine ComputableInPolyTime.foldlWith
    (encA := encPair (encPair (encPair encNat encNat) encUnary) encUnary)
    (encB := encRotationCertificate) (encP := encIn)
    ComputableInPolyTime.id' hRepIdxZ hC hStep hBoundPoly ?_
  intro p t ht
  set S := (encIn p).length
  have hEncLe : ∀ (G : LabeledReg3Grid) (c : RotationCertificate) (U : RawUnaryGadget),
      (encList encNat c.successor).length ≤ (encIn ((G, c), U)).length ∧
      (encList encNat U.cert.successor).length ≤ (encIn ((G, c), U)).length ∧
      G.graph.edges.length ≤ (encIn ((G, c), U)).length ∧
      G.unaryPins.length ≤ (encIn ((G, c), U)).length ∧
      U.graph.edges.length ≤ (encIn ((G, c), U)).length := by
    intro G c U
    have h1 : (encPlaneLabeledReg3Grid (G, c)).length ≤ (encIn ((G, c), U)).length := by
      simp only [encIn, length_encPair]; omega
    have h2 : (encRawUnaryGadget U).length ≤ (encIn ((G, c), U)).length := by
      simp only [encIn, length_encPair]; omega
    have hG_le : (encLabeledReg3Grid G).length ≤ (encPlaneLabeledReg3Grid (G, c)).length := by
      rw [length_encPlaneLabeledReg3Grid]; dsimp only; omega
    have hc_le : (encRotationCertificate c).length ≤ (encPlaneLabeledReg3Grid (G, c)).length := by
      rw [length_encPlaneLabeledReg3Grid]; dsimp only; omega
    have hGr_le : (encGraph G.graph).length ≤ (encLabeledReg3Grid G).length := by
      rw [encLabeledReg3Grid_apply]; simp only [encLabeledReg3GridFields, length_encPair]; omega
    have hGp_le : (encList (encPair encNat encNat) G.unaryPins).length ≤
        (encLabeledReg3Grid G).length := by
      rw [encLabeledReg3Grid_apply]; simp only [encLabeledReg3GridFields, length_encPair]; omega
    have hGe_le : (encList (encPair encNat encNat) G.graph.edges).length ≤
        (encGraph G.graph).length := by
      rw [encGraph_apply]; simp only [encGraphFields, length_encPair]; omega
    have hUgr_le : (encGraph U.graph).length ≤ (encRawUnaryGadget U).length := by
      rw [encRawUnaryGadget_apply]; simp only [encRawUnaryGadgetFields, length_encPair]; omega
    have hUc_le : (encRotationCertificate U.cert).length ≤ (encRawUnaryGadget U).length := by
      rw [encRawUnaryGadget_apply]; simp only [encRawUnaryGadgetFields, length_encPair]; omega
    have hUe_le : (encList (encPair encNat encNat) U.graph.edges).length ≤
        (encGraph U.graph).length := by
      rw [encGraph_apply]; simp only [encGraphFields, length_encPair]; omega
    refine ⟨by rw [← encRotationCertificate_apply]; omega,
      by rw [← encRotationCertificate_apply]; omega,
      (length_le_length_encList (encPair encNat encNat) G.graph.edges).trans (by omega),
      (length_le_length_encList (encPair encNat encNat) G.unaryPins).trans (by omega),
      (length_le_length_encList (encPair encNat encNat) U.graph.edges).trans (by omega)⟩
  obtain ⟨hcS, hUcS, hmS, hLS, hmUS⟩ := hEncLe p.1.1 p.1.2 p.2
  change (encList encNat p.1.2.successor).length ≤ S at hcS
  change (encList encNat p.2.cert.successor).length ≤ S at hUcS
  change p.1.1.graph.edges.length ≤ S at hmS
  change p.1.1.unaryPins.length ≤ S at hLS
  change p.2.graph.edges.length ≤ S at hmUS
  have hcLenS : p.1.2.successor.length ≤ S :=
    (length_le_length_encList encNat p.1.2.successor).trans hcS
  have hUcLenS : p.2.cert.successor.length ≤ S :=
    (length_le_length_encList encNat p.2.cert.successor).trans hUcS
  have hrepLe :
      (p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length ≤ S :=
    ((List.length_filter_le _ _).trans (by simp)).trans hLS
  have hSize : ∀ i ≤ (p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length,
      let ci := (((p.1.1.unaryPins.zipIdx.filter fun pk =>
        decide (pk.1.2 = targetTag)).zipIdx.take i).foldl (stepFn p) p.1.2)
      ci.successor.length = p.1.2.successor.length + i * p.2.cert.successor.length ∧
        ∀ x ∈ ci.successor, (encNat x).length ≤ 6 * S + 4 := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨by simp, fun x hx => ?_⟩
        exact (length_le_encList_of_mem encNat hx).trans (hcS.trans (by omega))
    | succ i ih =>
        intro hi
        obtain ⟨hLenI, hMemI⟩ := ih (by omega)
        have htk : ((p.1.1.unaryPins.zipIdx.filter fun pk =>
            decide (pk.1.2 = targetTag)).zipIdx.take (i + 1)) =
            ((p.1.1.unaryPins.zipIdx.filter fun pk =>
              decide (pk.1.2 = targetTag)).zipIdx.take i) ++
            [((p.1.1.unaryPins.zipIdx.filter fun pk =>
              decide (pk.1.2 = targetTag))[i]'(by omega), i)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
          simp
        dsimp only
        rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cPrev := (((p.1.1.unaryPins.zipIdx.filter fun pk =>
          decide (pk.1.2 = targetTag)).zipIdx.take i).foldl (stepFn p) p.1.2)
        change (attachOneUnaryPinCert _ cPrev _ p.2).successor.length = _ ∧ _
        refine ⟨?_, fun x hx => ?_⟩
        · rw [attachOneUnaryPinCert_eq_certSwap, certSwap_length, appendDisjointCert_successor,
            List.length_append, List.length_map, hLenI]
          ring
        · have hAppBound : ∀ y ∈ (appendDisjointCert
              (p.1.1.graph.edges.length + p.1.1.unaryPins.length + i * p.2.graph.edges.length)
              cPrev p.2.cert).successor, (encNat y).length ≤ 6 * S + 4 := by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hMemI y hy
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
              have hzLen : (encNat z).length ≤ S :=
                (length_le_encList_of_mem encNat hz).trans hUcS
              have hMulLe : i * p.2.graph.edges.length ≤ S * S :=
                Nat.mul_le_mul (by omega) hmUS
              have hShLen : (encNat (2 * (p.1.1.graph.edges.length + p.1.1.unaryPins.length +
                  i * p.2.graph.edges.length))).length ≤ 4 * S + 3 := by
                have hle : 2 * (p.1.1.graph.edges.length + p.1.1.unaryPins.length +
                    i * p.2.graph.edges.length) ≤ 4 * (S + 1) ^ 2 := by
                  have hsq : 4 * (S + 1) ^ 2 = 4 * (S * S) + 8 * S + 4 := by ring
                  omega
                have hsz : ∀ n k, n < 2 ^ k → (encNat n).length ≤ k := fun n k hk => by
                  change n.bits.length ≤ k; rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hk
                refine hsz _ (4 * S + 3) ?_
                have hpow : ∀ n : ℕ, 4 * (n + 1) ^ 2 < 2 ^ (4 * n + 3) := fun n => by
                  induction n with
                  | zero => decide
                  | succ n ihn =>
                      have h1 : 2 ^ (4 * (n + 1) + 3) = 16 * 2 ^ (4 * n + 3) := by
                        rw [show 4 * (n + 1) + 3 = (4 * n + 3) + 4 by omega, pow_add, mul_comm]
                        rfl
                      nlinarith
                exact hle.trans_lt (hpow S)
              change (z + 2 * (p.1.1.graph.edges.length + p.1.1.unaryPins.length +
                i * p.2.graph.edges.length)).bits.length ≤ 6 * S + 4
              rw [Nat.size_eq_bits_len]
              have hadd := Nat.size_add_le z (2 * (p.1.1.graph.edges.length +
                p.1.1.unaryPins.length + i * p.2.graph.edges.length))
              change z.bits.length ≤ S at hzLen
              change (2 * (p.1.1.graph.edges.length + p.1.1.unaryPins.length +
                i * p.2.graph.edges.length)).bits.length ≤ 4 * S + 3 at hShLen
              rw [Nat.size_eq_bits_len] at hzLen hShLen
              omega
          have hSwapLen : ∀ c0 a b, (∀ y ∈ c0.successor, (encNat y).length ≤ 6 * S + 4) →
              ∀ y ∈ (certSwap c0 a b).successor, (encNat y).length ≤ 6 * S + 4 := by
            intro c0 a b h0 y hy
            rw [certSwap_successor] at hy
            simp only [List.mem_map] at hy
            obtain ⟨⟨v, idx⟩, hv, rfl⟩ := hy
            have hvMem : v ∈ c0.successor := by
              obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hv
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at heq
              have hvEq : v = c0.successor[k] := (Prod.mk.inj heq).1.symm
              rw [hvEq]
              exact List.getElem_mem hk
            have hgd : ∀ t0, (encNat (c0.successor.getD t0 0)).length ≤ 6 * S + 4 := fun t0 => by
              by_cases ht0 : t0 < c0.successor.length
              · rw [List.getD_eq_getElem _ _ ht0]; exact h0 _ (List.getElem_mem ht0)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ht0)]
                change (0 : ℕ).bits.length ≤ _; simp
            split_ifs
            · exact hgd b
            · exact hgd a
            · exact h0 v hvMem
          exact hSwapLen _ _ _ hAppBound x hx
  obtain ⟨hLenT, hMemT⟩ := hSize t (by simpa using ht)
  rw [encRotationCertificate_apply, length_encList]
  have h1 : ∀ y ∈ ((((p.1.1.unaryPins.zipIdx.filter fun pk =>
      decide (pk.1.2 = targetTag)).zipIdx.take t).foldl (stepFn p) p.1.2).successor.map
      fun x => 2 * (encNat x).length + 1), y ≤ 2 * (6 * S + 4) + 1 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hMemT x hx; omega
  have h2 := List.sum_le_length_nsmul _ _ h1
  simp only [List.length_map, smul_eq_mul, hLenT] at h2
  have hmul : p.1.2.successor.length + t * p.2.cert.successor.length ≤ S + S * S := by
    have : t ≤ S := (by simpa using ht : t ≤ _).trans hrepLe
    have : t * p.2.cert.successor.length ≤ S * S := Nat.mul_le_mul this hUcLenS
    omega
  exact h2.trans ((Nat.mul_le_mul_right _ hmul).trans (Nat.le_succ _))

theorem computableInPolyTime_substUnaryTagCert (targetTag : ℕ) :
    ComputableInPolyTime (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        substUnaryTagCert p.1.1 p.1.2 targetTag p.2)
      (encPair encPlaneLabeledReg3Grid encRawUnaryGadget) encRotationCertificate := by
  let encIn := encPair encPlaneLabeledReg3Grid encRawUnaryGadget
  have hGes : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.graph.edges)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hGpins : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.unaryPins)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hUes : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.2.graph.edges)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hMu : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.1.1.graph.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hGes
  have hMUu : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget => p.2.graph.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hUes
  have hRepIdx : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag))
      encIn (encList (encPair (encPair encNat encNat) encUnary)) :=
    ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hGpins)
      (ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const targetTag))
  have hRepLen : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        (p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length)
      encIn encUnary :=
    (ComputableInPolyTime.length (encPair (encPair encNat encNat) encUnary)).comp hRepIdx
  have hFlags : ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        List.replicate p.1.1.graph.edges.length false ++
          (p.1.1.unaryPins.map fun q => decide (q.2 ≠ targetTag)) ++
          List.replicate
            ((p.1.1.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)).length *
              p.2.graph.edges.length) false)
      encIn (encList encBool) := by
    have hf1 := ComputableInPolyTime.replicate (encA := encBool) hMu
      (ComputableInPolyTime.const (encOut := encBool) false)
    have hf2 := ComputableInPolyTime.mapWithInput
      (f := fun (_ : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget) (q : ℕ × ℕ) =>
        decide (q.2 ≠ targetTag)) hGpins (by
      have hPin2 : ComputableInPolyTime
          (fun q : ((LabeledReg3Grid × RotationCertificate) × RawUnaryGadget) × (ℕ × ℕ) => q.2.2)
          (encPair encIn (encPair encNat encNat)) encNat := by fun_prop
      have hEq := ComputableInPolyTime.decide_eq' hPin2 (ComputableInPolyTime.const targetTag)
      convert ComputableInPolyTime.bool_not.comp hEq using 1
      funext ⟨_, ⟨_, t⟩⟩; by_cases h : t = targetTag <;> simp [h])
    have hf3 := ComputableInPolyTime.replicate (encA := encBool)
      (ComputableInPolyTime.unary_mul.comp (hRepLen.prod hMUu))
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hf1 hf2) hf3
  convert computableInPolyTime_partitionEdgesCert.comp
    ((substUnaryTagCert_fold_polyTime targetTag).prod hFlags) using 1; rfl

theorem computableInPolyTime_substUnaryTagPlane (targetTag : ℕ) :
    ComputableInPolyTime
      (fun p : (LabeledReg3Grid × RotationCertificate) × RawUnaryGadget =>
        substUnaryTagPlane p.1 targetTag p.2)
      (encPair encPlaneLabeledReg3Grid encRawUnaryGadget) encPlaneLabeledReg3Grid :=
  ((computableInPolyTime_substUnaryTag targetTag).comp
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))).prod
    (computableInPolyTime_substUnaryTagCert targetTag)

/-! ### Specialization to Plain 3-Regular Graphs (When All Pins Have `targetTag`) -/

theorem substUnaryTag_toReg3 (a b : ℂ) (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (h0 : binSigs 0 = edgeSig a b)
    {G : LabeledReg3Grid} (targetTag : ℕ) {U : RawUnaryGadget}
    (hG : IsValidLabeledReg3Grid G) (hU : IsValidUnaryGadget U)
    (hAllEdge0 : ∀ l ∈ G.edgeLabels, l = 0)
    (hAllPinT : ∀ p ∈ G.unaryPins, p.2 = targetTag) :
    IsReg3Graph (substUnaryTag G targetTag U).graph ∧
      hol3 a b (substUnaryTag G targetTag U).graph =
        hol3LabeledRaw binSigs
          (Function.update unarySigs targetTag (unaryDanglingSig a b U)) G := by
  have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU
  have hNoPins : (substUnaryTag G targetTag U).unaryPins = [] := by
    rw [substUnaryTag_unaryPins, List.filter_eq_nil_iff]
    simpa only [decide_eq_true_eq, not_not] using hAllPinT
  have hReg : IsReg3Graph (substUnaryTag G targetTag U).graph := by
    refine ⟨hG'.1, hG'.2.2.1, fun v hv => ?_⟩
    have h := hG'.2.2.2.2 v hv
    rw [pinDeg_eq_countP, hNoPins, List.countP_nil, add_zero] at h
    exact h
  refine ⟨hReg, ?_⟩
  rw [hol3_of_isReg3Graph hReg,
    ← hol3LabeledRaw_substUnaryTag a b binSigs unarySigs h0 targetTag hG hU]
  rw [hol3Raw_eq_sum, hol3LabeledRaw_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hEmpty : (∏ k : Fin (substUnaryTag G targetTag U).unaryPins.length,
      let u := unarySigs (substUnaryTag G targetTag U).unaryPins[k.val].2
      unaryWeight (u 0) (u 1)
        (assignAt (substUnaryTag G targetTag U).graph σ
          (substUnaryTag G targetTag U).unaryPins[k.val].1)) = 1 := by
    apply Finset.prod_eq_one
    intro k
    exfalso
    have hlen0 : (substUnaryTag G targetTag U).unaryPins.length = 0 := by rw [hNoPins]; rfl
    exact Nat.not_lt_zero k.val (hlen0 ▸ k.isLt)
  rw [hEmpty, mul_one]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hLab0 : (substUnaryTag G targetTag U).edgeLabels.getD e.val 0 = 0 := by
    have hlt : e.val < (substUnaryTag G targetTag U).edgeLabels.length := by
      rw [hG'.2.1]; exact e.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    have hmem : (substUnaryTag G targetTag U).edgeLabels[e.val] ∈
        (substUnaryTag G targetTag U).edgeLabels := List.getElem_mem hlt
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hAllEdge0 _ h1
    · exact List.eq_of_mem_replicate h2
  rw [hLab0, h0]; rfl

theorem substUnaryTagPlane_toPlaneReg3 (a b : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (h0 : binSigs 0 = edgeSig a b)
    {p : LabeledReg3Grid × RotationCertificate} (targetTag : ℕ) {U : RawUnaryGadget}
    (hp : IsPlaneLabeledReg3Grid p) (hU : IsValidUnaryGadget U)
    (hAllEdge0 : ∀ l ∈ p.1.edgeLabels, l = 0)
    (hAllPinT : ∀ q ∈ p.1.unaryPins, q.2 = targetTag) :
    let q := substUnaryTagPlane p targetTag U
    IsPlaneReg3 (q.1.graph, q.2) ∧
      hol3Plane a b (q.1.graph, q.2) =
        hol3LabeledRaw binSigs
          (Function.update unarySigs targetTag (unaryDanglingSig a b U)) p.1 := by
  intro q
  have hq := isPlaneLabeledReg3Grid_substUnaryTagPlane targetTag hp hU
  obtain ⟨hReg, hVal⟩ :=
    substUnaryTag_toReg3 a b binSigs unarySigs h0 targetTag hp.1 hU hAllEdge0 hAllPinT
  have hNoPins : q.1.unaryPins = [] := by
    dsimp only [q]
    rw [substUnaryTagPlane_fst, substUnaryTag_unaryPins, List.filter_eq_nil_iff]
    simpa only [decide_eq_true_eq, not_not] using hAllPinT
  have hPinEq : pinGraph q.1 = q.1.graph := by
    have hv : (pinGraph q.1).vertices = q.1.graph.vertices := by simp [hNoPins]
    have he : (pinGraph q.1).edges = q.1.graph.edges := by simp [hNoPins]
    cases h1 : pinGraph q.1; cases h2 : q.1.graph; rw [h1, h2] at hv he; congr
  have hPlane : IsPlaneReg3 (q.1.graph, q.2) := ⟨hReg, by rw [← hPinEq]; exact hq.2⟩
  refine ⟨hPlane, ?_⟩
  rw [hol3Plane_of_isPlaneReg3 hPlane]
  simpa only [q, substUnaryTagPlane_fst, hol3_of_isReg3Graph hReg] using hVal

end Papers.arxiv_1001_0464
