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

public import Papers.arxiv_1001_0464.PlanarVC

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary and Unary Interpolation Hardness Theorems (`mainLemma2`, `mainBinary`, `mainUnary`)

Combines the unconditional `#P`-hardness of planar and general `#VertexCover` (`Hol(0, 1)`) from
`PlanarVC` with the gadget-substitution and homogeneous Lagrange interpolation engines from
`GadgetsSubdivEval` and `InterpolationCore` to prove both general and planar forms of:

* `lemma_mainLemma2` / `lemma_mainLemma2_planar` (`Kowalczyk.tex:638-692`): reducing `Hol(0, 1)`
  to `Hol(a, b)` whenever `a * b ≠ 1`, `(a, b) ≠ (0, 0)`, and arbitrary unary signatures can be
  interpolated on `(a, b)`.
* `theorem_mainBinary` / `theorem_mainBinary_planar` (`Kowalczyk.tex:712-820`): `#P`-hardness
  from any nonsingular symmetric binary recursive gadget with non-root-of-unity eigenvalue ratio
  and non-orthogonal starter.
* `theorem_mainUnary_sharpPHard` / `theorem_mainUnary_planar_sharpPHard`
  (`Kowalczyk.tex:844-877`): `#P`-hardness from any nonsingular unary recursive gadget with
  non-root-of-unity eigenvalue ratio.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Edge-Tag Preparation and Guard Preservation Helpers -/

private theorem gadget1_case2_left {a : ℂ} (ha : a ≠ 0) :
    gadget1Sig a 0 a⁻¹ a = !![2 * a, 1; 1, a⁻¹] := by
  rw [gadget1Sig_eq_mul]
  ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, edgeMat_row_zero, edgeMat_row_one,
      mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, two_mul]

private def ofReg3GraphTag1 (G : Graph) : LabeledReg3Grid :=
  { graph := G, edgeLabels := List.replicate G.edges.length 1, unaryPins := [] }

private def relabelEdges1 (G : LabeledReg3Grid) : LabeledReg3Grid :=
  { graph := G.graph
    edgeLabels := List.replicate G.edgeLabels.length 1
    unaryPins := G.unaryPins }

private theorem isValidLabeledReg3Grid_ofReg3GraphTag1 {G : Graph} (hG : IsReg3Graph G) :
    IsValidLabeledReg3Grid (ofReg3GraphTag1 G) := by
  refine ⟨hG.1, by simp [ofReg3GraphTag1], hG.2.1, (fun _ h => nomatch h), fun v hv => ?_⟩
  simpa [ofReg3GraphTag1] using hG.2.2 v hv

private theorem isPlaneLabeledReg3Grid_ofReg3GraphTag1 {p : Graph × RotationCertificate}
    (hp : IsPlaneReg3 p) :
    IsPlaneLabeledReg3Grid (ofReg3GraphTag1 p.1, p.2) := by
  refine ⟨isValidLabeledReg3Grid_ofReg3GraphTag1 hp.1, ?_⟩
  have hpin : pinGraph (ofReg3GraphTag1 p.1) = p.1 := by
    cases h : pinGraph (ofReg3GraphTag1 p.1)
    have hv := pinGraph_vertices (ofReg3GraphTag1 p.1)
    have he := pinGraph_edges (ofReg3GraphTag1 p.1)
    rw [h] at hv he
    simp only [ofReg3GraphTag1, List.length_nil, List.range_zero, List.map_nil,
      List.append_nil, List.zipIdx_nil] at hv he
    cases hg : p.1; rw [hg] at hv he; dsimp only at hv he; rw [hv, he]
  rw [hpin]; exact hp.2

private theorem isValidLabeledReg3Grid_relabelEdges1 {G : LabeledReg3Grid}
    (hG : IsValidLabeledReg3Grid G) :
    IsValidLabeledReg3Grid (relabelEdges1 G) :=
  ⟨hG.1, by simpa [relabelEdges1] using hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2⟩

private theorem isPlaneLabeledReg3Grid_relabelEdges1 {p : LabeledReg3Grid × RotationCertificate}
    (hp : IsPlaneLabeledReg3Grid p) :
    IsPlaneLabeledReg3Grid (relabelEdges1 p.1, p.2) :=
  ⟨isValidLabeledReg3Grid_relabelEdges1 hp.1, hp.2⟩

private theorem computableInPolyTime_ofReg3GraphTag1 :
    ComputableInPolyTime ofReg3GraphTag1 encGraph encLabeledReg3Grid := by
  unfold ofReg3GraphTag1
  have hEs := encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hLen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  exact encLabeledReg3Grid_mk_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
    (ComputableInPolyTime.replicate hLen (ComputableInPolyTime.const (1 : ℕ)))
    (ComputableInPolyTime.const [])

private theorem computableInPolyTime_relabelEdges1 :
    ComputableInPolyTime relabelEdges1 encLabeledReg3Grid encLabeledReg3Grid := by
  unfold relabelEdges1
  have hG : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph)
      encLabeledReg3Grid encGraph := by fun_prop
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hLen := (ComputableInPolyTime.length encNat).comp hEls
  exact encLabeledReg3Grid_mk_polyTime hG
    (ComputableInPolyTime.replicate hLen (ComputableInPolyTime.const (1 : ℕ))) hPins

private theorem hol3LabeledRaw_ofReg3GraphTag1 (a b : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (h1 : binSigs 1 = edgeSig a b) (G : Graph) :
    hol3LabeledRaw binSigs unarySigs (ofReg3GraphTag1 G) = hol3Raw a 1 b G := by
  rw [hol3LabeledRaw_eq_sum, hol3Raw_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hpin : (∏ k : Fin (ofReg3GraphTag1 G).unaryPins.length,
      let u := unarySigs (ofReg3GraphTag1 G).unaryPins[k.val].2
      unaryWeight (u 0) (u 1)
        (assignAt (ofReg3GraphTag1 G).graph σ (ofReg3GraphTag1 G).unaryPins[k.val].1)) = 1 :=
    Finset.prod_eq_one fun k _ => (Nat.not_lt_zero k.val k.isLt).elim
  rw [hpin, mul_one]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hlab : (ofReg3GraphTag1 G).edgeLabels.getD e.val 0 = 1 := by
    have hlen : e.val < (ofReg3GraphTag1 G).edgeLabels.length := by
      simp only [ofReg3GraphTag1, List.length_replicate]; exact e.isLt
    rw [List.getD_eq_getElem _ _ hlen]
    simp [ofReg3GraphTag1]
  rw [hlab, h1]; rfl

private theorem hol3LabeledRaw_relabelEdges1 {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G)
    (hAll0 : ∀ l ∈ G.edgeLabels, l = 0) (binSigs binSigs' : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (hEq : binSigs' 1 = binSigs 0) :
    hol3LabeledRaw binSigs' unarySigs (relabelEdges1 G) =
      hol3LabeledRaw binSigs unarySigs G := by
  rw [hol3LabeledRaw_eq_sum, hol3LabeledRaw_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
  have hlt : e.val < G.edgeLabels.length := by rw [hG.2.1]; exact e.isLt
  have h0 : G.edgeLabels.getD e.val 0 = 0 := by
    rw [List.getD_eq_getElem _ _ hlt]; exact hAll0 _ (List.getElem_mem hlt)
  have h1 : (relabelEdges1 G).edgeLabels.getD e.val 0 = 1 := by
    rw [List.getD_eq_getElem _ _ (by simp only [relabelEdges1, List.length_replicate]; exact hlt)]
    simp [relabelEdges1]
  rw [h0, h1, hEq]; rfl

private theorem hol3LabeledRaw_unary_congr {G : LabeledReg3Grid} (binSigs : ℕ → SymSig 2)
    {u u' : ℕ → SymSig 1} (hEq : ∀ p ∈ G.unaryPins, u p.2 = u' p.2) :
    hol3LabeledRaw binSigs u G = hol3LabeledRaw binSigs u' G := by
  rw [hol3LabeledRaw_eq_sum, hol3LabeledRaw_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
  rw [hEq _ (List.getElem_mem k.isLt)]

private theorem subdivideEdgeTag_edgeLabels_mem {G : LabeledReg3Grid} {tgt o1 o2 pt l : ℕ}
    (hl : l ∈ (subdivideEdgeTag G tgt o1 o2 pt).edgeLabels) :
    l = o1 ∨ l = o2 ∨ (l ∈ G.edgeLabels ∧ l ≠ tgt) := by
  simp only [subdivideEdgeTag_edgeLabels, List.mem_append, List.mem_map] at hl
  rcases hl with ⟨t, ht, rfl⟩ | hrep
  · by_cases h : t = tgt
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inr ⟨by simpa [h] using ht, by simp [h]⟩)
  · exact Or.inr (Or.inl (List.eq_of_mem_replicate hrep))

private theorem subdivideEdgeTag_unaryPins_mem {G : LabeledReg3Grid} {tgt o1 o2 pt : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (subdivideEdgeTag G tgt o1 o2 pt).unaryPins) :
    p ∈ G.unaryPins ∨ p.2 = pt := by
  simp only [subdivideEdgeTag_unaryPins, List.mem_append, List.mem_map] at hp
  rcases hp with h | ⟨_, _, rfl⟩
  · exact Or.inl h
  · exact Or.inr rfl

private theorem all_edgeLabels_zero_applyGadget3 {G : LabeledReg3Grid}
    (h1 : ∀ l ∈ G.edgeLabels, l = 1) (t1 t2 t3 : ℕ) :
    ∀ l ∈ (applyGadget3 G 1 2 3 4 t1 t2 t3).edgeLabels, l = 0 := by
  intro l hl
  rcases subdivideEdgeTag_edgeLabels_mem hl with rfl | rfl | ⟨hl3, hne4⟩
  · rfl
  · rfl
  · rcases subdivideEdgeTag_edgeLabels_mem hl3 with rfl | rfl | ⟨hl2, hne3⟩
    · rfl
    · exact absurd rfl hne4
    · rcases subdivideEdgeTag_edgeLabels_mem hl2 with rfl | rfl | ⟨hl1, hne2⟩
      · exact absurd rfl hne4
      · rfl
      · rcases subdivideEdgeTag_edgeLabels_mem hl1 with rfl | rfl | ⟨hl0, hne1⟩
        · exact absurd rfl hne2
        · exact absurd rfl hne3
        · exact absurd (h1 l hl0) hne1

private theorem unaryPins_applyGadget3 {G : LabeledReg3Grid} (t1 t2 t3 : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ (applyGadget3 G 1 2 3 4 t1 t2 t3).unaryPins) :
    p ∈ G.unaryPins ∨ p.2 = t1 ∨ p.2 = t2 ∨ p.2 = t3 := by
  rcases subdivideEdgeTag_unaryPins_mem hp with hp3 | h
  · rcases subdivideEdgeTag_unaryPins_mem hp3 with hp2 | h
    · rcases subdivideEdgeTag_unaryPins_mem hp2 with hp1 | h
      · rcases subdivideEdgeTag_unaryPins_mem hp1 with hp0 | h
        · exact Or.inl hp0
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem all_edgeLabels_zero_applyGadget1 {G : LabeledReg3Grid}
    (h1 : ∀ l ∈ G.edgeLabels, l = 1) (t : ℕ) :
    ∀ l ∈ (applyGadget1 G 1 t).edgeLabels, l = 0 := by
  intro l hl
  rcases subdivideEdgeTag_edgeLabels_mem hl with rfl | rfl | ⟨hl0, hne1⟩
  · rfl
  · rfl
  · exact absurd (h1 l hl0) hne1

private theorem unaryPins_applyGadget1 {G : LabeledReg3Grid} (t : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ (applyGadget1 G 1 t).unaryPins) :
    p ∈ G.unaryPins ∨ p.2 = t :=
  subdivideEdgeTag_unaryPins_mem hp

private theorem all_edgeLabels_zero_applyGadget2 {G : LabeledReg3Grid}
    (h1 : ∀ l ∈ G.edgeLabels, l = 1) (t1 t2 : ℕ) :
    ∀ l ∈ (applyGadget2 G 1 2 t1 t2).edgeLabels, l = 0 := by
  intro l hl
  rcases subdivideEdgeTag_edgeLabels_mem hl with rfl | rfl | ⟨hl1, hne2⟩
  · rfl
  · rfl
  · rcases subdivideEdgeTag_edgeLabels_mem hl1 with rfl | rfl | ⟨hl0, hne1⟩
    · exact absurd rfl hne2
    · exact absurd rfl hne2
    · exact absurd (h1 l hl0) hne1

private theorem unaryPins_applyGadget2 {G : LabeledReg3Grid} (t1 t2 : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ (applyGadget2 G 1 2 t1 t2).unaryPins) :
    p ∈ G.unaryPins ∨ p.2 = t1 ∨ p.2 = t2 := by
  rcases subdivideEdgeTag_unaryPins_mem hp with hp1 | h
  · rcases subdivideEdgeTag_unaryPins_mem hp1 with hp0 | h
    · exact Or.inl hp0
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem guardTags_of_all {tags : List ℕ} {G : LabeledReg3Grid}
    (h0 : ∀ l ∈ G.edgeLabels, l = 0) (hp : ∀ p ∈ G.unaryPins, p.2 ∈ tags) :
    guardTags tags G = true :=
  (guardTags_eq_true_iff tags G).mpr ⟨h0, hp⟩

private theorem symSigOfMat_edge (x z : ℂ) :
    symSigOfMat !![x, (1 : ℂ); 1, z] = edgeSig x z := by
  ext i; fin_cases i <;> rfl

/-- Construct the Gadget-3 reduction grid from `Hol(0, 1)` to `Hol(a, b)` + unary tags `[3, 2, 1]`
(Case 1 of `Lemma mainLemma2`). -/
private def gadget3Grid (G : Graph) : LabeledReg3Grid :=
  if isReg3GraphBool G then applyGadget3 (ofReg3GraphTag1 G) 1 2 3 4 1 2 3
  else invalidLabeledReg3Grid

/-- Planar version of `gadget3Grid`. -/
private def gadget3GridPlane (p : Graph × RotationCertificate) :
    LabeledReg3Grid × RotationCertificate :=
  if isPlaneReg3Bool p then applyGadget3Plane (ofReg3GraphTag1 p.1, p.2) 1 2 3 4 1 2 3
  else (invalidLabeledReg3Grid, ⟨[]⟩)

/-- Unary signature map for Case 1 (`a * b ∉ {0, 1, -1}`) of `Lemma mainLemma2`. -/
private noncomputable def uCase1 (a b : ℂ) : ℕ → SymSig 1 :=
  let u0 : ℕ → SymSig 1 := fun _ => ![0, 0]
  let u1 := Function.update u0 1 ![(a * b + 1) / (1 - a * b), -a ^ 2 * (a * b + 1) / (1 - a * b)]
  let u2 := Function.update u1 2 ![-(a ^ 2)⁻¹, b⁻¹ * (1 + a * b)⁻¹]
  Function.update u2 3 ![-b / (a * b - 1), a / (a * b - 1)]

private theorem gadget3Grid_spec {a b : ℂ} (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1)
    (habm1 : a * b ≠ -1) (G : Graph) :
    hol3 0 1 G = hol3LabeledTags [3, 2, 1] (fun _ => edgeSig a b) (uCase1 a b) (gadget3Grid G) := by
  by_cases hG : IsReg3Graph G
  · have hb : isReg3GraphBool G = true := (isReg3GraphBool_eq_true_iff G).mpr hG
    have hV0 := isValidLabeledReg3Grid_ofReg3GraphTag1 hG
    have h1 : ∀ l ∈ (ofReg3GraphTag1 G).edgeLabels, l = 1 :=
      fun _ hl => List.eq_of_mem_replicate hl
    have hV3 : IsValidLabeledReg3Grid (applyGadget3 (ofReg3GraphTag1 G) 1 2 3 4 1 2 3) :=
      isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
        (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
          (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
            (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _ hV0)))
    have hTg : guardTags [3, 2, 1] (applyGadget3 (ofReg3GraphTag1 G) 1 2 3 4 1 2 3) = true :=
      guardTags_of_all (all_edgeLabels_zero_applyGadget3 h1 1 2 3) fun p hp => by
        rcases unaryPins_applyGadget3 1 2 3 hp with h | h | h | h
        · exact nomatch h
        · simp [h]
        · simp [h]
        · simp [h]
    simp only [gadget3Grid, hb, ↓reduceIte]
    rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_valid hV3, hol3_of_isReg3Graph hG]
    rw [hol3LabeledRaw_applyGadget3 a b (-b / (a * b - 1)) (a / (a * b - 1)) (-(a ^ 2)⁻¹)
        (b⁻¹ * (1 + a * b)⁻¹) ((a * b + 1) / (1 - a * b)) (-a ^ 2 * (a * b + 1) / (1 - a * b))
        (fun _ => edgeSig a b) (uCase1 a b) 1 2 3 rfl
        (by simp [uCase1]) (by simp [uCase1]) (by simp [uCase1])
        1 2 3 4 hV0 (by decide) (by decide) (by decide) (by decide)
        (fun l hl => by rw [h1 l hl]; decide) (fun l hl => by rw [h1 l hl]; decide)
        (fun l hl => by rw [h1 l hl]; decide),
      gadget3_case1 hab0 hab1 habm1, symSigOfMat_edge,
      hol3LabeledRaw_ofReg3GraphTag1 0 1 _ _ (by simp)]
  · have hb : isReg3GraphBool G = false :=
      Bool.eq_false_iff.mpr fun h => hG ((isReg3GraphBool_eq_true_iff G).mp h)
    simp only [gadget3Grid, hb, Bool.false_eq_true, ↓reduceIte]
    rw [hol3_of_not_isReg3Graph hG, hol3LabeledTags_invalid]

private theorem gadget3GridPlane_spec {a b : ℂ} (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1)
    (habm1 : a * b ≠ -1) (p : Graph × RotationCertificate) :
    hol3Plane 0 1 p =
      hol3LabeledPlaneTags [3, 2, 1] (fun _ => edgeSig a b) (uCase1 a b) (gadget3GridPlane p) := by
  by_cases hp : IsPlaneReg3 p
  · have hb : isPlaneReg3Bool p = true := (isPlaneReg3Bool_eq_true_iff p).mpr hp
    have hP0 := isPlaneLabeledReg3Grid_ofReg3GraphTag1 hp
    have hP3 := isPlaneLabeledReg3Grid_applyGadget3Plane 1 2 3 4 1 2 3 hP0
    have h1 : ∀ l ∈ (ofReg3GraphTag1 p.1).edgeLabels, l = 1 :=
      fun _ hl => List.eq_of_mem_replicate hl
    have hTg : guardTags [3, 2, 1] (applyGadget3 (ofReg3GraphTag1 p.1) 1 2 3 4 1 2 3) = true :=
      guardTags_of_all (all_edgeLabels_zero_applyGadget3 h1 1 2 3) fun q hq => by
        rcases unaryPins_applyGadget3 1 2 3 hq with h | h | h | h
        · exact nomatch h
        · simp [h]
        · simp [h]
        · simp [h]
    have hFst : (applyGadget3Plane (ofReg3GraphTag1 p.1, p.2) 1 2 3 4 1 2 3).1 =
        applyGadget3 (ofReg3GraphTag1 p.1) 1 2 3 4 1 2 3 := rfl
    simp only [gadget3GridPlane, hb, ↓reduceIte]
    rw [hol3LabeledPlaneTags_of_true (by rw [hFst]; exact hTg),
      hol3LabeledPlane_of_plane hP3, hFst, hol3Plane_of_isPlaneReg3 hp]
    rw [hol3LabeledRaw_applyGadget3 a b (-b / (a * b - 1)) (a / (a * b - 1)) (-(a ^ 2)⁻¹)
        (b⁻¹ * (1 + a * b)⁻¹) ((a * b + 1) / (1 - a * b)) (-a ^ 2 * (a * b + 1) / (1 - a * b))
        (fun _ => edgeSig a b) (uCase1 a b) 1 2 3 rfl
        (by simp [uCase1]) (by simp [uCase1]) (by simp [uCase1])
        1 2 3 4 hP0.1 (by decide) (by decide) (by decide) (by decide)
        (fun l hl => by rw [h1 l hl]; decide) (fun l hl => by rw [h1 l hl]; decide)
        (fun l hl => by rw [h1 l hl]; decide),
      gadget3_case1 hab0 hab1 habm1, symSigOfMat_edge,
      hol3LabeledRaw_ofReg3GraphTag1 0 1 _ _ (by simp)]
  · have hb : isPlaneReg3Bool p = false :=
      Bool.eq_false_iff.mpr fun h => hp ((isPlaneReg3Bool_eq_true_iff p).mp h)
    simp only [gadget3GridPlane, hb, Bool.false_eq_true, ↓reduceIte]
    rw [hol3Plane_of_not_isPlaneReg3 hp, hol3LabeledPlaneTags_invalid]

private theorem computableInPolyTime_gadget3Grid :
    ComputableInPolyTime gadget3Grid encGraph encLabeledReg3Grid :=
  ComputableInPolyTime.ite' computableInPolyTime_isReg3GraphBool
    ((computableInPolyTime_applyGadget3 1 2 3 4 1 2 3).comp computableInPolyTime_ofReg3GraphTag1)
    (ComputableInPolyTime.const invalidLabeledReg3Grid)

private theorem computableInPolyTime_gadget3GridPlane :
    ComputableInPolyTime gadget3GridPlane encGraphRotationCertificate encPlaneLabeledReg3Grid := by
  have h0 : ComputableInPolyTime (fun p : Graph × RotationCertificate =>
      (ofReg3GraphTag1 p.1, p.2)) encGraphRotationCertificate encPlaneLabeledReg3Grid :=
    (computableInPolyTime_ofReg3GraphTag1.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.ite' computableInPolyTime_isPlaneReg3Bool
    ((computableInPolyTime_applyGadget3Plane 1 2 3 4 1 2 3).comp h0)
    (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))

/-! ### `Lemma mainLemma2` (`Kowalczyk.tex:638-692`), General and Planar -/

private theorem peel_list {a b : ℂ}
    (hPeel : ∀ (u : ℕ → SymSig 1) (t : ℕ) (rest : List ℕ) (x y : ℂ),
      BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
        (hol3LabeledTags (t :: rest) (fun _ => edgeSig a b) (Function.update u t ![x, y]))
        (hol3LabeledTags rest (fun _ => edgeSig a b) u))
    (u0 : ℕ → SymSig 1) :
    ∀ (l : List (ℕ × (ℂ × ℂ))),
      BSSOracleReducible ℂ encLabeledReg3Grid encGraph
        (hol3LabeledTags (l.map Prod.fst) (fun _ => edgeSig a b)
          (l.foldr (fun q acc => Function.update acc q.1 ![q.2.1, q.2.2]) u0))
        (hol3 a b)
  | [] => hol3LabeledTags_nil_to_hol3 a b (fun _ => edgeSig a b) u0 rfl
  | (t, x, y) :: rest =>
      (hPeel _ t (rest.map Prod.fst) x y).trans (peel_list hPeel u0 rest)

private theorem peel_list_planar {a b : ℂ}
    (hPeel : ∀ (u : ℕ → SymSig 1) (t : ℕ) (rest : List ℕ) (x y : ℂ),
      BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
        (hol3LabeledPlaneTags (t :: rest) (fun _ => edgeSig a b) (Function.update u t ![x, y]))
        (hol3LabeledPlaneTags rest (fun _ => edgeSig a b) u))
    (u0 : ℕ → SymSig 1) :
    ∀ (l : List (ℕ × (ℂ × ℂ))),
      BSSOracleReducible ℂ encPlaneLabeledReg3Grid encGraphRotationCertificate
        (hol3LabeledPlaneTags (l.map Prod.fst) (fun _ => edgeSig a b)
          (l.foldr (fun q acc => Function.update acc q.1 ![q.2.1, q.2.2]) u0))
        (hol3Plane a b)
  | [] => hol3LabeledPlaneTags_nil_to_hol3Plane a b (fun _ => edgeSig a b) u0 rfl
  | (t, x, y) :: rest =>
      (hPeel _ t (rest.map Prod.fst) x y).trans (peel_list_planar hPeel u0 rest)

/-- **Lemma `mainLemma2`** (`Kowalczyk.tex:638-692`):
If `a * b ≠ 1`, `(a, b) ≠ (0, 0)`, and arbitrary unary signatures can be interpolated on
`Hol(a, b)`, then `Hol(0, 1) ≤_T Hol(a, b)` in the complex BSS oracle model. -/
theorem lemma_mainLemma2 {a b : ℂ} (hab1 : a * b ≠ 1) (hne0 : a ≠ 0 ∨ b ≠ 0)
    (hPeel : ∀ (u : ℕ → SymSig 1) (t : ℕ) (rest : List ℕ) (x y : ℂ),
      BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
        (hol3LabeledTags (t :: rest) (fun _ => edgeSig a b) (Function.update u t ![x, y]))
        (hol3LabeledTags rest (fun _ => edgeSig a b) u)) :
    BSSOracleReducible ℂ encGraph encGraph (hol3 0 1) (hol3 a b) := by
  let u0 : ℕ → SymSig 1 := fun _ => ![0, 0]
  have hstep1 : ∀ (a' b' : ℂ), a' * b' ≠ 0 → a' * b' ≠ 1 → a' * b' ≠ -1 →
      BSSOracleReducible ℂ encGraph encLabeledReg3Grid (hol3 0 1)
        (hol3LabeledTags [3, 2, 1] (fun _ => edgeSig a' b') (uCase1 a' b')) :=
    fun a' b' h0 h1 hm1 =>
      (BSSOracleReducible.refl encLabeledReg3Grid _).preprocess computableInPolyTime_gadget3Grid
        |>.congr_left fun G => (gadget3Grid_spec h0 h1 hm1 G).symm
  have hgad1 : ∀ (a1 b1 a2 b2 θ₀ θ₁ : ℂ) (u : ℕ → SymSig 1) (tags : List ℕ) (tNew : ℕ),
      tNew ∉ tags → gadget1Sig a1 b1 θ₀ θ₁ = !![a2, 1; 1, b2] →
      BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
        (hol3LabeledTags tags (fun _ => edgeSig a2 b2) u)
        (hol3LabeledTags (tNew :: tags) (fun _ => edgeSig a1 b1)
          (Function.update u tNew ![θ₀, θ₁])) := by
    intro a1 b1 a2 b2 θ₀ θ₁ u tags tNew hFresh hSig
    let r : LabeledReg3Grid → LabeledReg3Grid := fun G =>
      if isValidLabeledReg3GridBool G && guardTags tags G then
        applyGadget1 (relabelEdges1 G) 1 tNew
      else invalidLabeledReg3Grid
    have hr : ComputableInPolyTime r encLabeledReg3Grid encLabeledReg3Grid :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_and.comp
          (computableInPolyTime_isValidLabeledReg3GridBool.prod
            (computableInPolyTime_guardTags tags)))
        ((computableInPolyTime_applyGadget1 1 tNew).comp computableInPolyTime_relabelEdges1)
        (ComputableInPolyTime.const invalidLabeledReg3Grid)
    refine (BSSOracleReducible.refl encLabeledReg3Grid _).preprocess hr |>.congr_left fun G => ?_
    by_cases hOk : (isValidLabeledReg3GridBool G && guardTags tags G) = true
    · have hG : IsValidLabeledReg3Grid G :=
        (isValidLabeledReg3GridBool_eq_true_iff G).mp ((Bool.and_eq_true ..).mp hOk).1
      have hTg : guardTags tags G = true := ((Bool.and_eq_true ..).mp hOk).2
      obtain ⟨hAll0, hPins⟩ := (guardTags_eq_true_iff tags G).mp hTg
      have hV1 := isValidLabeledReg3Grid_relabelEdges1 hG
      have hV2 : IsValidLabeledReg3Grid (applyGadget1 (relabelEdges1 G) 1 tNew) :=
        isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _ hV1
      have hTg2 : guardTags (tNew :: tags) (applyGadget1 (relabelEdges1 G) 1 tNew) = true :=
        guardTags_of_all
          (all_edgeLabels_zero_applyGadget1 (fun _ hl => List.eq_of_mem_replicate hl) tNew)
          fun p hp => by
            rcases unaryPins_applyGadget1 tNew hp with h | h
            · exact List.mem_cons_of_mem tNew (hPins p h)
            · simp [h]
      dsimp only [Function.comp_apply, r]; rw [ite_eq_left hOk]
      rw [hol3LabeledTags_of_true hTg, hol3LabeledTags_of_true hTg2,
        hol3Labeled_of_valid hG, hol3Labeled_of_valid hV2]
      rw [hol3LabeledRaw_applyGadget1 a1 b1 θ₀ θ₁ (fun _ => edgeSig a1 b1)
          (Function.update u tNew ![θ₀, θ₁]) tNew rfl (by simp) 1 hV1,
        hSig, symSigOfMat_edge,
        hol3LabeledRaw_relabelEdges1 hG hAll0 (fun _ => edgeSig a2 b2) _ _ (by simp),
        hol3LabeledRaw_unary_congr (u' := u) _ fun p hp =>
          Function.update_of_ne (fun (heq : p.2 = tNew) => hFresh (heq ▸ hPins p hp)) _ _]
    · have hOkF : (isValidLabeledReg3GridBool G && guardTags tags G) = false :=
        Bool.eq_false_iff.mpr hOk
      simp only [Function.comp_apply, r, hOkF, Bool.false_eq_true, ↓reduceIte]
      rw [hol3LabeledTags_invalid]
      by_cases hTg : guardTags tags G = true
      · have hInv : ¬ IsValidLabeledReg3Grid G := fun hG =>
          hOk (by simp [(isValidLabeledReg3GridBool_eq_true_iff G).mpr hG, hTg])
        rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_not_valid hInv]
      · rw [hol3LabeledTags_of_false (Bool.eq_false_iff.mpr hTg)]
  by_cases hab0 : a * b = 0
  · rcases mul_eq_zero.mp hab0 with rfl | rfl
    · have hb : b ≠ 0 := hne0.resolve_left (by simp)
      let a' : ℂ := b⁻¹; let b' : ℂ := 2 * b
      have hab' : a' * b' = 2 := by dsimp [a', b']; field_simp [hb]
      have h1 := hstep1 a' b' (by rw [hab']; norm_num) (by rw [hab']; norm_num)
        (by rw [hab']; norm_num)
      have h2 := hgad1 0 b a' b' b b⁻¹ (uCase1 a' b') [3, 2, 1] 4 (by decide) (gadget1_case2 hb)
      have h3 := peel_list hPeel u0
        [(4, b, b⁻¹), (3, -b' / (a' * b' - 1), a' / (a' * b' - 1)),
         (2, -(a' ^ 2)⁻¹, b'⁻¹ * (1 + a' * b')⁻¹),
         (1, (a' * b' + 1) / (1 - a' * b'), -a' ^ 2 * (a' * b' + 1) / (1 - a' * b'))]
      exact h1.trans (h2.trans h3)
    · have ha : a ≠ 0 := hne0.resolve_right (by simp)
      let a' : ℂ := 2 * a; let b' : ℂ := a⁻¹
      have hab' : a' * b' = 2 := by dsimp [a', b']; field_simp [ha]
      have h1 := hstep1 a' b' (by rw [hab']; norm_num) (by rw [hab']; norm_num)
        (by rw [hab']; norm_num)
      have h2 := hgad1 a 0 a' b' a⁻¹ a (uCase1 a' b') [3, 2, 1] 4 (by decide)
        (gadget1_case2_left ha)
      have h3 := peel_list hPeel u0
        [(4, a⁻¹, a), (3, -b' / (a' * b' - 1), a' / (a' * b' - 1)),
         (2, -(a' ^ 2)⁻¹, b'⁻¹ * (1 + a' * b')⁻¹),
         (1, (a' * b' + 1) / (1 - a' * b'), -a' ^ 2 * (a' * b' + 1) / (1 - a' * b'))]
      exact h1.trans (h2.trans h3)
  · by_cases habm1 : a * b = -1
    · have ha : a ≠ 0 := left_ne_zero_of_mul hab0
      let b1 : ℂ := 5 / (2 * a)
      have hb1 : b1 ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ha)
      let a' : ℂ := b1⁻¹; let b' : ℂ := 2 * b1
      have hab' : a' * b' = 2 := by dsimp [a', b']; field_simp [hb1]
      have h1 := hstep1 a' b' (by rw [hab']; norm_num) (by rw [hab']; norm_num)
        (by rw [hab']; norm_num)
      have h2 := hgad1 0 b1 a' b' b1 b1⁻¹ (uCase1 a' b') [3, 2, 1] 4 (by decide)
        (gadget1_case2 hb1)
      let u4 := Function.update (uCase1 a' b') 4 ![b1, b1⁻¹]
      let u5 := Function.update u4 5 ![1 / (6 * a), -a / 24]
      let u6 := Function.update u5 6 ![-3 / a, a]
      have hgad2 : BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
          (hol3LabeledTags [4, 3, 2, 1] (fun _ => edgeSig 0 b1) u4)
          (hol3LabeledTags [6, 5, 4, 3, 2, 1] (fun _ => edgeSig a b) u6) := by
        let r : LabeledReg3Grid → LabeledReg3Grid := fun G =>
          if isValidLabeledReg3GridBool G && guardTags [4, 3, 2, 1] G then
            applyGadget2 (relabelEdges1 G) 1 2 5 6
          else invalidLabeledReg3Grid
        have hr : ComputableInPolyTime r encLabeledReg3Grid encLabeledReg3Grid :=
          ComputableInPolyTime.ite'
            (ComputableInPolyTime.bool_and.comp
              (computableInPolyTime_isValidLabeledReg3GridBool.prod
                (computableInPolyTime_guardTags [4, 3, 2, 1])))
            ((computableInPolyTime_applyGadget2 1 2 5 6).comp computableInPolyTime_relabelEdges1)
            (ComputableInPolyTime.const invalidLabeledReg3Grid)
        refine (BSSOracleReducible.refl encLabeledReg3Grid _).preprocess hr |>.congr_left
          fun G => ?_
        by_cases hOk : (isValidLabeledReg3GridBool G && guardTags [4, 3, 2, 1] G) = true
        · have hG : IsValidLabeledReg3Grid G :=
            (isValidLabeledReg3GridBool_eq_true_iff G).mp ((Bool.and_eq_true ..).mp hOk).1
          have hTg : guardTags [4, 3, 2, 1] G = true := ((Bool.and_eq_true ..).mp hOk).2
          obtain ⟨hAll0, hPins⟩ := (guardTags_eq_true_iff [4, 3, 2, 1] G).mp hTg
          have hV1 := isValidLabeledReg3Grid_relabelEdges1 hG
          have hV2 : IsValidLabeledReg3Grid (applyGadget2 (relabelEdges1 G) 1 2 5 6) :=
            isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _
              (isValidLabeledReg3Grid_subdivideEdgeTag _ _ _ _ hV1)
          have hTg2 : guardTags [6, 5, 4, 3, 2, 1] (applyGadget2 (relabelEdges1 G) 1 2 5 6) =
              true :=
            guardTags_of_all
              (all_edgeLabels_zero_applyGadget2 (fun _ hl => List.eq_of_mem_replicate hl) 5 6)
              fun p hp => by
                rcases unaryPins_applyGadget2 5 6 hp with h | h | h
                · exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem 5 (hPins p h))
                · simp [h]
                · simp [h]
          dsimp only [Function.comp_apply, r]; rw [ite_eq_left hOk]
          rw [hol3LabeledTags_of_true hTg, hol3LabeledTags_of_true hTg2,
            hol3Labeled_of_valid hG, hol3Labeled_of_valid hV2]
          rw [hol3LabeledRaw_applyGadget2 a b (-3 / a) a (1 / (6 * a)) (-a / 24)
              (fun _ => edgeSig a b) u6 5 6 rfl (by simp [u6, u5]) (by simp [u6]) 1 2 hV1
              (fun l hl => by rw [List.eq_of_mem_replicate hl]; decide),
            gadget2_case3 habm1, symSigOfMat_edge,
            hol3LabeledRaw_relabelEdges1 hG hAll0 (fun _ => edgeSig 0 b1) _ _ (by simp [b1]),
            hol3LabeledRaw_unary_congr (u' := u4) _ fun p hp => by
              have hmem := hPins p hp
              have hne6 : p.2 ≠ 6 := fun h => by rw [h] at hmem; simp at hmem
              have hne5 : p.2 ≠ 5 := fun h => by rw [h] at hmem; simp at hmem
              simp [u6, u5, hne6, hne5]]
        · have hOkF : (isValidLabeledReg3GridBool G && guardTags [4, 3, 2, 1] G) = false :=
            Bool.eq_false_iff.mpr hOk
          simp only [Function.comp_apply, r, hOkF, Bool.false_eq_true, ↓reduceIte]
          rw [hol3LabeledTags_invalid]
          by_cases hTg : guardTags [4, 3, 2, 1] G = true
          · have hInv : ¬ IsValidLabeledReg3Grid G := fun hG =>
              hOk (by simp [(isValidLabeledReg3GridBool_eq_true_iff G).mpr hG, hTg])
            rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_not_valid hInv]
          · rw [hol3LabeledTags_of_false (Bool.eq_false_iff.mpr hTg)]
      have h3 := peel_list hPeel u0
        [(6, -3 / a, a), (5, 1 / (6 * a), -a / 24), (4, b1, b1⁻¹),
         (3, -b' / (a' * b' - 1), a' / (a' * b' - 1)),
         (2, -(a' ^ 2)⁻¹, b'⁻¹ * (1 + a' * b')⁻¹),
         (1, (a' * b' + 1) / (1 - a' * b'), -a' ^ 2 * (a' * b' + 1) / (1 - a' * b'))]
      exact h1.trans (h2.trans (hgad2.trans h3))
    · have h1 := hstep1 a b hab0 hab1 habm1
      have h2 := peel_list hPeel u0
        [(3, -b / (a * b - 1), a / (a * b - 1)), (2, -(a ^ 2)⁻¹, b⁻¹ * (1 + a * b)⁻¹),
         (1, (a * b + 1) / (1 - a * b), -a ^ 2 * (a * b + 1) / (1 - a * b))]
      exact h1.trans h2

/-- Planar version of `lemma_mainLemma2`: `hol3Plane 0 1 ≤_T hol3Plane a b`. -/
theorem lemma_mainLemma2_planar {a b : ℂ} (hab1 : a * b ≠ 1) (hne0 : a ≠ 0 ∨ b ≠ 0)
    (hPeel : ∀ (u : ℕ → SymSig 1) (t : ℕ) (rest : List ℕ) (x y : ℂ),
      BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
        (hol3LabeledPlaneTags (t :: rest) (fun _ => edgeSig a b) (Function.update u t ![x, y]))
        (hol3LabeledPlaneTags rest (fun _ => edgeSig a b) u)) :
    BSSOracleReducible ℂ encGraphRotationCertificate encGraphRotationCertificate
      (hol3Plane 0 1) (hol3Plane a b) := by
  let u0 : ℕ → SymSig 1 := fun _ => ![0, 0]
  have hstep1 : ∀ (a' b' : ℂ), a' * b' ≠ 0 → a' * b' ≠ 1 → a' * b' ≠ -1 →
      BSSOracleReducible ℂ encGraphRotationCertificate encPlaneLabeledReg3Grid (hol3Plane 0 1)
        (hol3LabeledPlaneTags [3, 2, 1] (fun _ => edgeSig a' b') (uCase1 a' b')) :=
    fun a' b' h0 h1 hm1 =>
      (BSSOracleReducible.refl encPlaneLabeledReg3Grid _).preprocess
        computableInPolyTime_gadget3GridPlane |>.congr_left fun p =>
          (gadget3GridPlane_spec h0 h1 hm1 p).symm
  have hRelPlane : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => (relabelEdges1 p.1, p.2))
      encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
    (computableInPolyTime_relabelEdges1.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hgad1 : ∀ (a1 b1 a2 b2 θ₀ θ₁ : ℂ) (u : ℕ → SymSig 1) (tags : List ℕ) (tNew : ℕ),
      tNew ∉ tags → gadget1Sig a1 b1 θ₀ θ₁ = !![a2, 1; 1, b2] →
      BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
        (hol3LabeledPlaneTags tags (fun _ => edgeSig a2 b2) u)
        (hol3LabeledPlaneTags (tNew :: tags) (fun _ => edgeSig a1 b1)
          (Function.update u tNew ![θ₀, θ₁])) := by
    intro a1 b1 a2 b2 θ₀ θ₁ u tags tNew hFresh hSig
    let r : LabeledReg3Grid × RotationCertificate → LabeledReg3Grid × RotationCertificate :=
      fun p => if isPlaneLabeledReg3GridBool p && guardTags tags p.1 then
        applyGadget1Plane (relabelEdges1 p.1, p.2) 1 tNew
      else (invalidLabeledReg3Grid, ⟨[]⟩)
    have hr : ComputableInPolyTime r encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_and.comp
          (computableInPolyTime_isPlaneLabeledReg3GridBool.prod
            ((computableInPolyTime_guardTags tags).comp (ComputableInPolyTime.fst _ _))))
        ((computableInPolyTime_applyGadget1Plane 1 tNew).comp hRelPlane)
        (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))
    refine (BSSOracleReducible.refl encPlaneLabeledReg3Grid _).preprocess hr |>.congr_left
      fun p => ?_
    by_cases hOk : (isPlaneLabeledReg3GridBool p && guardTags tags p.1) = true
    · have hp : IsPlaneLabeledReg3Grid p :=
        (isPlaneLabeledReg3GridBool_eq_true_iff p).mp ((Bool.and_eq_true ..).mp hOk).1
      have hTg : guardTags tags p.1 = true := ((Bool.and_eq_true ..).mp hOk).2
      obtain ⟨hAll0, hPins⟩ := (guardTags_eq_true_iff tags p.1).mp hTg
      have hP1 := isPlaneLabeledReg3Grid_relabelEdges1 hp
      have hP2 := isPlaneLabeledReg3Grid_applyGadget1Plane 1 tNew hP1
      have hFst : (applyGadget1Plane (relabelEdges1 p.1, p.2) 1 tNew).1 =
          applyGadget1 (relabelEdges1 p.1) 1 tNew := rfl
      have hTg2 : guardTags (tNew :: tags) (applyGadget1 (relabelEdges1 p.1) 1 tNew) = true :=
        guardTags_of_all
          (all_edgeLabels_zero_applyGadget1 (fun _ hl => List.eq_of_mem_replicate hl) tNew)
          fun q hq => by
            rcases unaryPins_applyGadget1 tNew hq with h | h
            · exact List.mem_cons_of_mem tNew (hPins q h)
            · simp [h]
      dsimp only [Function.comp_apply, r]; rw [ite_eq_left hOk]
      rw [hol3LabeledPlaneTags_of_true hTg,
        hol3LabeledPlaneTags_of_true (by rw [hFst]; exact hTg2),
        hol3LabeledPlane_of_plane hp, hol3LabeledPlane_of_plane hP2, hFst]
      rw [hol3LabeledRaw_applyGadget1 a1 b1 θ₀ θ₁ (fun _ => edgeSig a1 b1)
          (Function.update u tNew ![θ₀, θ₁]) tNew rfl (by simp) 1 hP1.1,
        hSig, symSigOfMat_edge,
        hol3LabeledRaw_relabelEdges1 hp.1 hAll0 (fun _ => edgeSig a2 b2) _ _ (by simp),
        hol3LabeledRaw_unary_congr (u' := u) _ fun q hq =>
          Function.update_of_ne (fun (heq : q.2 = tNew) => hFresh (heq ▸ hPins q hq)) _ _]
    · have hOkF : (isPlaneLabeledReg3GridBool p && guardTags tags p.1) = false :=
        Bool.eq_false_iff.mpr hOk
      simp only [Function.comp_apply, r, hOkF, Bool.false_eq_true, ↓reduceIte]
      rw [hol3LabeledPlaneTags_invalid]
      by_cases hTg : guardTags tags p.1 = true
      · have hInv : ¬ IsPlaneLabeledReg3Grid p := fun hp =>
          hOk (by simp [(isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp, hTg])
        rw [hol3LabeledPlaneTags_of_true hTg, hol3LabeledPlane_of_not_plane hInv]
      · rw [hol3LabeledPlaneTags_of_false (Bool.eq_false_iff.mpr hTg)]
  by_cases hab0 : a * b = 0
  · rcases mul_eq_zero.mp hab0 with rfl | rfl
    · have hb : b ≠ 0 := hne0.resolve_left (by simp)
      let a' : ℂ := b⁻¹; let b' : ℂ := 2 * b
      have hab' : a' * b' = 2 := by dsimp [a', b']; field_simp [hb]
      have h1 := hstep1 a' b' (by rw [hab']; norm_num) (by rw [hab']; norm_num)
        (by rw [hab']; norm_num)
      have h2 := hgad1 0 b a' b' b b⁻¹ (uCase1 a' b') [3, 2, 1] 4 (by decide) (gadget1_case2 hb)
      have h3 := peel_list_planar hPeel u0
        [(4, b, b⁻¹), (3, -b' / (a' * b' - 1), a' / (a' * b' - 1)),
         (2, -(a' ^ 2)⁻¹, b'⁻¹ * (1 + a' * b')⁻¹),
         (1, (a' * b' + 1) / (1 - a' * b'), -a' ^ 2 * (a' * b' + 1) / (1 - a' * b'))]
      exact h1.trans (h2.trans h3)
    · have ha : a ≠ 0 := hne0.resolve_right (by simp)
      let a' : ℂ := 2 * a; let b' : ℂ := a⁻¹
      have hab' : a' * b' = 2 := by dsimp [a', b']; field_simp [ha]
      have h1 := hstep1 a' b' (by rw [hab']; norm_num) (by rw [hab']; norm_num)
        (by rw [hab']; norm_num)
      have h2 := hgad1 a 0 a' b' a⁻¹ a (uCase1 a' b') [3, 2, 1] 4 (by decide)
        (gadget1_case2_left ha)
      have h3 := peel_list_planar hPeel u0
        [(4, a⁻¹, a), (3, -b' / (a' * b' - 1), a' / (a' * b' - 1)),
         (2, -(a' ^ 2)⁻¹, b'⁻¹ * (1 + a' * b')⁻¹),
         (1, (a' * b' + 1) / (1 - a' * b'), -a' ^ 2 * (a' * b' + 1) / (1 - a' * b'))]
      exact h1.trans (h2.trans h3)
  · by_cases habm1 : a * b = -1
    · have ha : a ≠ 0 := left_ne_zero_of_mul hab0
      let b1 : ℂ := 5 / (2 * a)
      have hb1 : b1 ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ha)
      let a' : ℂ := b1⁻¹; let b' : ℂ := 2 * b1
      have hab' : a' * b' = 2 := by dsimp [a', b']; field_simp [hb1]
      have h1 := hstep1 a' b' (by rw [hab']; norm_num) (by rw [hab']; norm_num)
        (by rw [hab']; norm_num)
      have h2 := hgad1 0 b1 a' b' b1 b1⁻¹ (uCase1 a' b') [3, 2, 1] 4 (by decide)
        (gadget1_case2 hb1)
      let u4 := Function.update (uCase1 a' b') 4 ![b1, b1⁻¹]
      let u5 := Function.update u4 5 ![1 / (6 * a), -a / 24]
      let u6 := Function.update u5 6 ![-3 / a, a]
      have hgad2 : BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
          (hol3LabeledPlaneTags [4, 3, 2, 1] (fun _ => edgeSig 0 b1) u4)
          (hol3LabeledPlaneTags [6, 5, 4, 3, 2, 1] (fun _ => edgeSig a b) u6) := by
        let r : LabeledReg3Grid × RotationCertificate → LabeledReg3Grid × RotationCertificate :=
          fun p => if isPlaneLabeledReg3GridBool p && guardTags [4, 3, 2, 1] p.1 then
            applyGadget2Plane (relabelEdges1 p.1, p.2) 1 2 5 6
          else (invalidLabeledReg3Grid, ⟨[]⟩)
        have hr : ComputableInPolyTime r encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
          ComputableInPolyTime.ite'
            (ComputableInPolyTime.bool_and.comp
              (computableInPolyTime_isPlaneLabeledReg3GridBool.prod
                ((computableInPolyTime_guardTags [4, 3, 2, 1]).comp
                  (ComputableInPolyTime.fst _ _))))
            ((computableInPolyTime_applyGadget2Plane 1 2 5 6).comp hRelPlane)
            (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))
        refine (BSSOracleReducible.refl encPlaneLabeledReg3Grid _).preprocess hr |>.congr_left
          fun p => ?_
        by_cases hOk : (isPlaneLabeledReg3GridBool p && guardTags [4, 3, 2, 1] p.1) = true
        · have hp : IsPlaneLabeledReg3Grid p :=
            (isPlaneLabeledReg3GridBool_eq_true_iff p).mp ((Bool.and_eq_true ..).mp hOk).1
          have hTg : guardTags [4, 3, 2, 1] p.1 = true := ((Bool.and_eq_true ..).mp hOk).2
          obtain ⟨hAll0, hPins⟩ := (guardTags_eq_true_iff [4, 3, 2, 1] p.1).mp hTg
          have hP1 := isPlaneLabeledReg3Grid_relabelEdges1 hp
          have hP2 := isPlaneLabeledReg3Grid_applyGadget2Plane 1 2 5 6 hP1
          have hFst : (applyGadget2Plane (relabelEdges1 p.1, p.2) 1 2 5 6).1 =
              applyGadget2 (relabelEdges1 p.1) 1 2 5 6 := rfl
          have hTg2 : guardTags [6, 5, 4, 3, 2, 1] (applyGadget2 (relabelEdges1 p.1) 1 2 5 6) =
              true :=
            guardTags_of_all
              (all_edgeLabels_zero_applyGadget2 (fun _ hl => List.eq_of_mem_replicate hl) 5 6)
              fun q hq => by
                rcases unaryPins_applyGadget2 5 6 hq with h | h | h
                · exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem 5 (hPins q h))
                · simp [h]
                · simp [h]
          dsimp only [Function.comp_apply, r]; rw [ite_eq_left hOk]
          rw [hol3LabeledPlaneTags_of_true hTg,
            hol3LabeledPlaneTags_of_true (by rw [hFst]; exact hTg2),
            hol3LabeledPlane_of_plane hp, hol3LabeledPlane_of_plane hP2, hFst]
          rw [hol3LabeledRaw_applyGadget2 a b (-3 / a) a (1 / (6 * a)) (-a / 24)
              (fun _ => edgeSig a b) u6 5 6 rfl (by simp [u6, u5]) (by simp [u6]) 1 2 hP1.1
              (fun l hl => by rw [List.eq_of_mem_replicate hl]; decide),
            gadget2_case3 habm1, symSigOfMat_edge,
            hol3LabeledRaw_relabelEdges1 hp.1 hAll0 (fun _ => edgeSig 0 b1) _ _ (by simp [b1]),
            hol3LabeledRaw_unary_congr (u' := u4) _ fun q hq => by
              have hmem := hPins q hq
              have hne6 : q.2 ≠ 6 := fun h => by rw [h] at hmem; simp at hmem
              have hne5 : q.2 ≠ 5 := fun h => by rw [h] at hmem; simp at hmem
              simp [u6, u5, hne6, hne5]]
        · have hOkF : (isPlaneLabeledReg3GridBool p && guardTags [4, 3, 2, 1] p.1) = false :=
            Bool.eq_false_iff.mpr hOk
          simp only [Function.comp_apply, r, hOkF, Bool.false_eq_true, ↓reduceIte]
          rw [hol3LabeledPlaneTags_invalid]
          by_cases hTg : guardTags [4, 3, 2, 1] p.1 = true
          · have hInv : ¬ IsPlaneLabeledReg3Grid p := fun hp =>
              hOk (by simp [(isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp, hTg])
            rw [hol3LabeledPlaneTags_of_true hTg, hol3LabeledPlane_of_not_plane hInv]
          · rw [hol3LabeledPlaneTags_of_false (Bool.eq_false_iff.mpr hTg)]
      have h3 := peel_list_planar hPeel u0
        [(6, -3 / a, a), (5, 1 / (6 * a), -a / 24), (4, b1, b1⁻¹),
         (3, -b' / (a' * b' - 1), a' / (a' * b' - 1)),
         (2, -(a' ^ 2)⁻¹, b'⁻¹ * (1 + a' * b')⁻¹),
         (1, (a' * b' + 1) / (1 - a' * b'), -a' ^ 2 * (a' * b' + 1) / (1 - a' * b'))]
      exact h1.trans (h2.trans (hgad2.trans h3))
    · have h1 := hstep1 a b hab0 hab1 habm1
      have h2 := peel_list_planar hPeel u0
        [(3, -b / (a * b - 1), a / (a * b - 1)), (2, -(a ^ 2)⁻¹, b⁻¹ * (1 + a * b)⁻¹),
         (1, (a * b + 1) / (1 - a * b), -a ^ 2 * (a * b + 1) / (1 - a * b))]
      exact h1.trans h2

/-! ### `Theorem mainBinary` (`Kowalczyk.tex:712-820`), General and Planar -/

private theorem iInf_fin_three_eq {α : Type*} [CompleteLattice α] (f : Fin 3 → α) :
    (⨅ r : Fin 3, f r) = f 0 ⊓ f 1 ⊓ f 2 := by
  apply le_antisymm
  · exact le_inf (le_inf (iInf_le f 0) (iInf_le f 1)) (iInf_le f 2)
  · refine le_iInf fun r => ?_
    fin_cases r
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right

/-- **Theorem `mainBinary`** (`Kowalczyk.tex:712-820`, planar):
If `a * b ≠ 1`, `a³ ≠ b³`, and `S` is a valid planar symmetric binary recursive gadget whose
recurrence matrix `M` is nonsingular with two eigenvalues whose ratio is not a root of unity and
such that the starter `[a, 1, b]ᵀ` is not orthogonal to any row eigenvector of `M`, then
`hol3Plane a b` is `#P`-hard. -/
theorem theorem_mainBinary_planar {a b : ℂ} (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawBinaryStep} (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S)
    (hM : IsUnit (binaryStepMat a b S).det) {α β : ℂ}
    (hα : (binaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (binaryStepMat a b S).charpoly.IsRoot β)
    (hRatio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (hNonOrth : ∀ (v : Fin 3 → ℂ) (μ : ℂ), v ≠ 0 →
      v ᵥ* binaryStepMat a b S = μ • v → v ⬝ᵥ starterVec a b ≠ 0) :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane a b) := by
  have hne0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hcube (by simp [h.1, h.2])
  obtain ⟨hs, hNoEig⟩ := not_colEigenvector_pow_of_eigenvalue_ratio hM hα hβ hRatio hNonOrth
  refine hol3Plane_zero_one_sharpPHard.trans (lemma_mainLemma2_planar hab1 hne0 ?_)
  intro u t rest x y
  by_cases hab0 : a * b = 0
  · obtain ⟨hr1, hr2, hr3, hinter⟩ := finisher_triple_ab_eq_zero hab0 hcube
    refine lemma_mainLemma_planar_tags a b hS hSym true (fun _ => edgeSig a b) u t rest x y rfl
      hM hs hNoEig (fun r => by fin_cases r <;> assumption) ?_
    rw [iInf_fin_three_eq]; exact hinter
  · obtain ⟨hr1, hr2, hr3, hinter⟩ := finisher_triple_ab_ne_zero hab0 hab1 hcube
    refine lemma_mainLemma_planar_tags a b hS hSym false (fun _ => edgeSig a b) u t rest x y rfl
      hM hs hNoEig (fun r => match r with | 0 => hr1 | 1 => hr2 | 2 => by simpa [sq] using hr3) ?_
    rw [iInf_fin_three_eq]; simpa [sq] using hinter

/-- **Theorem `mainBinary`** (`Kowalczyk.tex:712-820`, general 3-regular multigraphs). -/
theorem theorem_mainBinary {a b : ℂ} (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawBinaryStep} (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S)
    (hM : IsUnit (binaryStepMat a b S).det) {α β : ℂ}
    (hα : (binaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (binaryStepMat a b S).charpoly.IsRoot β)
    (hRatio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (hNonOrth : ∀ (v : Fin 3 → ℂ) (μ : ℂ), v ≠ 0 →
      v ᵥ* binaryStepMat a b S = μ • v → v ⬝ᵥ starterVec a b ≠ 0) :
    BSSSharpPHard encGraph (hol3 a b) := by
  have hne0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hcube (by simp [h.1, h.2])
  obtain ⟨hs, hNoEig⟩ := not_colEigenvector_pow_of_eigenvalue_ratio hM hα hβ hRatio hNonOrth
  refine hol3_zero_one_sharpPHard.trans (lemma_mainLemma2 hab1 hne0 ?_)
  intro u t rest x y
  by_cases hab0 : a * b = 0
  · obtain ⟨hr1, hr2, hr3, hinter⟩ := finisher_triple_ab_eq_zero hab0 hcube
    refine lemma_mainLemma_tags a b hS hSym true (fun _ => edgeSig a b) u t rest x y rfl
      hM hs hNoEig (fun r => by fin_cases r <;> assumption) ?_
    rw [iInf_fin_three_eq]; exact hinter
  · obtain ⟨hr1, hr2, hr3, hinter⟩ := finisher_triple_ab_ne_zero hab0 hab1 hcube
    refine lemma_mainLemma_tags a b hS hSym false (fun _ => edgeSig a b) u t rest x y rfl
      hM hs hNoEig (fun r => match r with | 0 => hr1 | 1 => hr2 | 2 => by simpa [sq] using hr3) ?_
    rw [iInf_fin_three_eq]; simpa [sq] using hinter

/-! ### `Theorem mainUnary` (`Kowalczyk.tex:844-877`), General and Planar -/

/-- **Theorem `mainUnary`** (`Kowalczyk.tex:844-877`, planar):
If `a * b ≠ 1`, `a³ ≠ b³`, and `S` is a valid planar unary recursive gadget whose `2 × 2`
recurrence matrix is nonsingular with eigenvalue ratio not a root of unity, then `hol3Plane a b`
is `#P`-hard. -/
theorem theorem_mainUnary_planar_sharpPHard {a b : ℂ} (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hRatio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane a b) := by
  have hne0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hcube (by simp [h.1, h.2])
  exact hol3Plane_zero_one_sharpPHard.trans (lemma_mainLemma2_planar hab1 hne0
    fun u t rest x y => theorem_mainUnary_planar_tags a b hab1 hcube hS
      (fun _ => edgeSig a b) u t rest x y rfl hdet hα hβ hRatio)

/-- **Theorem `mainUnary`** (`Kowalczyk.tex:844-877`, general 3-regular multigraphs). -/
theorem theorem_mainUnary_sharpPHard {a b : ℂ} (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hRatio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    BSSSharpPHard encGraph (hol3 a b) := by
  have hne0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hcube (by simp [h.1, h.2])
  exact hol3_zero_one_sharpPHard.trans (lemma_mainLemma2 hab1 hne0
    fun u t rest x y => theorem_mainUnary_tags a b hab1 hcube hS
      (fun _ => edgeSig a b) u t rest x y rfl hdet hα hβ hRatio)

/-- Convenience wrapper for `theorem_mainUnary_planar_sharpPHard` from
`HasDistinctNormNonzeroEigs`. -/
theorem theorem_mainUnary_planar_of_distinctNorm {a b : ℂ} (hab1 : a * b ≠ 1)
    (hcube : a ^ 3 ≠ b ^ 3) {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (hE : HasDistinctNormNonzeroEigs (unaryStepMat a b S)) :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane a b) := by
  obtain ⟨hdet, α, β, hα, hβ, hnorm⟩ := hE
  have hα0 : α ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hα; exact hdet (by simpa using hα)
  have hβ0 : β ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hβ; exact hdet (by simpa using hβ)
  exact theorem_mainUnary_planar_sharpPHard hab1 hcube hS hdet hα hβ
    (ratio_not_root_of_unity_of_norm_ne hα0 hβ0 hnorm)

/-- Convenience wrapper for `theorem_mainUnary_sharpPHard` from `HasDistinctNormNonzeroEigs`. -/
theorem theorem_mainUnary_of_distinctNorm {a b : ℂ} (hab1 : a * b ≠ 1)
    (hcube : a ^ 3 ≠ b ^ 3) {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (hE : HasDistinctNormNonzeroEigs (unaryStepMat a b S)) :
    BSSSharpPHard encGraph (hol3 a b) := by
  obtain ⟨hdet, α, β, hα, hβ, hnorm⟩ := hE
  have hα0 : α ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hα; exact hdet (by simpa using hα)
  have hβ0 : β ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hβ; exact hdet (by simpa using hβ)
  exact theorem_mainUnary_sharpPHard hab1 hcube hS hdet hα hβ
    (ratio_not_root_of_unity_of_norm_ne hα0 hβ0 hnorm)

/-- Dropping the rotation certificate reduces `hol3Plane a b` to `hol3 a b`, so `#P`-hardness of
`hol3Plane a b` implies `#P`-hardness of `hol3 a b`. -/
theorem bssSharpPHard_hol3_of_hol3Plane {a b : ℂ}
    (hPlane : BSSSharpPHard encGraphRotationCertificate (hol3Plane a b)) :
    BSSSharpPHard encGraph (hol3 a b) := by
  refine hPlane.trans (BSSOracleReducible.of_scaled_const_prod_query [] isPlaneReg3Bool
    (fun _ => []) Prod.fst computableInPolyTime_isPlaneReg3Bool (ComputableInPolyTime.const [])
    (ComputableInPolyTime.fst encGraph encRotationCertificate) (fun _ _ _ h => nomatch h)
    fun p => ?_)
  dsimp only [List.foldl_nil, one_mul]
  by_cases hp : IsPlaneReg3 p
  · have hb : isPlaneReg3Bool p = true := (isPlaneReg3Bool_eq_true_iff p).mpr hp
    rw [hol3Plane_of_isPlaneReg3 hp, hol3_of_isReg3Graph hp.1, ite_eq_left hb, one_mul]
  · have hb : isPlaneReg3Bool p = false :=
      Bool.eq_false_iff.mpr fun h => hp ((isPlaneReg3Bool_eq_true_iff p).mp h)
    rw [hol3Plane_of_not_isPlaneReg3 hp, ite_eq_right (by simp [hb])]

end Papers.arxiv_1001_0464
