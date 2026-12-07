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

public import Papers.arxiv_1001_0464.FKTKasteleynCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Dual Spanning-Forest Kasteleyn Orientation

Constructs a Kasteleyn orientation `kasteleynOrient H c : List Bool` for any rotation system
`(H, c)` in deterministic polynomial time by:

1. Computing canonical minimum-index face representatives (`faceOfDart`, `faceMapList`,
   `faceRepsList`) from `faceTable H c` and `orbitBool`.
2. Growing a dual spanning forest (`dualForestStep`, `dualForest`) in `|faceReps|` iterations,
   prepending each newly discovered `(fChild, e)` edge in leaves-first order.
3. Folding `orientStep` over the tree-edge list starting from `List.replicate |E| false`,
   flipping edge `e` whenever `fChild` has even clockwise agreement parity.

Exports `isKasteleynOrientation_kasteleynOrient` and `computableInPolyTime_kasteleynOrient`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM

/-! ### Canonical Face Representatives and Dual Spanning Forest -/

/-- Minimum dart index in the same face cycle as dart `i` under face table `ft`. -/
@[expose] def faceOfDart (n2 : ℕ) (ft : List ℕ) (i : ℕ) : ℕ :=
  (List.range n2).findIdx (fun j => orbitBool n2 ft i j)

/-- Table mapping each dart index `0 .. 2*|E|-1` to its canonical face representative. -/
@[expose] def faceMapList (H : Graph) (c : RotationCertificate) : List ℕ :=
  let n2 := 2 * H.edges.length
  let ft := faceTable H c
  (List.range n2).map (faceOfDart n2 ft)

/-- Deduplicated list of canonical face representatives of `(H, c)`. -/
@[expose] def faceRepsList (H : Graph) (c : RotationCertificate) : List ℕ :=
  let n2 := 2 * H.edges.length
  let ft := faceTable H c
  (List.range n2).filter (fun i => decide (faceOfDart n2 ft i = i))

/-- One greedy step growing a dual spanning forest `(visitedFaces, leavesFirstTreeEdges)`. -/
@[expose] def dualForestStep (m : ℕ) (faceMap faceReps : List ℕ)
    (st : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  let vis := st.1
  let tree := st.2
  let e := (List.range m).findIdx fun e =>
    let in0 := vis.any fun y => decide (y = faceMap.getD (2 * e) 0)
    let in1 := vis.any fun y => decide (y = faceMap.getD (2 * e + 1) 0)
    in0 != in1
  if e < m then
    let f0 := faceMap.getD (2 * e) 0
    let f1 := faceMap.getD (2 * e + 1) 0
    let in0 := vis.any fun y => decide (y = f0)
    let fChild := if in0 then f1 else f0
    (fChild :: vis, (fChild, e) :: tree)
  else
    let idx := faceReps.findIdx fun f => !(vis.any fun y => decide (y = f))
    if idx < faceReps.length then
      (faceReps.getD idx 0 :: vis, tree)
    else st

/-- Leaves-first list of `(fChild, edgeIdx)` pairs forming a dual spanning forest of `(H, c)`. -/
@[expose] def dualForest (H : Graph) (c : RotationCertificate) : List (ℕ × ℕ) :=
  let m := H.edges.length
  let fmap := faceMapList H c
  let freps := faceRepsList H c
  ((dualForestStep m fmap freps)^[freps.length] ([], [])).2

/-- Accumulate clockwise agreement parity of face `f` over edge `e` under orientation `orient`. -/
@[expose] def faceParityStep (faceMap : List ℕ) (orient : List Bool) (f : ℕ)
    (acc : Bool) (e : ℕ) : Bool :=
  let b := orient.getD e false
  let a0 := decide (faceMap.getD (2 * e) 0 = f) && !b
  let a1 := decide (faceMap.getD (2 * e + 1) 0 = f) && b
  acc ^^ a0 ^^ a1

/-- Executable clockwise orientation parity of face `f` (`true` iff odd). -/
@[expose] def faceParityBool (m : ℕ) (faceMap : List ℕ) (orient : List Bool) (f : ℕ) : Bool :=
  (List.range m).foldl (faceParityStep faceMap orient f) false

/-- Flip edge `pair.2` in `orient` iff face `pair.1` currently has even clockwise parity. -/
@[expose] def orientStep (m : ℕ) (faceMap : List ℕ) (orient : List Bool)
    (pair : ℕ × ℕ) : List Bool :=
  if faceParityBool m faceMap orient pair.1 then orient
  else orient.zipIdx.map fun q => if q.2 = pair.2 then !q.1 else q.1

/-- Polynomial-time Kasteleyn orientation of `(H, c)` as a `List Bool` of length `|E|`. -/
@[expose] def kasteleynOrient (H : Graph) (c : RotationCertificate) : List Bool :=
  let m := H.edges.length
  let fmap := faceMapList H c
  (dualForest H c).foldl (orientStep m fmap) (List.replicate m false)

theorem kasteleynOrient_length (H : Graph) (c : RotationCertificate) :
    (kasteleynOrient H c).length = H.edges.length := by
  have hstep : ∀ (l : List (ℕ × ℕ)) (o : List Bool),
      (l.foldl (orientStep H.edges.length (faceMapList H c)) o).length = o.length := by
    intro l
    induction l with
    | nil => intro o; rfl
    | cons p ps ih =>
        intro o
        rw [List.foldl_cons, ih]
        unfold orientStep
        split_ifs <;> simp
  unfold kasteleynOrient
  rw [hstep, List.length_replicate]

/-! ### Correctness of `faceOfDart`, `faceParityBool`, `dualForest`, and `kasteleynOrient` -/

private theorem faceOfDart_le (n2 : ℕ) (ft : List ℕ) (i : ℕ) :
    faceOfDart n2 ft i ≤ n2 := by
  unfold faceOfDart
  have h := List.findIdx_le_length (p := fun j => orbitBool n2 ft i j) (xs := List.range n2)
  simpa using h

private theorem faceOfDart_spec {H : Graph} {c : RotationCertificate}
    (hrot : verifyRotation H c = true) (d : Dart H) :
    let n2 := 2 * H.edges.length
    let ft := faceTable H c
    let r := decode H c hrot
    let f := faceOfDart n2 ft d.index
    ∃ hf : f < n2,
      r.faceNext.SameCycle d ((Dart.indexEquiv H).symm ⟨f, hf⟩) ∧
      ∀ d' : Dart H, r.faceNext.SameCycle d d' → f ≤ d'.index := by
  intro n2 ft r f
  have hft : ∀ a : Dart H, ft.getD a.index 0 = (r.faceNext a).index := getD_faceTable hrot
  have horb : ∀ a b : Dart H, orbitBool n2 ft a.index b.index = true ↔ r.faceNext.SameCycle a b :=
    fun a b => orbitBool_eq_true_iff r.faceNext ft hft a b
  have hex : ∃ x ∈ List.range n2, orbitBool n2 ft d.index x = true :=
    ⟨d.index, List.mem_range.mpr (Dart.indexEquiv H d).isLt, (horb d d).mpr .rfl⟩
  have hlt : f < n2 := by
    simpa [f, faceOfDart] using List.findIdx_lt_length_of_exists hex
  have hget : orbitBool n2 ft d.index ((List.range n2)[f]'(by simpa using hlt)) = true :=
    List.findIdx_getElem (w := by simpa [f, faceOfDart] using hlt)
  simp only [List.getElem_range] at hget
  let df : Dart H := (Dart.indexEquiv H).symm ⟨f, hlt⟩
  have hdf_idx : df.index = f := congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply ⟨f, hlt⟩)
  refine ⟨hlt, (horb d df).mp (by rwa [hdf_idx]), fun d' hsc => ?_⟩
  by_contra hlt'
  have hlt_f : d'.index < f := by omega
  have hfalse : orbitBool n2 ft d.index ((List.range n2)[d'.index]'(by
      simp only [List.length_range]; exact (Dart.indexEquiv H d').isLt)) = false :=
    List.not_of_lt_findIdx hlt_f
  simp only [List.getElem_range] at hfalse
  exact absurd (((horb d d').mpr hsc).symm.trans hfalse) (by decide)

private theorem faceOfDart_eq_iff {H : Graph} {c : RotationCertificate}
    (hrot : verifyRotation H c = true) (d₁ d₂ : Dart H) :
    faceOfDart (2 * H.edges.length) (faceTable H c) d₁.index =
      faceOfDart (2 * H.edges.length) (faceTable H c) d₂.index ↔
      (decode H c hrot).faceNext.SameCycle d₁ d₂ := by
  obtain ⟨h1, hsc1, hmin1⟩ := faceOfDart_spec hrot d₁
  obtain ⟨h2, hsc2, hmin2⟩ := faceOfDart_spec hrot d₂
  constructor
  · intro heq
    have hdeq : (Dart.indexEquiv H).symm ⟨_, h1⟩ = (Dart.indexEquiv H).symm ⟨_, h2⟩ := by
      congr 1; exact Fin.ext heq
    exact hsc1.trans (hdeq ▸ hsc2.symm)
  · intro hsc
    have hle1 : faceOfDart (2 * H.edges.length) (faceTable H c) d₁.index ≤
        faceOfDart (2 * H.edges.length) (faceTable H c) d₂.index := by
      have h := hmin1 ((Dart.indexEquiv H).symm ⟨_, h2⟩) (hsc.trans hsc2)
      have hidx : ((Dart.indexEquiv H).symm ⟨_, h2⟩).index =
          faceOfDart (2 * H.edges.length) (faceTable H c) d₂.index :=
        congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply _)
      rwa [hidx] at h
    have hle2 : faceOfDart (2 * H.edges.length) (faceTable H c) d₂.index ≤
        faceOfDart (2 * H.edges.length) (faceTable H c) d₁.index := by
      have h := hmin2 ((Dart.indexEquiv H).symm ⟨_, h1⟩) (hsc.symm.trans hsc1)
      have hidx : ((Dart.indexEquiv H).symm ⟨_, h1⟩).index =
          faceOfDart (2 * H.edges.length) (faceTable H c) d₁.index :=
        congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply _)
      rwa [hidx] at h
    omega

private theorem faceMapList_getD {H : Graph} {c : RotationCertificate} (d : Dart H) :
    (faceMapList H c).getD d.index 0 =
      faceOfDart (2 * H.edges.length) (faceTable H c) d.index := by
  have hlt : d.index < (faceMapList H c).length := by
    simp only [faceMapList, List.length_map, List.length_range]
    exact (Dart.indexEquiv H d).isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp [faceMapList]

private theorem mem_faceRepsList_iff {H : Graph} {c : RotationCertificate}
    (hrot : verifyRotation H c = true) (f : ℕ) :
    f ∈ faceRepsList H c ↔
      ∃ d : Dart H, faceOfDart (2 * H.edges.length) (faceTable H c) d.index = f := by
  simp only [faceRepsList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hfix⟩
    let d : Dart H := (Dart.indexEquiv H).symm ⟨f, hlt⟩
    have hd : d.index = f := congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply ⟨f, hlt⟩)
    exact ⟨d, by rwa [hd]⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨hf, hsc, _⟩ := faceOfDart_spec hrot d
    refine ⟨hf, ?_⟩
    let df : Dart H := (Dart.indexEquiv H).symm ⟨_, hf⟩
    have hdf : df.index = faceOfDart (2 * H.edges.length) (faceTable H c) d.index :=
      congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply ⟨_, hf⟩)
    rw [← hdf]
    exact ((faceOfDart_eq_iff hrot df d).mpr hsc.symm).trans hdf.symm

/-- `faceParityBool` matches `faceOrientParity` on every dart's face representative. -/
private theorem faceParityBool_eq_faceOrientParity {H : Graph} {c : RotationCertificate}
    (hrot : verifyRotation H c = true) (orient : List Bool) (d₀ : Dart H) :
    faceParityBool H.edges.length (faceMapList H c) orient
        (faceOfDart (2 * H.edges.length) (faceTable H c) d₀.index) =
      faceOrientParity (decode H c hrot) (fun e => orient.getD e.val false)
        (Quotient.mk _ d₀) := by
  classical
  let r := decode H c hrot
  let m := H.edges.length
  let fmap := faceMapList H c
  let f := faceOfDart (2 * m) (faceTable H c) d₀.index
  let orientFn : Fin m → Bool := fun e => orient.getD e.val false
  -- Show foldl over `List.range k` equals `decide (card % 2 = 1)` over edges `< k`
  have hfold : ∀ k ≤ m,
      (List.range k).foldl (faceParityStep fmap orient f) false =
        decide ((Finset.univ.filter fun d : Dart H =>
          d.1.val < k ∧ (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
            agrees orientFn d = true).card % 2 = 1) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hemp : (Finset.univ.filter fun d : Dart H =>
            d.1.val < 0 ∧ (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
              agrees orientFn d = true) = ∅ := by
          ext d; simp
        rw [hemp]; simp
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        let e : Fin m := ⟨k, by omega⟩
        let S_prev := Finset.univ.filter fun d : Dart H =>
          d.1.val < k ∧ (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
            agrees orientFn d = true
        let S_cur := Finset.univ.filter fun d : Dart H =>
          d.1.val < k + 1 ∧ (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
            agrees orientFn d = true
        let S_new := Finset.univ.filter fun d : Dart H =>
          d.1.val = k ∧ (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
            agrees orientFn d = true
        have hunion : S_cur = S_prev ∪ S_new := by
          ext d
          simp only [S_cur, S_prev, S_new, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Nat.lt_succ_iff, le_iff_lt_or_eq, or_and_right]
        have hdisj : Disjoint S_prev S_new := by
          rw [Finset.disjoint_left]; intro d h1 h2
          have ha := (Finset.mem_filter.mp h1).2.1
          have hb := (Finset.mem_filter.mp h2).2.1; omega
        have hSnew_card : S_new.card =
            (if decide (fmap.getD (2 * k) 0 = f) && !(orient.getD k false) then 1 else 0) +
            (if decide (fmap.getD (2 * k + 1) 0 = f) && orient.getD k false then 1 else 0) := by
          let dF : Dart H := (e, false)
          let dT : Dart H := (e, true)
          have hFT : dF ≠ dT := fun h =>
            absurd (show false = true from congrArg Prod.snd h) (by decide)
          have hsub : S_new = ({dF, dT} : Finset (Dart H)).filter
              (fun d => (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
                agrees orientFn d = true) := by
            ext d
            simp only [S_new, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, dF, dT]
            constructor
            · rintro ⟨hk', h2, h3⟩
              refine ⟨?_, h2, h3⟩
              rcases d with ⟨e', b⟩
              have heq : e' = e := Fin.ext hk'
              subst heq; cases b <;> simp
            · rintro ⟨rfl | rfl, h2, h3⟩ <;> exact ⟨rfl, h2, h3⟩
          rw [hsub, Finset.card_filter, Finset.sum_insert (by simp [hFT]), Finset.sum_singleton]
          have hEqF : ((Quotient.mk _ dF : r.Face) = Quotient.mk _ d₀ ∧
              agrees orientFn dF = true) ↔
              (decide (fmap.getD (2 * k) 0 = f) && !(orient.getD k false)) = true := by
            have hdF_idx : dF.index = 2 * k := by simp [dF, e, Dart.index]
            rw [← hdF_idx, faceMapList_getD dF]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', agrees_eq, orientFn,
              dF, e, beq_iff_eq, Quotient.eq]
            exact and_congr (faceOfDart_eq_iff hrot dF d₀).symm Iff.rfl
          have hEqT : ((Quotient.mk _ dT : r.Face) = Quotient.mk _ d₀ ∧
              agrees orientFn dT = true) ↔
              (decide (fmap.getD (2 * k + 1) 0 = f) && orient.getD k false) = true := by
            have hdT_idx : dT.index = 2 * k + 1 := by simp [dT, e, Dart.index]
            rw [← hdT_idx, faceMapList_getD dT]
            simp only [Bool.and_eq_true, decide_eq_true_eq, agrees_eq, orientFn, dT, e, beq_iff_eq,
              Quotient.eq]
            exact and_congr (faceOfDart_eq_iff hrot dT d₀).symm Iff.rfl
          congr 1
          · exact if_congr hEqF rfl rfl
          · exact if_congr hEqT rfl rfl
        have hcard : S_cur.card = S_prev.card + S_new.card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        change faceParityStep fmap orient f (decide (S_prev.card % 2 = 1)) k =
          decide (S_cur.card % 2 = 1)
        rw [faceParityStep, hcard, hSnew_card]
        cases h0 : (decide (fmap.getD (2 * k) 0 = f) && !(orient.getD k false)) <;>
          cases h1 : (decide (fmap.getD (2 * k + 1) 0 = f) && orient.getD k false) <;>
          by_cases hp : S_prev.card % 2 = 1 <;> simp [hp] <;> omega
  have hfull := hfold m le_rfl
  have hfilt : (Finset.univ.filter fun d : Dart H =>
      d.1.val < m ∧ (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧
        agrees orientFn d = true) =
      (Finset.univ.filter fun d : Dart H =>
        (Quotient.mk _ d : r.Face) = Quotient.mk _ d₀ ∧ agrees orientFn d = true) := by
    ext d; simp [m]
  rw [hfilt] at hfull
  exact hfull.trans (faceOrientParity_eq_decide r orientFn (Quotient.mk _ d₀)).symm

/-- Flipping an edge whose two darts lie on DIFFERENT faces toggles the parity of each incident
face and leaves all other faces unchanged. -/
private theorem faceOrientParity_flip_edge {H : Graph} (r : RotationSystem H)
    (orient : List Bool) (hlen : orient.length = H.edges.length)
    (e₀ : Fin H.edges.length)
    (hdiff : ¬ r.faceNext.SameCycle (e₀, false) (e₀, true))
    (f : r.Face) [DecidableEq r.Face] :
    let orient' := orient.zipIdx.map fun q => if q.2 = e₀.val then !q.1 else q.1
    faceOrientParity r (fun e => orient'.getD e.val false) f =
      if f = Quotient.mk _ (e₀, false) ∨ f = Quotient.mk _ (e₀, true) then
        !(faceOrientParity r (fun e => orient.getD e.val false) f)
      else faceOrientParity r (fun e => orient.getD e.val false) f := by
  classical
  intro orient'
  have horient' : ∀ e : Fin H.edges.length,
      orient'.getD e.val false =
        if e = e₀ then !(orient.getD e.val false) else orient.getD e.val false := by
    intro e
    have hlt : e.val < orient.length := by rw [hlen]; exact e.isLt
    rw [List.getD_eq_getElem _ _ (by simp [orient', hlt]),
      List.getD_eq_getElem _ _ hlt]
    simp only [orient', List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    by_cases h : e = e₀
    · subst h; simp
    · have hne : e.val ≠ e₀.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  have hag' : ∀ d : Dart H,
      agrees (fun e => orient'.getD e.val false) d =
        if d.1 = e₀ then !(agrees (fun e => orient.getD e.val false) d)
        else agrees (fun e => orient.getD e.val false) d := by
    intro ⟨e, b⟩
    simp only [agrees_eq, horient']
    by_cases h : e = e₀
    · subst h; simp only [↓reduceIte]; cases orient.getD e.val false <;> cases b <;> rfl
    · simp [h]
  rw [faceOrientParity_eq_decide, faceOrientParity_eq_decide]
  let S := Finset.univ.filter fun d : Dart H =>
    (Quotient.mk _ d : r.Face) = f ∧ agrees (fun e => orient.getD e.val false) d = true
  let S' := Finset.univ.filter fun d : Dart H =>
    (Quotient.mk _ d : r.Face) = f ∧ agrees (fun e => orient'.getD e.val false) d = true
  change decide (S'.card % 2 = 1) =
    if f = Quotient.mk _ (e₀, false) ∨ f = Quotient.mk _ (e₀, true) then
      !(decide (S.card % 2 = 1))
    else decide (S.card % 2 = 1)
  by_cases hinc : f = Quotient.mk _ (e₀, false) ∨ f = Quotient.mk _ (e₀, true)
  · rw [ite_eq_left hinc]
    -- Exactly one dart `d₀` of `e₀` lies on face `f`
    have hex : ∃ d₀ : Dart H, d₀.1 = e₀ ∧ (Quotient.mk _ d₀ : r.Face) = f ∧
        ∀ d : Dart H, d.1 = e₀ → (Quotient.mk _ d : r.Face) = f → d = d₀ := by
      rcases hinc with rfl | rfl
      · refine ⟨(e₀, false), rfl, rfl, fun d h1 h2 => ?_⟩
        rcases d with ⟨e, b⟩; dsimp only at h1; subst h1
        cases b
        · rfl
        · exact absurd (Quotient.exact h2).symm hdiff
      · refine ⟨(e₀, true), rfl, rfl, fun d h1 h2 => ?_⟩
        rcases d with ⟨e, b⟩; dsimp only at h1; subst h1
        cases b
        · exact absurd (Quotient.exact h2) hdiff
        · rfl
    obtain ⟨d₀, hd₀_e, hd₀_f, hd₀_uniq⟩ := hex
    by_cases hag : agrees (fun e => orient.getD e.val false) d₀ = true
    · have hS' : S' = S.erase d₀ := by
        ext d
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hag']
        by_cases hde : d.1 = e₀
        · simp only [hde, ↓reduceIte]
          constructor
          · rintro ⟨hf, ha'⟩
            have heq := hd₀_uniq d hde hf
            subst heq; rw [hag] at ha'; exact absurd ha' (by decide)
          · rintro ⟨hne, hf, _⟩
            exact absurd (hd₀_uniq d hde hf) hne
        · simp only [hde, ↓reduceIte]
          exact ⟨fun ⟨hf, ha⟩ => ⟨fun h => hde (h ▸ hd₀_e), hf, ha⟩, fun ⟨_, hf, ha⟩ => ⟨hf, ha⟩⟩
      have hd₀_in : d₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀_f, hag⟩
      have hc : S'.card + 1 = S.card := by rw [hS']; exact Finset.card_erase_add_one hd₀_in
      by_cases hp : S.card % 2 = 1 <;> simp [hp] <;> omega
    · have hS' : S' = insert d₀ S := by
        ext d
        simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hag']
        by_cases hde : d.1 = e₀
        · simp only [hde, ↓reduceIte]
          constructor
          · rintro ⟨hf, _⟩; exact Or.inl (hd₀_uniq d hde hf)
          · rintro (rfl | ⟨hf, ha⟩)
            · refine ⟨hd₀_f, ?_⟩; cases h : agrees (fun e => orient.getD e.val false) d
              · simp
              · exact absurd h hag
            · have heq := hd₀_uniq d hde hf; subst heq; exact absurd ha hag
        · simp only [hde, ↓reduceIte]
          exact ⟨fun ⟨hf, ha⟩ => Or.inr ⟨hf, ha⟩,
            fun h => h.elim (fun h => absurd (h ▸ hd₀_e) hde) id⟩
      have hd₀_not : d₀ ∉ S := fun hm => hag (Finset.mem_filter.mp hm).2.2
      have hc : S'.card = S.card + 1 := by rw [hS', Finset.card_insert_of_notMem hd₀_not]
      by_cases hp : S.card % 2 = 1 <;> simp [hp] <;> omega
  · rw [ite_eq_right hinc]
    have hS' : S' = S := by
      ext d
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, hag']
      refine and_congr_right fun hf => ?_
      have hne : d.1 ≠ e₀ := by
        intro h
        rcases d with ⟨e, b⟩; dsimp only at h; subst h
        cases b
        · exact hinc (Or.inl hf.symm)
        · exact hinc (Or.inr hf.symm)
      simp [hne]
    rw [hS']

/-- **Soundness of `kasteleynOrient`**: on any valid rotation certificate `(H, c)`,
`kasteleynOrient H c` defines a valid Kasteleyn orientation of `decode H c hrot`. -/
theorem isKasteleynOrientation_kasteleynOrient {H : Graph} {c : RotationCertificate}
    (hrot : verifyRotation H c = true) :
    IsKasteleynOrientation (decode H c hrot)
      (fun e => (kasteleynOrient H c).getD e.val false) := by
  let r := decode H c hrot
  let m := H.edges.length
  let fmap := faceMapList H c
  let freps := faceRepsList H c
  have hfreps_nodup : freps.Nodup := List.nodup_range.filter _
  -- Step 1: Dual forest loop invariants for `k ≤ freps.length`
  let step := dualForestStep m fmap freps
  let Inv (k : ℕ) (st : List ℕ × List (ℕ × ℕ)) : Prop :=
    st.1.length = k ∧
    st.1.Nodup ∧
    (∀ f ∈ st.1, f ∈ freps) ∧
    (∀ p ∈ st.2, p.1 ∈ st.1 ∧ p.2 < m ∧
      (fmap.getD (2 * p.2) 0 = p.1 ∧ fmap.getD (2 * p.2 + 1) 0 ∈ st.1 ∧
        fmap.getD (2 * p.2 + 1) 0 ≠ p.1 ∨
       fmap.getD (2 * p.2 + 1) 0 = p.1 ∧ fmap.getD (2 * p.2) 0 ∈ st.1 ∧
        fmap.getD (2 * p.2) 0 ≠ p.1)) ∧
    -- Leaves-first: for `a < b < st.2.length`, neither face of `st.2[b].2` equals `st.2[a].1`
    (∀ (a b : ℕ) (ha : a < st.2.length) (hb : b < st.2.length), a < b →
      fmap.getD (2 * st.2[b].2) 0 ≠ st.2[a].1 ∧ fmap.getD (2 * st.2[b].2 + 1) 0 ≠ st.2[a].1) ∧
    -- Component-root: two visited faces in the same primal component cannot both be non-children
    (∀ d₁ d₂ : Dart H, SameComponent H d₁.vertex d₂.vertex →
      faceOfDart (2 * m) (faceTable H c) d₁.index ∈ st.1 →
      faceOfDart (2 * m) (faceTable H c) d₂.index ∈ st.1 →
      faceOfDart (2 * m) (faceTable H c) d₁.index ∉ st.2.map Prod.fst →
      faceOfDart (2 * m) (faceTable H c) d₂.index ∉ st.2.map Prod.fst →
      r.faceNext.SameCycle d₁ d₂)
  have hInv : ∀ k ≤ freps.length, Inv k (step^[k] ([], [])) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨rfl, List.nodup_nil, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
        intro hk
        obtain ⟨hlen, hnd, hsub, htree, horder, hcomp⟩ := ih (by omega)
        set st := step^[k] ([], [])
        set vis := st.1
        set tree := st.2
        rw [Function.iterate_succ_apply']
        change Inv (k + 1) (dualForestStep m fmap freps st)
        unfold dualForestStep
        dsimp only
        set pred : ℕ → Bool := fun e =>
          (vis.any fun y => decide (y = fmap.getD (2 * e) 0)) !=
            (vis.any fun y => decide (y = fmap.getD (2 * e + 1) 0))
        set e0 := (List.range m).findIdx pred
        have hany : ∀ x : ℕ, (vis.any fun y => decide (y = x)) = true ↔ x ∈ vis := by
          intro x; simp [List.any_eq_true]
        by_cases he : e0 < m
        · -- Crossing edge found!
          rw [ite_eq_left he]
          have hpred_e0 : pred e0 = true := by
            have hget := List.findIdx_getElem (xs := List.range m) (p := pred)
              (w := by simpa [e0] using he)
            simpa using hget
          let eFin : Fin m := ⟨e0, he⟩
          have hf0_eq : fmap.getD (2 * e0) 0 =
              faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (eFin, false)) := by
            simpa [fmap, Dart.index, eFin] using faceMapList_getD (H := H) (c := c) (eFin, false)
          have hf1_eq : fmap.getD (2 * e0 + 1) 0 =
              faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (eFin, true)) := by
            simpa [fmap, Dart.index, eFin] using faceMapList_getD (H := H) (c := c) (eFin, true)
          have hf0_rep : fmap.getD (2 * e0) 0 ∈ freps :=
            (mem_faceRepsList_iff hrot _).mpr ⟨(eFin, false), hf0_eq.symm⟩
          have hf1_rep : fmap.getD (2 * e0 + 1) 0 ∈ freps :=
            (mem_faceRepsList_iff hrot _).mpr ⟨(eFin, true), hf1_eq.symm⟩
          set f0 := fmap.getD (2 * e0) 0
          set f1 := fmap.getD (2 * e0 + 1) 0
          set in0 := vis.any fun y => decide (y = f0)
          set fChild := if in0 then f1 else f0
          have hpred_bne : (in0 != vis.any fun y => decide (y = f1)) = true := hpred_e0
          have hfChild_not : fChild ∉ vis := by
            cases h0 : in0
            · simp only [fChild, h0, Bool.false_eq_true, ↓reduceIte]
              intro hm; exact absurd (h0.symm.trans ((hany f0).mpr hm)) (by decide)
            · simp only [fChild, h0, ↓reduceIte]
              have h1 : (vis.any fun y => decide (y = f1)) = false := by
                cases h1' : vis.any fun y => decide (y = f1)
                · rfl
                · rw [h0, h1'] at hpred_bne; exact absurd hpred_bne (by decide)
              intro hm; exact absurd (h1.symm.trans ((hany f1).mpr hm)) (by decide)
          have hfChild_rep : fChild ∈ freps := by
            dsimp only [fChild]; split_ifs <;> assumption
          have hfChild_other : (f0 = fChild ∧ f1 ∈ vis ∧ f1 ≠ fChild) ∨
              (f1 = fChild ∧ f0 ∈ vis ∧ f0 ≠ fChild) := by
            cases h0 : in0
            · left
              have h1 : (vis.any fun y => decide (y = f1)) = true := by
                cases h1' : vis.any fun y => decide (y = f1)
                · rw [h0, h1'] at hpred_bne; exact absurd hpred_bne (by decide)
                · rfl
              have hf1_in : f1 ∈ vis := (hany f1).mp h1
              exact ⟨by simp [fChild, h0], hf1_in, fun heq => hfChild_not (heq ▸ hf1_in)⟩
            · right
              have hf0_in : f0 ∈ vis := (hany f0).mp h0
              exact ⟨by simp [fChild, h0], hf0_in, fun heq => hfChild_not (heq ▸ hf0_in)⟩
          refine ⟨by simp [vis, hlen], List.nodup_cons.mpr ⟨hfChild_not, hnd⟩, ?_, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hfChild_rep
            · exact hsub f hf
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · refine ⟨List.mem_cons_self .., he, ?_⟩
              rcases hfChild_other with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
              · exact Or.inr ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
            · obtain ⟨h1, h2, h3⟩ := htree p hp
              refine ⟨List.mem_cons_of_mem _ h1, h2, ?_⟩
              rcases h3 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
              · exact Or.inl ⟨ha, List.mem_cons_of_mem _ hb, hc⟩
              · exact Or.inr ⟨ha, List.mem_cons_of_mem _ hb, hc⟩
          · intro a b ha hb hab
            cases a with
            | zero =>
                cases b with
                | zero => omega
                | succ b' =>
                    have hb' : b' < tree.length := by simpa using hb
                    obtain ⟨h1, _, h3⟩ := htree tree[b'] (List.getElem_mem hb')
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                    rcases h3 with ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
                    · exact ⟨fun h => hfChild_not (h ▸ hA ▸ h1), fun h => hfChild_not (h ▸ hB)⟩
                    · exact ⟨fun h => hfChild_not (h ▸ hB), fun h => hfChild_not (h ▸ hA ▸ h1)⟩
            | succ a' =>
                cases b with
                | zero => omega
                | succ b' =>
                    simp only [List.getElem_cons_succ]
                    exact horder a' b' (by simpa using ha) (by simpa using hb) (by omega)
          · intro d₁ d₂ hsc hd1 hd2 hnc1 hnc2
            simp only [List.map_cons, List.mem_cons, not_or] at hnc1 hnc2
            have hd1' : faceOfDart (2 * m) (faceTable H c) d₁.index ∈ vis :=
              (List.mem_cons.mp hd1).resolve_left hnc1.1
            have hd2' : faceOfDart (2 * m) (faceTable H c) d₂.index ∈ vis :=
              (List.mem_cons.mp hd2).resolve_left hnc2.1
            exact hcomp d₁ d₂ hsc hd1' hd2' hnc1.2 hnc2.2
        · -- No crossing edge! Pick first unvisited face rep as new component root.
          rw [ite_eq_right he]
          have hno_cross : ∀ e : Fin m,
              (fmap.getD (2 * e.val) 0 ∈ vis ↔ fmap.getD (2 * e.val + 1) 0 ∈ vis) := by
            intro e
            have hfalse : pred ((List.range m)[e.val]'(by simp [e.isLt])) = false :=
              List.not_of_lt_findIdx (show e.val < e0 by omega)
            simp only [List.getElem_range] at hfalse
            have heq : (vis.any fun y => decide (y = fmap.getD (2 * e.val) 0)) =
                (vis.any fun y => decide (y = fmap.getD (2 * e.val + 1) 0)) := by
              dsimp only [pred] at hfalse
              cases h1 : vis.any fun y => decide (y = fmap.getD (2 * e.val) 0) <;>
                cases h2 : vis.any fun y => decide (y = fmap.getD (2 * e.val + 1) 0)
              · rfl
              · rw [h1, h2] at hfalse; exact absurd hfalse (by decide)
              · rw [h1, h2] at hfalse; exact absurd hfalse (by decide)
              · rfl
            rw [← hany, ← hany, heq]
          -- Since `vis ⊆ freps`, `vis.Nodup`, `vis.length < freps.length`, `freps \ vis ≠ ∅`
          have hex_unvis : ∃ f ∈ freps, !(vis.any fun y => decide (y = f)) = true := by
            by_contra hall
            push Not at hall
            have hsub_rev : freps.toFinset ⊆ vis.toFinset := by
              intro f hf
              have hf' := List.mem_toFinset.mp hf
              have hnot := hall f hf'
              have htrue : (vis.any fun y => decide (y = f)) = true := by
                cases h : vis.any fun y => decide (y = f)
                · exact absurd (by simp [h]) hnot
                · rfl
              exact List.mem_toFinset.mpr ((hany f).mp htrue)
            have hle := Finset.card_le_card hsub_rev
            rw [List.toFinset_card_of_nodup hfreps_nodup, List.toFinset_card_of_nodup hnd,
              hlen] at hle
            omega
          set idx := freps.findIdx fun f => !(vis.any fun y => decide (y = f))
          have hidx_lt : idx < freps.length := List.findIdx_lt_length_of_exists hex_unvis
          rw [ite_eq_left hidx_lt]
          set fNew := freps.getD idx 0
          have hfNew_eq : fNew = freps[idx]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
          have hfNew_mem : fNew ∈ freps := hfNew_eq ▸ List.getElem_mem hidx_lt
          have hfNew_not : fNew ∉ vis := by
            have hget : !(vis.any fun y => decide (y = freps[idx]'hidx_lt)) = true :=
              List.findIdx_getElem (w := hidx_lt)
            rw [← hfNew_eq] at hget
            intro hm
            have ht := (hany fNew).mpr hm
            simp [ht] at hget
          -- Key closure property: `vis` is closed under primal connectivity!
          have hvis_comp : ∀ d₁ d₂ : Dart H, SameComponent H d₁.vertex d₂.vertex →
              (faceOfDart (2 * m) (faceTable H c) d₁.index ∈ vis ↔
                faceOfDart (2 * m) (faceTable H c) d₂.index ∈ vis) := by
            have hrev_inv : ∀ d : Dart H,
                faceOfDart (2 * m) (faceTable H c) d.index ∈ vis ↔
                  faceOfDart (2 * m) (faceTable H c) d.reverse.index ∈ vis := by
              intro ⟨e, b⟩
              have h0 := hno_cross e
              have hF : fmap.getD (2 * e.val) 0 =
                  faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (e, false)) := by
                simpa [fmap, Dart.index] using faceMapList_getD (H := H) (c := c) (e, false)
              have hT : fmap.getD (2 * e.val + 1) 0 =
                  faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (e, true)) := by
                simpa [fmap, Dart.index] using faceMapList_getD (H := H) (c := c) (e, true)
              rw [hF, hT] at h0
              cases b
              · exact h0
              · exact h0.symm
            have hface_inv : ∀ d : Dart H,
                faceOfDart (2 * m) (faceTable H c) d.index ∈ vis ↔
                  faceOfDart (2 * m) (faceTable H c) (r.faceNext d).index ∈ vis := by
              intro d
              have heq := (faceOfDart_eq_iff hrot d (r.faceNext d)).mpr
                (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
              rw [heq]
            have hrot_symm_inv : ∀ d : Dart H,
                faceOfDart (2 * m) (faceTable H c) d.index ∈ vis ↔
                  faceOfDart (2 * m) (faceTable H c) (r.rotate.symm d).index ∈ vis := by
              intro d
              have h1 : r.faceNext d.reverse = r.rotate.symm d := by
                simp [RotationSystem.faceNext, Dart.reversal, Dart.reverse_reverse]
              rw [hrev_inv d, hface_inv d.reverse, h1]
            have hsameV : ∀ a b : Dart H, a.vertex = b.vertex →
                (faceOfDart (2 * m) (faceTable H c) a.index ∈ vis ↔
                  faceOfDart (2 * m) (faceTable H c) b.index ∈ vis) := by
              intro a b hv
              have hsc := ((r.sameCycle_iff a b).mpr hv).symm
              obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
              have hback : ∀ (k : ℕ) (x : Dart H), (r.rotate.symm)^[k] ((r.rotate)^[k] x) = x := by
                intro k
                induction k with
                | zero => intro _; rfl
                | succ k ihk =>
                    intro x
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihk,
                      Equiv.symm_apply_apply]
              have hback' : (r.rotate.symm)^[n] a = b := by
                rw [← hn, ← Equiv.Perm.iterate_eq_pow]; exact hback n b
              rw [← hback']
              clear hv hsc hn hback hback' b
              induction n with
              | zero => exact Iff.rfl
              | succ n ihn =>
                  rw [Function.iterate_succ_apply']
                  exact ihn.trans (hrot_symm_inv _)
            -- Induct on the `H.induced.Walk` witnessing `SameComponent H d₁.vertex d₂.vertex`
            intro d₁ d₂ ⟨hu1, hu2, hreach⟩
            obtain ⟨w⟩ := hreach
            have hwalk : ∀ {a b : {v // v ∈ H.vertices}} (_ : H.induced.Walk a b)
                (da db : Dart H), da.vertex = a.val → db.vertex = b.val →
                (faceOfDart (2 * m) (faceTable H c) da.index ∈ vis ↔
                  faceOfDart (2 * m) (faceTable H c) db.index ∈ vis) := by
              intro a b walk
              induction walk with
              | nil =>
                  intro da db ha hb; exact hsameV da db (ha.trans hb.symm)
              | @cons x y z hadj _ ihw =>
                  intro da db hx hz
                  rcases hadj.2 with he | he
                  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
                    let eFin : Fin m := ⟨idx, hidx⟩
                    have hda : Dart.vertex (G := H) (eFin, false) = x.val := by
                      simp [Dart.vertex, Graph.edgeEndpoint, eFin, List.getElem?_eq_getElem hidx,
                        hget]
                    have hdb : Dart.vertex (G := H) (eFin, true) = y.val := by
                      simp [Dart.vertex, Graph.edgeEndpoint, eFin, List.getElem?_eq_getElem hidx,
                        hget]
                    exact (hsameV da (eFin, false) (hx.trans hda.symm)).trans
                      ((hrev_inv (eFin, false)).trans (ihw (eFin, true) db hdb hz))
                  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
                    let eFin : Fin m := ⟨idx, hidx⟩
                    have hda : Dart.vertex (G := H) (eFin, true) = x.val := by
                      simp [Dart.vertex, Graph.edgeEndpoint, eFin, List.getElem?_eq_getElem hidx,
                        hget]
                    have hdb : Dart.vertex (G := H) (eFin, false) = y.val := by
                      simp [Dart.vertex, Graph.edgeEndpoint, eFin, List.getElem?_eq_getElem hidx,
                        hget]
                    exact (hsameV da (eFin, true) (hx.trans hda.symm)).trans
                      ((hrev_inv (eFin, true)).trans (ihw (eFin, false) db hdb hz))
            exact hwalk w d₁ d₂ rfl rfl
          refine ⟨by simp [vis, hlen], List.nodup_cons.mpr ⟨hfNew_not, hnd⟩, ?_, ?_, horder, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact hfNew_mem
            · exact hsub f hf
          · intro p hp
            obtain ⟨h1, h2, h3⟩ := htree p hp
            refine ⟨List.mem_cons_of_mem _ h1, h2, ?_⟩
            rcases h3 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
            · exact Or.inl ⟨ha, List.mem_cons_of_mem _ hb, hc⟩
            · exact Or.inr ⟨ha, List.mem_cons_of_mem _ hb, hc⟩
          · intro d₁ d₂ hsc hd1 hd2 hnc1 hnc2
            rcases List.mem_cons.mp hd1 with h1 | h1 <;>
              rcases List.mem_cons.mp hd2 with h2 | h2
            · exact (faceOfDart_eq_iff hrot d₁ d₂).mp (h1.trans h2.symm)
            · exact absurd ((hvis_comp d₁ d₂ hsc).mpr h2) (h1 ▸ hfNew_not)
            · exact absurd ((hvis_comp d₁ d₂ hsc).mp h1) (h2 ▸ hfNew_not)
            · exact hcomp d₁ d₂ hsc h1 h2 hnc1 hnc2
  -- Extract final invariants after all `freps.length` iterations
  obtain ⟨hlenF, hndF, hsubF, htreeF, horderF, hcompF⟩ := hInv freps.length le_rfl
  set stF := step^[freps.length] ([], [])
  have hvisF_all : ∀ f ∈ freps, f ∈ stF.1 := by
    intro f hf
    have hEq : stF.1.toFinset = freps.toFinset :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => List.mem_toFinset.mpr (hsubF x (List.mem_toFinset.mp hx)))
        (by rw [List.toFinset_card_of_nodup hndF, List.toFinset_card_of_nodup hfreps_nodup, hlenF])
    exact List.mem_toFinset.mp (hEq.symm ▸ List.mem_toFinset.mpr hf)
  -- Step 2: Bottom-up fold preserves parity of all previously processed tree children
  have hfold_odd : ∀ (l : List (ℕ × ℕ)) (o : List Bool),
      o.length = m →
      (∀ p ∈ l, p.2 < m ∧
        (fmap.getD (2 * p.2) 0 = p.1 ∧ fmap.getD (2 * p.2 + 1) 0 ≠ p.1 ∨
         fmap.getD (2 * p.2 + 1) 0 = p.1 ∧ fmap.getD (2 * p.2) 0 ≠ p.1)) →
      (∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b →
        fmap.getD (2 * l[b].2) 0 ≠ l[a].1 ∧ fmap.getD (2 * l[b].2 + 1) 0 ≠ l[a].1) →
      ∀ (d : Dart H), faceOfDart (2 * m) (faceTable H c) d.index ∈ l.map Prod.fst →
        faceOrientParity r (fun e => (l.foldl (orientStep m fmap) o).getD e.val false)
          (Quotient.mk _ d) = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ d hd; simp at hd
    | cons p ps ih =>
        intro o ho hpl hord d hd
        rw [List.foldl_cons]
        have hp := hpl p (List.mem_cons_self ..)
        have hps_pl : ∀ q ∈ ps, q.2 < m ∧
            (fmap.getD (2 * q.2) 0 = q.1 ∧ fmap.getD (2 * q.2 + 1) 0 ≠ q.1 ∨
             fmap.getD (2 * q.2 + 1) 0 = q.1 ∧ fmap.getD (2 * q.2) 0 ≠ q.1) :=
          fun q hq => hpl q (List.mem_cons_of_mem _ hq)
        have hps_ord : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a < b →
            fmap.getD (2 * ps[b].2) 0 ≠ ps[a].1 ∧ fmap.getD (2 * ps[b].2 + 1) 0 ≠ ps[a].1 :=
          fun a b ha hb hab =>
            hord (a + 1) (b + 1) (by simpa using ha) (by simpa using hb) (by omega)
        have ho1_len : (orientStep m fmap o p).length = m := by
          unfold orientStep; split_ifs <;> simp [ho]
        rcases List.mem_cons.mp hd with hdp | hdps
        · -- `d` lies on face `p.1`: odd after step `p`, and untouched by all of `ps`!
          have hodd_after_p :
              faceOrientParity r (fun e => (orientStep m fmap o p).getD e.val false)
                (Quotient.mk _ d) = true := by
            let eFin : Fin m := ⟨p.2, hp.1⟩
            have hF : fmap.getD (2 * p.2) 0 =
                faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (eFin, false)) := by
              simpa [fmap, Dart.index, eFin] using faceMapList_getD (H := H) (c := c) (eFin, false)
            have hT : fmap.getD (2 * p.2 + 1) 0 =
                faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (eFin, true)) := by
              simpa [fmap, Dart.index, eFin] using faceMapList_getD (H := H) (c := c) (eFin, true)
            have hdiff : ¬ r.faceNext.SameCycle (eFin, false) (eFin, true) := by
              intro hsc
              have heq := (faceOfDart_eq_iff hrot (eFin, false) (eFin, true)).mpr hsc
              rw [← hF, ← hT] at heq
              rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h2 (heq.symm.trans h1)
              · exact h2 (heq.trans h1)
            have hinc : (Quotient.mk _ d : r.Face) = Quotient.mk _ (eFin, false) ∨
                (Quotient.mk _ d : r.Face) = Quotient.mk _ (eFin, true) := by
              rcases hp.2 with ⟨h1, _⟩ | ⟨h1, _⟩
              · left; exact Quotient.sound ((faceOfDart_eq_iff hrot d (eFin, false)).mp
                  (hdp.trans (h1.symm.trans hF)))
              · right; exact Quotient.sound ((faceOfDart_eq_iff hrot d (eFin, true)).mp
                  (hdp.trans (h1.symm.trans hT)))
            unfold orientStep
            have hpar := faceParityBool_eq_faceOrientParity hrot o d
            rw [hdp] at hpar
            cases hcur : faceParityBool m fmap o p.1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              classical
              have hflip := faceOrientParity_flip_edge r o ho eFin hdiff (Quotient.mk _ d)
              rw [ite_eq_left hinc] at hflip
              rw [hflip, ← hpar, hcur]; rfl
            · simp only [↓reduceIte]; exact hpar.symm.trans hcur
          -- Show folding `ps` never changes `faceOrientParity` at `Quotient.mk _ d`
          have hpres : ∀ (qs : List (ℕ × ℕ)) (o' : List Bool), o'.length = m →
              (∀ q ∈ qs, q.2 < m ∧
                (fmap.getD (2 * q.2) 0 = q.1 ∧ fmap.getD (2 * q.2 + 1) 0 ≠ q.1 ∨
                 fmap.getD (2 * q.2 + 1) 0 = q.1 ∧ fmap.getD (2 * q.2) 0 ≠ q.1)) →
              (∀ q ∈ qs, fmap.getD (2 * q.2) 0 ≠ p.1 ∧ fmap.getD (2 * q.2 + 1) 0 ≠ p.1) →
              faceOrientParity r (fun e => (qs.foldl (orientStep m fmap) o').getD e.val false)
                (Quotient.mk _ d) =
              faceOrientParity r (fun e => o'.getD e.val false) (Quotient.mk _ d) := by
            intro qs
            induction qs with
            | nil => intro _ _ _ _; rfl
            | cons q qs' ihq =>
                intro o' ho' hqpl hqne
                rw [List.foldl_cons]
                have hq := hqpl q (List.mem_cons_self ..)
                have hq0 := hqne q (List.mem_cons_self ..)
                have ho'' : (orientStep m fmap o' q).length = m := by
                  unfold orientStep; split_ifs <;> simp [ho']
                rw [ihq _ ho'' (fun x hx => hqpl x (List.mem_cons_of_mem _ hx))
                  (fun x hx => hqne x (List.mem_cons_of_mem _ hx))]
                unfold orientStep
                split_ifs
                · rfl
                · let eQ : Fin m := ⟨q.2, hq.1⟩
                  have hFQ : fmap.getD (2 * q.2) 0 =
                      faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (eQ, false)) := by
                    simpa [fmap, Dart.index, eQ] using
                      faceMapList_getD (H := H) (c := c) (eQ, false)
                  have hTQ : fmap.getD (2 * q.2 + 1) 0 =
                      faceOfDart (2 * m) (faceTable H c) (Dart.index (G := H) (eQ, true)) := by
                    simpa [fmap, Dart.index, eQ] using faceMapList_getD (H := H) (c := c) (eQ, true)
                  have hdiffQ : ¬ r.faceNext.SameCycle (eQ, false) (eQ, true) := by
                    intro hsc
                    have heq := (faceOfDart_eq_iff hrot (eQ, false) (eQ, true)).mpr hsc
                    rw [← hFQ, ← hTQ] at heq
                    rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact h2 (heq.symm.trans h1)
                    · exact h2 (heq.trans h1)
                  have hnotinc : ¬ ((Quotient.mk _ d : r.Face) = Quotient.mk _ (eQ, false) ∨
                      (Quotient.mk _ d : r.Face) = Quotient.mk _ (eQ, true)) := by
                    rintro (h | h)
                    · have heq := (faceOfDart_eq_iff hrot d (eQ, false)).mpr (Quotient.exact h)
                      exact hq0.1 (hFQ.trans (heq.symm.trans hdp))
                    · have heq := (faceOfDart_eq_iff hrot d (eQ, true)).mpr (Quotient.exact h)
                      exact hq0.2 (hTQ.trans (heq.symm.trans hdp))
                  classical
                  have hflip := faceOrientParity_flip_edge r o' ho' eQ hdiffQ (Quotient.mk _ d)
                  rwa [ite_eq_right hnotinc] at hflip
          have hps_ne : ∀ q ∈ ps,
              fmap.getD (2 * q.2) 0 ≠ p.1 ∧ fmap.getD (2 * q.2 + 1) 0 ≠ p.1 := by
            intro q hq
            obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hq
            exact hord 0 (b + 1) (by simp) (by simpa using hb) (by omega)
          rw [hpres ps _ ho1_len hps_pl hps_ne]
          exact hodd_after_p
        · exact ih (orientStep m fmap o p) ho1_len hps_pl hps_ord d hdps
  -- Step 3: Conclude `IsKasteleynOrientation`
  intro d₁ d₂ hsc hpar1 hpar2
  have hmem1 : faceOfDart (2 * m) (faceTable H c) d₁.index ∈ stF.1 :=
    hvisF_all _ ((mem_faceRepsList_iff hrot _).mpr ⟨d₁, rfl⟩)
  have hmem2 : faceOfDart (2 * m) (faceTable H c) d₂.index ∈ stF.1 :=
    hvisF_all _ ((mem_faceRepsList_iff hrot _).mpr ⟨d₂, rfl⟩)
  have htree_pl : ∀ p ∈ stF.2, p.2 < m ∧
      (fmap.getD (2 * p.2) 0 = p.1 ∧ fmap.getD (2 * p.2 + 1) 0 ≠ p.1 ∨
       fmap.getD (2 * p.2 + 1) 0 = p.1 ∧ fmap.getD (2 * p.2) 0 ≠ p.1) := fun p hp => by
    obtain ⟨_, h2, h3⟩ := htreeF p hp
    exact ⟨h2, h3.elim (fun ⟨a, _, c⟩ => Or.inl ⟨a, c⟩) (fun ⟨a, _, c⟩ => Or.inr ⟨a, c⟩)⟩
  have hnc1 : faceOfDart (2 * m) (faceTable H c) d₁.index ∉ stF.2.map Prod.fst := fun hm => by
    have hodd := hfold_odd stF.2 (List.replicate m false) (List.length_replicate) htree_pl horderF
      d₁ hm
    exact absurd (hpar1.symm.trans hodd) (by decide)
  have hnc2 : faceOfDart (2 * m) (faceTable H c) d₂.index ∉ stF.2.map Prod.fst := fun hm => by
    have hodd := hfold_odd stF.2 (List.replicate m false) (List.length_replicate) htree_pl horderF
      d₂ hm
    exact absurd (hpar2.symm.trans hodd) (by decide)
  exact hcompF d₁ d₂ hsc hmem1 hmem2 hnc1 hnc2

/-! ### Polynomial-Time Computability of `kasteleynOrient` -/

private theorem length_encNat_le_self (x : ℕ) : (encNat x).length ≤ x := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self x

private theorem length_encList_nat_le_of_le (B : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) →
      (encList encNat l).length ≤ l.length * (2 * B + 2) + 2 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
      intro h
      rw [length_encList, List.map_cons, List.sum_cons, List.length_cons]
      have hx : (encNat x).length ≤ B :=
        (length_encNat_le_self x).trans (h x (List.mem_cons_self ..))
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [length_encList] at hxs
      nlinarith

private theorem length_encList_pairNat_le_of_le (B : ℕ) :
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 ≤ B ∧ p.2 ≤ B) →
      (encList (encPair encNat encNat) l).length ≤ l.length * (8 * B + 10) + 2 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons p ps ih =>
      intro h
      rw [length_encList, List.map_cons, List.sum_cons, List.length_cons]
      have hp := h p (List.mem_cons_self ..)
      have h1 : (encNat p.1).length ≤ B := (length_encNat_le_self p.1).trans hp.1
      have h2 : (encNat p.2).length ≤ B := (length_encNat_le_self p.2).trans hp.2
      have hpair : (encPair encNat encNat p).length ≤ 3 * B + 2 := by
        rw [length_encPair]; omega
      have hps := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      rw [length_encList] at hps
      nlinarith

private theorem computableInPolyTime_faceOfDart :
    ComputableInPolyTime
      (fun q : (Graph × RotationCertificate) × ℕ =>
        faceOfDart (2 * q.1.1.edges.length) (faceTable q.1.1 q.1.2) q.2)
      (encPair encGraphRotationCertificate encUnary) encNat := by
  let encIn := encGraphRotationCertificate
  let encQ := encPair encIn encUnary
  have hP : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × ℕ => q.1) encQ encIn :=
    ComputableInPolyTime.fst _ _
  have hI : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp
      (encGraph_edges_polyTime (ComputableInPolyTime.fst _ _))
  have h2Mu : ComputableInPolyTime (fun p : Graph × RotationCertificate => 2 * p.1.edges.length)
      encIn encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hMu)
  have hRng := range_binary' (h2Mu.comp hP)
  refine ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.findIdxWithInput hRng ?_)
  let encR := encPair encQ encNat
  have hQ : ComputableInPolyTime (fun r : ((Graph × RotationCertificate) × ℕ) × ℕ => r.1)
      encR encQ := ComputableInPolyTime.fst _ _
  have hJ : ComputableInPolyTime (fun r : ((Graph × RotationCertificate) × ℕ) × ℕ => r.2)
      encR encNat := ComputableInPolyTime.snd _ _
  exact orbitBool_polyTime (h2Mu.comp (hP.comp hQ)) (faceTable_polyTime.comp (hP.comp hQ))
    (hI.comp hQ) hJ

private theorem computableInPolyTime_faceMapList :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => faceMapList p.1 p.2)
      encGraphRotationCertificate (encList encNat) := by
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encGraphRotationCertificate encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp
      (encGraph_edges_polyTime (ComputableInPolyTime.fst _ _))
  have h2Mu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hMu)
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' h2Mu)
    computableInPolyTime_faceOfDart

private theorem computableInPolyTime_faceRepsList :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => faceRepsList p.1 p.2)
      encGraphRotationCertificate (encList encNat) := by
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encGraphRotationCertificate encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp
      (encGraph_edges_polyTime (ComputableInPolyTime.fst _ _))
  have h2Mu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hMu)
  have hFilt : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        (List.range (2 * p.1.edges.length)).filter fun i =>
          decide (faceOfDart (2 * p.1.edges.length) (faceTable p.1 p.2) i = i))
      encGraphRotationCertificate (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' h2Mu) ?_
    exact ComputableInPolyTime.decide_eq' computableInPolyTime_faceOfDart
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  convert (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hFilt using 1
  funext p; simp [faceRepsList]

private theorem computableInPolyTime_dualForestStep :
    ComputableInPolyTime
      (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
        dualForestStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair (encList encNat) (encList encNat)))
        (encPair (encList encNat) (encList (encPair encNat encNat))))
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  let encPar := encPair encUnary (encPair (encList encNat) (encList encNat))
  let encSt := encPair (encList encNat) (encList (encPair encNat encNat))
  let encQ := encPair encPar encSt
  have hAnyMem : ComputableInPolyTime
      (fun q : List ℕ × ℕ => q.1.any fun y => decide (y = q.2))
      (encPair (encList encNat) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _) ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hM_u : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
      q.1.1) encQ encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hM_b := ComputableInPolyTime.unary_to_binary.comp hM_u
  have hFM : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
      q.1.2.1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hFR : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
      q.1.2.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hSt : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
      q.2) encQ encSt := ComputableInPolyTime.snd _ _
  have hVis : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
      q.2.1) encQ (encList encNat) := (ComputableInPolyTime.fst _ _).comp hSt
  have hTr : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
      q.2.2) encQ (encList (encPair encNat encNat)) := (ComputableInPolyTime.snd _ _).comp hSt
  have hE0_u : ComputableInPolyTime
      (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
        (List.range q.1.1).findIdx fun e =>
          (q.2.1.any fun y => decide (y = q.1.2.1.getD (2 * e) 0)) !=
            (q.2.1.any fun y => decide (y = q.1.2.1.getD (2 * e + 1) 0)))
      encQ encUnary := by
    refine ComputableInPolyTime.findIdxWithInput (ComputableInPolyTime.unary_range' hM_u) ?_
    let encE := encPair encQ encUnary
    have hQ' : ComputableInPolyTime
        (fun r : ((ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ))) × ℕ => r.1) encE encQ :=
      ComputableInPolyTime.fst _ _
    have hEb := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encQ encUnary)
    have h2e := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hEb)
    have h2ep1 := ComputableInPolyTime.binary_add' h2e (ComputableInPolyTime.const 1)
    have hf0 := listGetD_binary_encList (0 : ℕ) (hFM.comp hQ') h2e
    have hf1 := listGetD_binary_encList (0 : ℕ) (hFM.comp hQ') h2ep1
    have hi0 := hAnyMem.comp ((hVis.comp hQ').prod hf0)
    have hi1 := hAnyMem.comp ((hVis.comp hQ').prod hf1)
    convert ComputableInPolyTime.bool_xor.comp (hi0.prod hi1) using 1
    funext r; dsimp only [Function.comp_apply]
  have hE0_b := ComputableInPolyTime.unary_to_binary.comp hE0_u
  have hCondE := ComputableInPolyTime.binary_lt' hE0_b hM_b
  have h2e0 := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hE0_b)
  have h2e0p1 := ComputableInPolyTime.binary_add' h2e0 (ComputableInPolyTime.const 1)
  have hf0 := listGetD_binary_encList (0 : ℕ) hFM h2e0
  have hf1 := listGetD_binary_encList (0 : ℕ) hFM h2e0p1
  have hin0 := hAnyMem.comp (hVis.prod hf0)
  have hfChild := ComputableInPolyTime.ite' hin0 hf1 hf0
  have hBranch1 : ComputableInPolyTime
      (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
        let e := (List.range q.1.1).findIdx fun e =>
          (q.2.1.any fun y => decide (y = q.1.2.1.getD (2 * e) 0)) !=
            (q.2.1.any fun y => decide (y = q.1.2.1.getD (2 * e + 1) 0))
        let f0 := q.1.2.1.getD (2 * e) 0
        let f1 := q.1.2.1.getD (2 * e + 1) 0
        let fC := if q.2.1.any fun y => decide (y = f0) then f1 else f0
        (fC :: q.2.1, (fC, e) :: q.2.2))
      encQ encSt :=
    (ComputableInPolyTime.cons' hfChild hVis).prod
      (ComputableInPolyTime.cons' (hfChild.prod hE0_b) hTr)
  have hIdx_u : ComputableInPolyTime
      (fun q : (ℕ × (List ℕ × List ℕ)) × (List ℕ × List (ℕ × ℕ)) =>
        q.1.2.2.findIdx fun f => !(q.2.1.any fun y => decide (y = f)))
      encQ encUnary := by
    refine ComputableInPolyTime.findIdxWithInput hFR ?_
    exact ComputableInPolyTime.bool_not.comp
      (hAnyMem.comp ((hVis.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  have hIdx_b := ComputableInPolyTime.unary_to_binary.comp hIdx_u
  have hFRlen_b := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length encNat).comp hFR)
  have hCondI := ComputableInPolyTime.binary_lt' hIdx_b hFRlen_b
  have hfNew := listGetD_binary_encList (0 : ℕ) hFR hIdx_b
  have hBranch2 := ComputableInPolyTime.ite' hCondI
    ((ComputableInPolyTime.cons' hfNew hVis).prod hTr) hSt
  convert ComputableInPolyTime.ite' hCondE hBranch1 hBranch2 using 1
  funext q; simp [dualForestStep]

private def dualForestInv (p : Graph × RotationCertificate) (k : ℕ)
    (st : List ℕ × List (ℕ × ℕ)) : Prop :=
  st.1.length ≤ k ∧ st.2.length ≤ k ∧
    (∀ x ∈ st.1, x ≤ 2 * p.1.edges.length) ∧
    (∀ q ∈ st.2, q.1 ≤ 2 * p.1.edges.length ∧ q.2 ≤ 2 * p.1.edges.length)

private theorem dualForestStep_preserves_inv (p : Graph × RotationCertificate) (i : ℕ)
    (st : List ℕ × List (ℕ × ℕ)) (hinv : dualForestInv p i st) :
    dualForestInv p (i + 1)
      (dualForestStep p.1.edges.length (faceMapList p.1 p.2) (faceRepsList p.1 p.2) st) := by
  rcases hinv with ⟨h1, h2, h3, h4⟩
  dsimp only [dualForestInv]
  have hfmap_le : ∀ idx : ℕ, (faceMapList p.1 p.2).getD idx 0 ≤ 2 * p.1.edges.length := by
    intro idx
    by_cases hlt : idx < (faceMapList p.1 p.2).length
    · rw [List.getD_eq_getElem _ _ hlt]
      simp only [faceMapList, List.getElem_map, List.getElem_range]
      exact faceOfDart_le _ _ _
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  have hfreps_le : ∀ idx : ℕ, (faceRepsList p.1 p.2).getD idx 0 ≤ 2 * p.1.edges.length := by
    intro idx
    by_cases hlt : idx < (faceRepsList p.1 p.2).length
    · rw [List.getD_eq_getElem _ _ hlt]
      have hm := List.getElem_mem hlt
      simp only [faceRepsList, List.mem_filter, List.mem_range] at hm
      exact Nat.le_of_lt hm.1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  unfold dualForestStep
  dsimp only
  split_ifs with he h0 hi
  · refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hfmap_le _
      · exact h3 x hx
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hfmap_le _, by omega⟩
      · exact h4 q hq
  · refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hfmap_le _
      · exact h3 x hx
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hfmap_le _, by omega⟩
      · exact h4 q hq
  · refine ⟨by simp; omega, by dsimp only; omega, ?_, h4⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hfreps_le _
    · exact h3 x hx
  · exact ⟨by omega, by omega, h3, h4⟩

private theorem dualForestInv_enc_bound (p : Graph × RotationCertificate) (i : ℕ)
    (st : List ℕ × List (ℕ × ℕ)) (hi : i ≤ (faceRepsList p.1 p.2).length)
    (hinv : dualForestInv p i st) :
    (encPair (encList encNat) (encList (encPair encNat encNat)) st).length ≤
      2 * (2 * p.1.edges.length * (4 * p.1.edges.length + 2) + 2) +
        (2 * p.1.edges.length * (16 * p.1.edges.length + 10) + 2) + 2 := by
  rcases hinv with ⟨h1, h2, h3, h4⟩
  have hfr_le : (faceRepsList p.1 p.2).length ≤ 2 * p.1.edges.length := by
    calc (faceRepsList p.1 p.2).length ≤ (List.range (2 * p.1.edges.length)).length :=
        List.length_filter_le _ _
      _ = 2 * p.1.edges.length := List.length_range
  have hi2 : i ≤ 2 * p.1.edges.length := hi.trans hfr_le
  have hb1 := length_encList_nat_le_of_le (2 * p.1.edges.length) st.1 h3
  have hb2 := length_encList_pairNat_le_of_le (2 * p.1.edges.length) st.2 h4
  have hm1 : st.1.length * (2 * (2 * p.1.edges.length) + 2) ≤
      2 * p.1.edges.length * (4 * p.1.edges.length + 2) := by
    have hEq : 2 * (2 * p.1.edges.length) + 2 = 4 * p.1.edges.length + 2 := by omega
    rw [hEq]; exact Nat.mul_le_mul_right _ (h1.trans hi2)
  have hm2 : st.2.length * (8 * (2 * p.1.edges.length) + 10) ≤
      2 * p.1.edges.length * (16 * p.1.edges.length + 10) := by
    have hEq : 8 * (2 * p.1.edges.length) + 10 = 16 * p.1.edges.length + 10 := by omega
    rw [hEq]; exact Nat.mul_le_mul_right _ (h2.trans hi2)
  rw [length_encPair]; omega

private theorem computableInPolyTime_dualForest :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => dualForest p.1 p.2)
      encGraphRotationCertificate (encList (encPair encNat encNat)) := by
  let encIn := encGraphRotationCertificate
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp
      (encGraph_edges_polyTime (ComputableInPolyTime.fst _ _))
  have hPar := hMu.prod (computableInPolyTime_faceMapList.prod computableInPolyTime_faceRepsList)
  have hCount := (ComputableInPolyTime.length encNat).comp computableInPolyTime_faceRepsList
  have hSize : PolyBounded (fun p : Graph × RotationCertificate => (encIn p).length)
      (fun p => 2 * (2 * p.1.edges.length * (4 * p.1.edges.length + 2) + 2) +
        (2 * p.1.edges.length * (16 * p.1.edges.length + 10) + 2) + 2) := by
    have hM := hMu.polyBounded
    have h2M := (PolyBounded.const 2).mul hM
    have hA := (PolyBounded.const 2).mul
      ((h2M.mul (((PolyBounded.const 4).mul hM).add (.const 2))).add (.const 2))
    have hB := (h2M.mul (((PolyBounded.const 16).mul hM).add (.const 10))).add (.const 2)
    exact (hA.add hB).add (.const 2)
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun (par : ℕ × (List ℕ × List ℕ)) st => dualForestStep par.1 par.2.1 par.2.2 st)
    hPar hCount (ComputableInPolyTime.const ([], [])) computableInPolyTime_dualForestStep
    dualForestInv (fun _ => ⟨le_rfl, le_rfl, by simp, by simp⟩)
    (fun p i st _ hinv => dualForestStep_preserves_inv p i st hinv)
    hSize dualForestInv_enc_bound
  convert (ComputableInPolyTime.snd _ _).comp hiter.1 using 1
  funext p; rfl

private theorem computableInPolyTime_orientStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × (ℕ × ℕ) =>
        orientStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encNat)) (encList encBool))
        (encPair encNat encNat)) (encList encBool) := by
  let encOPar := encPair encUnary (encList encNat)
  have hFacePar : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × ℕ =>
        faceParityBool q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encOPar (encList encBool)) encNat) encBool := by
    let encQ := encPair (encPair encOPar (encList encBool)) encNat
    have hMu' : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × ℕ => q.1.1.1)
        encQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hFM' : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × ℕ => q.1.1.2)
        encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hOr' : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × ℕ => q.1.2)
        encQ (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hF' : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × ℕ => q.2)
        encQ encNat := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encQ) (encA := encUnary)
      (step := fun (q : ((ℕ × List ℕ) × List Bool) × ℕ) acc e =>
        faceParityStep q.1.1.2 q.1.2 q.2 acc e)
      ComputableInPolyTime.id' (ComputableInPolyTime.unary_range' hMu')
      (ComputableInPolyTime.const false) ?_ (.const 0)
      (fun _ s _ _ => by cases s <;> cases faceParityStep _ _ _ _ _ <;> decide)
    let encS := encPair (encPair encQ encBool) encUnary
    have hQ : ComputableInPolyTime (fun r : ((((ℕ × List ℕ) × List Bool) × ℕ) × Bool) × ℕ => r.1.1)
        encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hAcc : ComputableInPolyTime
        (fun r : ((((ℕ × List ℕ) × List Bool) × ℕ) × Bool) × ℕ => r.1.2)
        encS encBool := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hEu : ComputableInPolyTime (fun r : ((((ℕ × List ℕ) × List Bool) × ℕ) × Bool) × ℕ => r.2)
        encS encUnary := ComputableInPolyTime.snd _ _
    have hEb := ComputableInPolyTime.unary_to_binary.comp hEu
    have h2e := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hEb)
    have h2ep1 := ComputableInPolyTime.binary_add' h2e (ComputableInPolyTime.const 1)
    have hB := ComputableInPolyTime.listGetDWithInput (hOr'.comp hQ) hEu false
    have hf0 := listGetD_binary_encList (0 : ℕ) (hFM'.comp hQ) h2e
    have hf1 := listGetD_binary_encList (0 : ℕ) (hFM'.comp hQ) h2ep1
    have ha0 := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_eq' hf0 (hF'.comp hQ)).prod
        (ComputableInPolyTime.bool_not.comp hB))
    have ha1 := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_eq' hf1 (hF'.comp hQ)).prod hB)
    exact ComputableInPolyTime.bool_xor.comp
      ((ComputableInPolyTime.bool_xor.comp (hAcc.prod ha0)).prod ha1)
  let encQ := encPair (encPair encOPar (encList encBool)) (encPair encNat encNat)
  have hLeft : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × (ℕ × ℕ) => q.1)
      encQ (encPair encOPar (encList encBool)) := ComputableInPolyTime.fst _ _
  have hOr : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × (ℕ × ℕ) => q.1.2)
      encQ (encList encBool) := (ComputableInPolyTime.snd _ _).comp hLeft
  have hF : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × (ℕ × ℕ) => q.2.1)
      encQ encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hE : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List Bool) × (ℕ × ℕ) => q.2.2)
      encQ encNat := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hParB := hFacePar.comp (hLeft.prod hF)
  have hFlip : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × (ℕ × ℕ) =>
        q.1.2.zipIdx.map fun x => if x.2 = q.2.2 then !x.1 else x.1)
      encQ (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encBool).comp hOr) ?_
    let encM := encPair encQ (encPair encBool encUnary)
    have hQ : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × List Bool) × (ℕ × ℕ)) × (Bool × ℕ) =>
        r.1) encM encQ := ComputableInPolyTime.fst _ _
    have hB : ComputableInPolyTime (fun r : (((ℕ × List ℕ) × List Bool) × (ℕ × ℕ)) × (Bool × ℕ) =>
        r.2.1) encM encBool :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hIdx : ComputableInPolyTime
        (fun r : (((ℕ × List ℕ) × List Bool) × (ℕ × ℕ)) × (Bool × ℕ) => r.2.2) encM encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encBool encUnary).comp
          (ComputableInPolyTime.snd encQ (encPair encBool encUnary)))
    convert ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hIdx (hE.comp hQ))
      (ComputableInPolyTime.bool_not.comp hB) hB using 1
    funext r; by_cases h : r.2.2 = r.1.2.2 <;> simp [h]
  exact ComputableInPolyTime.ite' hParB hOr hFlip

/-- `kasteleynOrient` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_kasteleynOrient :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => kasteleynOrient p.1 p.2)
      encGraphRotationCertificate (encList encBool) := by
  let encIn := encGraphRotationCertificate
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp
      (encGraph_edges_polyTime (ComputableInPolyTime.fst _ _))
  have hInit : ComputableInPolyTime
      (fun p : Graph × RotationCertificate => List.replicate p.1.edges.length false)
      encIn (encList encBool) := by
    have hmap : ComputableInPolyTime
        (fun p : Graph × RotationCertificate => (List.range p.1.edges.length).map (fun _ => false))
        encIn (encList encBool) :=
      (ComputableInPolyTime.map (ComputableInPolyTime.const false)).comp
        (ComputableInPolyTime.unary_range' hMu)
    convert hmap using 1
    funext p; simp [List.map_const']
  have hEncBoolLen : ∀ l : List Bool,
      (encList encBool l).length = (2 * (encBool false).length + 1) * l.length := by
    intro l
    rw [length_encList]
    have hmap : (l.map fun x => 2 * (encBool x).length + 1) =
        List.replicate l.length (2 * (encBool false).length + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < l.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_replicate]
        have hb : (encBool (l[i]'hi')).length = (encBool false).length := by
          cases l[i]'hi' <;> rfl
        rw [hb]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hFold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := fun (par : ℕ × List ℕ) st pair => orientStep par.1 par.2 st pair)
    (hMu.prod computableInPolyTime_faceMapList) computableInPolyTime_dualForest hInit
    computableInPolyTime_orientStep (.const 0) (fun p st pair _ => by
      have hlen :
          (orientStep p.1.edges.length (faceMapList p.1 p.2) st pair).length = st.length := by
        unfold orientStep; split_ifs <;> simp
      rw [hEncBoolLen, hEncBoolLen, hlen]; omega)
  convert hFold using 1
  funext p; rfl

end Papers.arxiv_1001_0464
