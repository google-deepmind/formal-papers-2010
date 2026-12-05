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

public import Papers.arxiv_1001_0464.PlanarSurgery

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Face-Orbit Surgery Tracking and Subdivision Polynomial-Time Certificates

Companion to `PlanarSurgery` providing:
* Permutation cycle-surgery lemmas (`perm_sameCycle_swap_mul_of_not_sameCycle`,
  `perm_sameCycle_swap_mul_of_avoid`) tracking cofaciality across vertex merges.
* Exact `faceNext` transport lemmas for vertex relabeling, vertex-list cleanup, and disjoint union
  (`decode_relabel_faceNext`, `decode_of_edges_eq_faceNext`, `decode_appendDisjoint_faceNext`).
* Polynomial-time Turing-machine certificates for `subdivideEdgeWithPinGraph` and
  `subdivideEdgeWithPinCert`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM

/-! ### Cycle-Surgery Face Tracking -/

/-- Multiplying on the left by `swap h k` joins the two distinct `f`-cycles of `h` and `k`. -/
theorem perm_sameCycle_swap_mul_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (f : Equiv.Perm α) (h k a b : α)
    (hnc : ¬ f.SameCycle h k) (ha : f.SameCycle h a) (hb : f.SameCycle k b) :
    (Equiv.swap h k * f).SameCycle a b := by
  have hreach : ∀ h' k' x : α, ¬ f.SameCycle h' k' → f.SameCycle h' x →
      (Equiv.swap h' k' * f).SameCycle x k' := by
    intro h' k' x hnc' hx'
    have hxf : f.SameCycle x (f.symm h') :=
      hx'.symm.trans (by simpa using (Equiv.Perm.sameCycle_apply_left (f := f)).mpr .rfl)
    have hex : ∃ n : ℕ, f^[n] x = f.symm h' := by
      obtain ⟨n, hn⟩ := hxf.exists_nat_pow_eq
      exact ⟨n, by simpa [Equiv.Perm.iterate_eq_pow] using hn⟩
    classical
    let m := Nat.find hex
    have hm : f^[m] x = f.symm h' := Nat.find_spec hex
    have hiter : ∀ j ≤ m, (Equiv.swap h' k' * f)^[j] x = f^[j] x := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          have hne1 : f (f^[j] x) ≠ h' := fun he =>
            Nat.find_min hex (show j < m by omega) (by rw [← he, Equiv.symm_apply_apply])
          have hne2 : f (f^[j] x) ≠ k' := fun he => by
            have h1 : f.SameCycle x (f^[j + 1] x) :=
              ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
            rw [Function.iterate_succ_apply', he] at h1
            exact hnc' (hx'.trans h1)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hstep : (Equiv.swap h' k' * f)^[m + 1] x = k' := by
      rw [Function.iterate_succ_apply', hiter m le_rfl, hm]
      simp [Equiv.Perm.mul_apply]
    exact ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hstep]⟩
  have h1 := hreach h k a hnc ha
  have h2 := hreach h k h hnc .rfl
  have h3 : (Equiv.swap h k * f).SameCycle b h := by
    rw [Equiv.swap_comm]; exact hreach k h b (fun hc => hnc hc.symm) hb
  exact h1.trans (h2.symm.trans h3.symm)

/-- If `f^[n] a = b` without landing on `h` or `k` at steps `1, …, n`, then `a` and `b` stay in
the same cycle of `swap h k * f`. -/
theorem perm_sameCycle_swap_mul_of_avoid {α : Type*} [DecidableEq α]
    (f : Equiv.Perm α) (h k a b : α) (n : ℕ) (hreach : f^[n] a = b)
    (havoid : ∀ j < n, f^[j + 1] a ≠ h ∧ f^[j + 1] a ≠ k) :
    (Equiv.swap h k * f).SameCycle a b := by
  have hiter : ∀ j ≤ n, (Equiv.swap h k * f)^[j] a = f^[j] a := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        have ha := havoid j (by omega)
        rw [Function.iterate_succ_apply'] at ha
        exact Equiv.swap_apply_of_ne_of_ne ha.1 ha.2
  exact ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hiter n le_rfl, hreach]⟩

/-- Exact `faceNext` transport under vertex relabeling with the same certificate `c`. -/
theorem decode_relabel_faceNext {G : Graph} {c : RotationCertificate} (f : ℕ → ℕ)
    (hrot : verifyRotation G c = true) (hrot' : verifyRotation (G.relabel f) c = true)
    (d : Dart G) :
    (decode (G.relabel f) c hrot').faceNext (Dart.relabelEquiv G f d) =
      Dart.relabelEquiv G f ((decode G c hrot).faceNext d) := by
  have hrotEq : ∀ a : Dart G,
      (decode (G.relabel f) c hrot').rotate (Dart.relabelEquiv G f a) =
        Dart.relabelEquiv G f ((decode G c hrot).rotate a) := fun a => by
    apply (Dart.indexEquiv (G.relabel f)).injective; apply Fin.ext
    change ((decode (G.relabel f) c hrot').rotate (Dart.relabelEquiv G f a)).index =
      (Dart.relabelEquiv G f ((decode G c hrot).rotate a)).index
    rw [index_decode_rotate hrot']
    have hidx : ∀ x : Dart G, (Dart.relabelEquiv G f x).index = x.index := fun ⟨⟨_, _⟩, _⟩ => rfl
    rw [hidx, hidx, ← index_decode_rotate hrot]
  apply (decode (G.relabel f) c hrot').rotate.injective
  change (decode (G.relabel f) c hrot').rotate
    ((decode (G.relabel f) c hrot').rotate.symm (Dart.relabelEquiv G f d).reverse) = _
  rw [Equiv.apply_symm_apply, hrotEq, ← Dart.reverse_relabelEquiv]
  exact congrArg (Dart.relabelEquiv G f) (Equiv.apply_symm_apply _ d.reverse).symm

/-- Exact `faceNext` transport when `G.edges = H.edges` with the same certificate `c`. -/
theorem decode_of_edges_eq_faceNext {G H : Graph} {c : RotationCertificate}
    (hEdges : G.edges = H.edges)
    (hrot : verifyRotation G c = true) (hrot' : verifyRotation H c = true) (d : Dart G) :
    let e : Dart G ≃ Dart H := (finCongr (by rw [hEdges])).prodCongr (Equiv.refl Bool)
    (decode H c hrot').faceNext (e d) = e ((decode G c hrot).faceNext d) := by
  intro e
  have hidx : ∀ x : Dart G, (e x).index = x.index := fun ⟨⟨_, _⟩, _⟩ => by simp [e, Dart.index]
  have hrotEq : ∀ a : Dart G, (decode H c hrot').rotate (e a) = e ((decode G c hrot).rotate a) :=
    fun a => by
      apply (Dart.indexEquiv H).injective; apply Fin.ext
      change ((decode H c hrot').rotate (e a)).index = (e ((decode G c hrot).rotate a)).index
      rw [index_decode_rotate hrot', hidx, hidx, ← index_decode_rotate hrot]
  apply (decode H c hrot').rotate.injective
  change (decode H c hrot').rotate ((decode H c hrot').rotate.symm (e d).reverse) = _
  rw [Equiv.apply_symm_apply, hrotEq]
  exact congrArg e (Equiv.apply_symm_apply _ d.reverse).symm

/-- Embed a dart of `G` into `appendDisjointGraph G H`. -/
@[expose] def appendDisjointDartL {G H : Graph} (d : Dart G) : Dart (appendDisjointGraph G H) :=
  (⟨d.1.val, by rw [appendDisjointGraph_edges, List.length_append]; omega⟩, d.2)

/-- Embed a dart of `H` into `appendDisjointGraph G H`. -/
@[expose] def appendDisjointDartR {G H : Graph} (d : Dart H) : Dart (appendDisjointGraph G H) :=
  (⟨G.edges.length + d.1.val, by rw [appendDisjointGraph_edges, List.length_append]; omega⟩, d.2)

@[simp] theorem appendDisjointDartL_index {G H : Graph} (d : Dart G) :
    (appendDisjointDartL (H := H) d).index = d.index := by
  rcases d with ⟨⟨_, _⟩, _⟩; rfl

@[simp] theorem appendDisjointDartR_index {G H : Graph} (d : Dart H) :
    (appendDisjointDartR (G := G) d).index = 2 * G.edges.length + d.index := by
  rcases d with ⟨⟨_, _⟩, b⟩; cases b <;> simp [appendDisjointDartR, Dart.index] <;> omega

@[simp] theorem appendDisjointDartL_vertex {G H : Graph} (d : Dart G) :
    (appendDisjointDartL (H := H) d).vertex = d.vertex := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  cases b <;>
    simp [appendDisjointDartL, Dart.vertex, Graph.edgeEndpoint, List.getElem?_append_left hi]

@[simp] theorem appendDisjointDartR_vertex {G H : Graph} (d : Dart H) :
    (appendDisjointDartR (G := G) d).vertex = d.vertex := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  cases b <;>
    simp [appendDisjointDartR, Dart.vertex, Graph.edgeEndpoint,
      List.getElem?_append_right (Nat.le_add_right _ _)]

theorem appendDisjointDartL_ne_appendDisjointDartR {G H : Graph} (g : Dart G) (h : Dart H) :
    appendDisjointDartL g ≠ appendDisjointDartR h := by
  intro heq
  have h1 := congrArg (fun d : Dart (appendDisjointGraph G H) => d.1.val) heq
  dsimp only [appendDisjointDartL, appendDisjointDartR] at h1
  have := g.1.isLt; omega

/-- Exact `faceNext` formulas on `appendDisjointGraph G H` with `appendDisjointCert`. -/
theorem decode_appendDisjoint_faceNext {G H : Graph} {cG cH : RotationCertificate}
    (hrG : verifyRotation G cG = true) (hrH : verifyRotation H cH = true)
    (hr' : verifyRotation (appendDisjointGraph G H)
      (appendDisjointCert G.edges.length cG cH) = true) :
    let rG := decode G cG hrG
    let rH := decode H cH hrH
    let r' := decode (appendDisjointGraph G H) (appendDisjointCert G.edges.length cG cH) hr'
    (∀ g : Dart G, r'.faceNext (appendDisjointDartL g) = appendDisjointDartL (rG.faceNext g)) ∧
    (∀ h : Dart H, r'.faceNext (appendDisjointDartR h) = appendDisjointDartR (rH.faceNext h)) ∧
    (∀ g : Dart G, ∀ h : Dart H,
      ¬ r'.faceNext.SameCycle (appendDisjointDartL g) (appendDisjointDartR h)) := by
  intro rG rH r'
  have hlenG : cG.successor.length = 2 * G.edges.length := length_of_verifyRotation hrG
  have hlenH : cH.successor.length = 2 * H.edges.length := length_of_verifyRotation hrH
  have hrotL : ∀ g : Dart G,
      r'.rotate (appendDisjointDartL g) = appendDisjointDartL (rG.rotate g) := fun g => by
    apply (Dart.indexEquiv (appendDisjointGraph G H)).injective; apply Fin.ext
    change (r'.rotate (appendDisjointDartL g)).index = (appendDisjointDartL (rG.rotate g)).index
    rw [index_decode_rotate hr']
    have hi1 : (appendDisjointDartL (H := H) g).index = g.index := by
      rcases g with ⟨⟨_, _⟩, _⟩; rfl
    have hi2 : (appendDisjointDartL (H := H) (rG.rotate g)).index = (rG.rotate g).index := by
      rcases rG.rotate g with ⟨⟨_, _⟩, _⟩; rfl
    have hlt : g.index < cG.successor.length := by rw [hlenG]; exact dart_index_lt g
    rw [hi1, hi2]
    dsimp only [rG]
    rw [index_decode_rotate hrG, appendDisjointCert_successor]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
      ← List.getD_eq_getElem _ 0 hlt]
  have hrotR : ∀ h : Dart H,
      r'.rotate (appendDisjointDartR h) = appendDisjointDartR (rH.rotate h) := fun h => by
    apply (Dart.indexEquiv (appendDisjointGraph G H)).injective; apply Fin.ext
    change (r'.rotate (appendDisjointDartR h)).index = (appendDisjointDartR (rH.rotate h)).index
    rw [index_decode_rotate hr']
    have hi1 : (appendDisjointDartR (G := G) h).index = 2 * G.edges.length + h.index := by
      rcases h with ⟨⟨_, _⟩, _⟩; simp [appendDisjointDartR, Dart.index]; omega
    have hi2 : (appendDisjointDartR (G := G) (rH.rotate h)).index =
        (rH.rotate h).index + 2 * G.edges.length := by
      rcases rH.rotate h with ⟨⟨_, _⟩, _⟩; simp [appendDisjointDartR, Dart.index]; omega
    have hlt : h.index < cH.successor.length := by rw [hlenH]; exact dart_index_lt h
    rw [hi1, hi2]
    dsimp only [rH]
    rw [index_decode_rotate hrH, appendDisjointCert_successor]
    rw [List.getD_eq_getElem _ _ (by simp [hlenG]; omega),
      List.getElem_append_right (by rw [hlenG]; omega), List.getElem_map]
    have hsub : 2 * G.edges.length + h.index - cG.successor.length = h.index := by
      rw [hlenG]; omega
    simp only [hsub, ← List.getD_eq_getElem _ 0 hlt]
  have hfnL : ∀ g : Dart G,
      r'.faceNext (appendDisjointDartL g) = appendDisjointDartL (rG.faceNext g) := fun g => by
    apply r'.rotate.injective
    change r'.rotate (r'.rotate.symm (appendDisjointDartL g).reverse) = _
    rw [Equiv.apply_symm_apply, hrotL]
    exact congrArg appendDisjointDartL (Equiv.apply_symm_apply rG.rotate g.reverse).symm
  have hfnR : ∀ h : Dart H,
      r'.faceNext (appendDisjointDartR h) = appendDisjointDartR (rH.faceNext h) := fun h => by
    apply r'.rotate.injective
    change r'.rotate (r'.rotate.symm (appendDisjointDartR h).reverse) = _
    rw [Equiv.apply_symm_apply, hrotR]
    exact congrArg appendDisjointDartR (Equiv.apply_symm_apply rH.rotate h.reverse).symm
  refine ⟨hfnL, hfnR, fun g h hsc => ?_⟩
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have hiter : ∀ k, r'.faceNext^[k] (appendDisjointDartL g) =
      appendDisjointDartL (rG.faceNext^[k] g) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfnL]
  rw [hiter n] at hn
  have hv := congrArg (fun d : Dart (appendDisjointGraph G H) => d.1.val) hn
  dsimp only [appendDisjointDartL, appendDisjointDartR] at hv
  have hlt := (rG.faceNext^[n] g).1.isLt
  omega

/-! ### Subdivision Polynomial-Time Certificates -/

theorem computableInPolyTime_subdivideEdgeWithPinGraph :
    ComputableInPolyTime
      (fun p : Graph × (ℕ × (ℕ × ℕ)) => subdivideEdgeWithPinGraph p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encGraph (encPair encNat (encPair encNat encNat))) encGraph := by
  let encIn := encPair encGraph (encPair encNat (encPair encNat encNat))
  have hG : ComputableInPolyTime (fun p : Graph × (ℕ × (ℕ × ℕ)) => p.1) encIn encGraph := by
    fun_prop
  have hE : ComputableInPolyTime (fun p : Graph × (ℕ × (ℕ × ℕ)) => p.2.1) encIn encNat := by
    fun_prop
  have hW : ComputableInPolyTime (fun p : Graph × (ℕ × (ℕ × ℕ)) => p.2.2.1) encIn encNat := by
    fun_prop
  have hP : ComputableInPolyTime (fun p : Graph × (ℕ × (ℕ × ℕ)) => p.2.2.2) encIn encNat := by
    fun_prop
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hUV : ComputableInPolyTime (fun p : Graph × (ℕ × (ℕ × ℕ)) => p.1.edges.getD p.2.1 (0, 0))
      encIn (encPair encNat encNat) := listGetD_binary_encList (0, 0) hEs hE
  have hV' := ComputableInPolyTime.listAppend' hVs
    (ComputableInPolyTime.cons' hW (ComputableInPolyTime.cons' hP (ComputableInPolyTime.const [])))
  have hPar := hE.prod (((ComputableInPolyTime.fst _ _).comp hUV).prod hW)
  have hZip := (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hEs
  let encB := encPair (encPair encNat (encPair encNat encNat))
    (encPair (encPair encNat encNat) encUnary)
  have hBody : ComputableInPolyTime
      (fun x : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        if x.2.2 = x.1.1 then x.1.2 else x.2.1) encB (encPair encNat encNat) := by
    have hq2 : ComputableInPolyTime
        (fun x : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => x.2.2) encB encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have h1 : ComputableInPolyTime
        (fun x : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => x.1.1) encB encNat := by fun_prop
    have h2 : ComputableInPolyTime
        (fun x : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => x.1.2) encB (encPair encNat encNat) := by
      fun_prop
    have h3 : ComputableInPolyTime
        (fun x : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => x.2.1) encB (encPair encNat encNat) := by
      fun_prop
    convert ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq2 h1) h2 h3 using 1
    funext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp only [decide_eq_true_eq]
  have hPref := ComputableInPolyTime.mapWith hBody hPar hZip
  have hTail := ComputableInPolyTime.cons' (hW.prod ((ComputableInPolyTime.snd _ _).comp hUV))
    (ComputableInPolyTime.cons' (hW.prod hP) (ComputableInPolyTime.const []))
  exact encGraph_mk_polyTime hV' (ComputableInPolyTime.listAppend' hPref hTail)

theorem computableInPolyTime_subdivideEdgeWithPinCert :
    ComputableInPolyTime (fun p : RotationCertificate × ℕ => subdivideEdgeWithPinCert p.1 p.2)
      (encPair encRotationCertificate encNat) encRotationCertificate := by
  let encIn := encPair encRotationCertificate encNat
  have hS : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1.successor)
      encIn (encList encNat) := computableInPolyTime_successor.comp (ComputableInPolyTime.fst _ _)
  have hE : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.2) encIn encNat := by
    fun_prop
  have hM2 : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1.successor.length)
      encIn encNat := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encNat).comp hS)
  have hDv : ComputableInPolyTime (fun p : RotationCertificate × ℕ => 2 * p.2 + 1)
      encIn encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hE)).prod
        (ComputableInPolyTime.const 1))
  have hNext : ComputableInPolyTime
      (fun p : RotationCertificate × ℕ => p.1.successor.getD (2 * p.2 + 1) 0) encIn encNat :=
    listGetD_binary_encList 0 hS hDv
  have hM2p1 : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1.successor.length + 1)
      encIn encNat :=
    ComputableInPolyTime.binary_add.comp (hM2.prod (ComputableInPolyTime.const 1))
  have hM2p2 : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1.successor.length + 2)
      encIn encNat :=
    ComputableInPolyTime.binary_add.comp (hM2.prod (ComputableInPolyTime.const 2))
  have hM2p3 : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1.successor.length + 3)
      encIn encNat :=
    ComputableInPolyTime.binary_add.comp (hM2.prod (ComputableInPolyTime.const 3))
  have hPar := hDv.prod (hM2.prod hM2p1)
  have hZip := (ComputableInPolyTime.zipIdx encNat).comp hS
  let encB := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encUnary)
  have hBody : ComputableInPolyTime
      (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        if x.2.2 = x.1.1 then x.1.2.1 else if x.2.1 = x.1.1 then x.1.2.2 else x.2.1)
      encB encNat := by
    have hq2 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.2) encB encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hq1 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.1) encB encNat := by
      fun_prop
    have hd : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.1) encB encNat := by
      fun_prop
    have hm0 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.1) encB encNat := by
      fun_prop
    have hm1 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.2) encB encNat := by
      fun_prop
    have hIn := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq1 hd) hm1 hq1
    have hOut := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq2 hd) hm0 hIn
    convert hOut using 1
    funext ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩; simp only [decide_eq_true_eq]
  have hPref := ComputableInPolyTime.mapWith hBody hPar hZip
  have hMid : ComputableInPolyTime
      (fun p : RotationCertificate × ℕ =>
        if p.1.successor.getD (2 * p.2 + 1) 0 = 2 * p.2 + 1 then p.1.successor.length + 1
        else p.1.successor.getD (2 * p.2 + 1) 0) encIn encNat := by
    convert ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hNext hDv) hM2p1 hNext
      using 1
    funext _; simp only [decide_eq_true_eq]
  have hTail := ComputableInPolyTime.cons' hM2p2
    (ComputableInPolyTime.cons' hMid
      (ComputableInPolyTime.cons' hDv
        (ComputableInPolyTime.cons' hM2p3 (ComputableInPolyTime.const []))))
  exact encRotationCertificate_mk_polyTime (ComputableInPolyTime.listAppend' hPref hTail)

end Papers.arxiv_1001_0464
