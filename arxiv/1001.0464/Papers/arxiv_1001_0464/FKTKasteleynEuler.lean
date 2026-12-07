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

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentCounts
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpace
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceCounts
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple-Cycle Interior Euler Parity and Kasteleyn Even-Cycle Parity

Proves the topological core of Kasteleyn's theorem on componentwise numerically genus-zero
rotation systems (`Cslib.Complexity.Graph.RotationSystem`):

* `euler_interior_parity`: for any simple directed cycle `C` and face 2-coloring `q` whose boundary
  is `C` with `q = true` on the forward darts of `C`, `(F_pos + E_in) ≡ 1 + V_in (mod 2)` (proved
  by induction on the number of exterior edges via `exists_numericalGenusZero_deleteNonloopEdge`
  and `numericalGenusZero_iff_component_cards`).
* `kasteleyn_simple_even_cycle_parity`: every simple alternating even cycle `C` of length `2 * t`
  whose vertex set is closed under a perfect matching `M₁` has odd clockwise agreement count under
  any Kasteleyn orientation.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate
open scoped BigOperators Matrix

/-! ### Boolean Parity Helpers -/

private theorem bool_sum_const_true {α : Type*} (s : Finset α) :
    (∑ _ ∈ s, (true : Bool)) = decide (s.card % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mod, zero_ne_one, decide_false]
      rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha, Bool.add_eq_xor]
      by_cases h : s.card % 2 = 1
      · have h2 : ¬ ((s.card + 1) % 2 = 1) := by omega
        simp [h, h2]
      · have h2 : (s.card + 1) % 2 = 1 := by omega
        simp [h, h2]

private theorem bool_sum_ite_true {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ x ∈ s, if P x then (true : Bool) else false) = decide ((s.filter P).card % 2 = 1) := by
  classical
  have h0 : (false : Bool) = (0 : Bool) := rfl
  simp_rw [h0]
  rw [← Finset.sum_filter, bool_sum_const_true]

private theorem faceOrientParity_eq_sum {G : Graph} (r : RotationSystem G)
    (orient : Fin G.edges.length → Bool) (f : r.Face) [DecidableEq r.Face] :
    faceOrientParity r orient f =
      ∑ d : Dart G, if (Quotient.mk _ d : r.Face) = f then agrees orient d else false := by
  classical
  rw [faceOrientParity_eq_decide]
  rw [← bool_sum_ite_true Finset.univ (fun d : Dart G =>
    (Quotient.mk _ d : r.Face) = f ∧ agrees orient d = true)]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h1 : (Quotient.mk _ d : r.Face) = f
  · cases h2 : agrees orient d <;> simp [h1]
  · simp [h1]

/-! ### Cycle Exactness and Face-Color Constancy Along Simple Cycles -/

private theorem simpleCycle_vertexEven {G : Graph} {L : ℕ}
    (_hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (C : SimpleDirectedCycle G L) :
    G.VertexEven (fun e => decide (∃ t : Fin L, (C.dart t).1 = e)) := by
  classical
  have hLpos : 0 < L := by have := C.hL; omega
  let prev (t : Fin L) : Fin L := ⟨(t.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
  have hstep_prev : ∀ t : Fin L, ((prev t).val + 1) % L = t.val := fun t => by
    simp only [prev]
    have ht := t.isLt
    by_cases h0 : t.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (show L - 1 < L by omega), Nat.sub_add_cancel hLpos]
    · have h1 : t.val + L - 1 = L + (t.val - 1) := by omega
      have h2 : t.val - 1 < L := by omega
      have h3 : 1 ≤ t.val := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel h3, Nat.mod_eq_of_lt ht]
  have hprev_rev : ∀ t : Fin L, (C.dart (prev t)).reverse.vertex = (C.dart t).vertex := fun t => by
    rw [C.step (prev t)]
    congr 1; congr 1
    exact Fin.ext (hstep_prev t)
  have hprev_ne : ∀ t : Fin L, prev t ≠ t := fun t h => by
    have h1 := congrArg Fin.val h
    have ht := t.isLt
    have hL := C.hL
    simp only [prev] at h1
    by_cases h0 : t.val = 0
    · rw [h0] at h1; simp [Nat.mod_eq_of_lt (show L - 1 < L by omega)] at h1; omega
    · have h2 : t.val + L - 1 = L + (t.val - 1) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (show t.val - 1 < L by omega)] at h1; omega
  intro v
  unfold vertexParity
  have h0f : (0 : Bool) = false := rfl
  by_cases hv : ∃ t : Fin L, (C.dart t).vertex = v
  · obtain ⟨t₀, ht₀⟩ := hv
    let d₁ := C.dart t₀
    let d₂ := (C.dart (prev t₀)).reverse
    have hd12 : d₁ ≠ d₂ := fun h => hprev_ne t₀ (C.e_inj (congrArg Prod.fst h).symm)
    have honly : ∀ d : Dart G,
        (if d.vertex = v then decide (∃ t, (C.dart t).1 = d.1) else 0) =
          (if d = d₁ then true else 0) + (if d = d₂ then true else 0) := by
      intro d
      by_cases hdv : d.vertex = v
      · by_cases he : ∃ t : Fin L, (C.dart t).1 = d.1
        · obtain ⟨t, ht⟩ := he
          have hcases : d = C.dart t ∨ d = (C.dart t).reverse := by
            rcases d with ⟨e, b⟩; rcases hdt : C.dart t with ⟨e', b'⟩
            have : e' = e := by simpa [hdt] using ht
            subst this; cases b <;> cases b' <;> simp [Dart.reverse]
          rcases hcases with rfl | rfl
          · have hteq : t = t₀ := C.v_inj (hdv.trans ht₀.symm)
            subst hteq
            simp [hdv, d₁, hd12, h0f]
          · have hnext_eq : (⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t₀ :=
              C.v_inj ((C.step t).symm.trans (hdv.trans ht₀.symm))
            have hteq : t = prev t₀ := by
              have hval : (t.val + 1) % L = t₀.val := congrArg Fin.val hnext_eq
              have htlt := t.isLt; have ht0lt := t₀.isLt
              ext; simp only [prev]
              by_cases hlast : t.val + 1 = L
              · have ht00 : t₀.val = 0 := by
                  rw [hlast, Nat.mod_self] at hval; exact hval.symm
                rw [ht00]; simp [Nat.mod_eq_of_lt (show L - 1 < L by omega)]; omega
              · have hlt : t.val + 1 < L := by omega
                rw [Nat.mod_eq_of_lt hlt] at hval
                have : t₀.val + L - 1 = L + t.val := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt htlt]
            subst hteq
            simp only [hdv, ↓reduceIte, d₂, hd12.symm, h0f, Bool.add_eq_xor, Bool.false_xor]
            exact decide_eq_true_eq.mpr ⟨prev t₀, rfl⟩
        · have hne1 : d ≠ d₁ := fun h => he ⟨t₀, congrArg (fun x : Dart G => x.1) h.symm⟩
          have hne2 : d ≠ d₂ := fun h => he ⟨prev t₀, by
            simpa [d₂, Dart.reverse] using congrArg (fun x : Dart G => x.1) h.symm⟩
          simp [hdv, he, hne1, hne2, h0f]
      · have hne1 : d ≠ d₁ := fun h => hdv (h ▸ ht₀)
        have hne2 : d ≠ d₂ := fun h => hdv (h ▸ (hprev_rev t₀).trans ht₀)
        simp [hdv, hne1, hne2, h0f]
    simp_rw [honly]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [Bool.add_eq_xor]
  · change (∑ d : Dart G, if d.vertex = v then decide (∃ t, (C.dart t).1 = d.1) else 0) = 0
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hdv : d.vertex = v
    · rw [ite_eq_left hdv, h0f, decide_eq_false_iff_not]
      rintro ⟨t, ht⟩
      have hcases : d = C.dart t ∨ d = (C.dart t).reverse := by
        rcases d with ⟨e, b⟩; rcases hdt : C.dart t with ⟨e', b'⟩
        have : e' = e := by simpa [hdt] using ht
        subst this; cases b <;> cases b' <;> simp [Dart.reverse]
      rcases hcases with rfl | rfl
      · exact hv ⟨t, hdv⟩
      · exact hv ⟨⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩, (C.step t).symm.trans hdv⟩
    · rw [ite_eq_right hdv]

/-- Along a simple directed cycle `C`, any face coloring `q` with `faceBoundary q = x_C` is
constant on the forward darts `C.dart t` (and takes the opposite color on `(C.dart t).reverse`). -/
private theorem simpleCycle_faceColor_const {G : Graph} (r : RotationSystem G) {L : ℕ}
    (C : SimpleDirectedCycle G L) (q : r.Face → Bool)
    (hq : r.faceBoundary q = fun e => decide (∃ t : Fin L, (C.dart t).1 = e)) :
    ∀ t : Fin L,
      q (Quotient.mk _ (C.dart t)) = q (Quotient.mk _ (C.dart ⟨0, by have := C.hL; omega⟩)) := by
  have hLpos : 0 < L := by have := C.hL; omega
  have hstep_eq : ∀ t : Fin L,
      q (Quotient.mk _ (C.dart ⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩)) =
        q (Quotient.mk _ (C.dart t)) := by
    intro t
    let t' : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩
    have htt' : t ≠ t' := fun h => by
      have h1 := congrArg Fin.val h
      have ht := t.isLt; have hL := C.hL
      simp only [t'] at h1
      by_cases hlast : t.val + 1 = L
      · rw [hlast, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    let a := (C.dart t).reverse
    let b := C.dart t'
    have hab_v : a.vertex = b.vertex := C.step t
    have hsum := r.sum_faceBoundary_rotationInterval q a b hab_v
    have hne_ab : a ≠ b := fun h =>
      htt' (C.e_inj (by simpa [a, b, Dart.reverse] using congrArg (fun x : Dart G => x.1) h))
    have hb_mem : b ∈ r.rotationInterval a b := by
      unfold RotationSystem.rotationInterval
      have hd_pos : 0 < r.rotationDistance a b := by
        by_contra h0
        have h0' : r.rotationDistance a b = 0 := by omega
        have := r.pow_rotationDistance a b hab_v
        rw [h0', pow_zero, Equiv.Perm.one_apply] at this
        exact hne_ab this
      refine Finset.mem_image.mpr
        ⟨r.rotationDistance a b - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hd_pos]
      exact r.pow_rotationDistance a b hab_v
    have ha_notMem : a ∉ r.rotationInterval a b := by
      intro hm
      obtain ⟨k, hk, hka⟩ := Finset.mem_image.mp hm
      have hklt := Finset.mem_range.mp hk
      set hdist := r.rotationDistance a b
      have hstep : (r.rotate ^ (k + 1)) a = a := hka
      have hback : (r.rotate ^ (hdist - (k + 1))) a = b := by
        have hpow : (r.rotate ^ hdist) a = b := r.pow_rotationDistance a b hab_v
        rw [show hdist = (hdist - (k + 1)) + (k + 1) from by omega, pow_add,
          Equiv.Perm.mul_apply, hstep] at hpow
        exact hpow
      exact r.pow_ne_of_lt_rotationDistance a b hab_v (k := hdist - (k + 1)) (by omega) hback
    have honly : (∑ d ∈ r.rotationInterval a b, r.faceBoundary q d.1) = true := by
      rw [Finset.sum_eq_single b]
      · rw [hq]; simp [b]
      · intro d hd hdb
        rw [hq]
        change decide (∃ s : Fin L, (C.dart s).1 = d.1) = false
        rw [decide_eq_false_iff_not]
        rintro ⟨s, hs⟩
        have hdv : d.vertex = b.vertex :=
          (r.vertex_of_mem_rotationInterval a b d hd).trans hab_v
        have hcases : d = C.dart s ∨ d = (C.dart s).reverse := by
          rcases d with ⟨e, bl⟩; rcases hds : C.dart s with ⟨e', bl'⟩
          have : e' = e := by simpa [hds] using hs
          subst this; cases bl <;> cases bl' <;> simp [Dart.reverse]
        rcases hcases with rfl | rfl
        · exact hdb (congrArg C.dart (C.v_inj hdv))
        · have hs' : (⟨(s.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t' :=
            C.v_inj ((C.step s).symm.trans hdv)
          have hst : s = t := by
            have hv : (s.val + 1) % L = (t.val + 1) % L := congrArg Fin.val hs'
            have hslt := s.isLt; have htlt := t.isLt
            ext
            by_cases h1 : s.val + 1 = L <;> by_cases h2 : t.val + 1 = L
            · omega
            · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (show t.val + 1 < L by omega)] at hv; omega
            · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (show s.val + 1 < L by omega)] at hv; omega
            · rw [Nat.mod_eq_of_lt (show s.val + 1 < L by omega),
                Nat.mod_eq_of_lt (show t.val + 1 < L by omega)] at hv; omega
          subst hst
          exact ha_notMem hd
      · intro h; exact absurd hb_mem h
    rw [honly] at hsum
    have hbd := r.faceBoundary_dart q (C.dart t)
    rw [hq] at hbd
    have hbd' : (true : Bool) = q (Quotient.mk _ (C.dart t)) ^^ q (Quotient.mk _ a) := by
      simpa [a] using hbd
    rw [Bool.add_eq_xor] at hsum
    cases h1 : q (Quotient.mk _ b) <;> cases h2 : q (Quotient.mk _ a) <;>
      cases h3 : q (Quotient.mk _ (C.dart t)) <;>
      simp_all
  have hnat : ∀ k : ℕ, (hk : k < L) →
      q (Quotient.mk _ (C.dart ⟨k, hk⟩)) = q (Quotient.mk _ (C.dart ⟨0, hLpos⟩)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hstep := hstep_eq ⟨k, by omega⟩
        have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hk
        have heq : (⟨(k + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨k + 1, hk⟩ := Fin.ext hmod
        rw [heq] at hstep
        exact hstep.trans (ih (by omega))
  intro t
  exact hnat t.val t.isLt

/-! ### Simple-Cycle Interior Euler Parity via Exterior Edge Deletion -/

/-- Base case of interior Euler parity (0 exterior edges): summing componentwise Euler over all
edge components yields `(F_pos + E_in) % 2 = (1 + V_in) % 2`. -/
private theorem euler_interior_parity_base {G : Graph} (r : RotationSystem G)
    (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (_hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hr : r.NumericalGenusZero)
    {L : ℕ} (C : SimpleDirectedCycle G L) (q : r.Face → Bool)
    (hq : r.faceBoundary q = fun e => decide (∃ t : Fin L, (C.dart t).1 = e))
    (hq_pos : ∀ t : Fin L, q (Quotient.mk _ (C.dart t)) = true)
    (hNoExt : ∀ e : Fin G.edges.length,
      q (Quotient.mk _ (e, false)) = true ∨ q (Quotient.mk _ (e, true)) = true) :
    let E_in := Finset.univ.filter (fun e : Fin G.edges.length =>
      q (Quotient.mk _ (e, false)) = true ∧ q (Quotient.mk _ (e, true)) = true)
    let V_in := G.vertices.toFinset.filter (fun v =>
      (∀ t : Fin L, (C.dart t).vertex ≠ v) ∧
        ∃ d : Dart G, d.vertex = v ∧ q (Quotient.mk _ d) = true)
    (Nat.card {f : r.Face // q f = true} + E_in.card) % 2 = (1 + V_in.card) % 2 := by
  classical
  have : Finite r.Face := Quotient.finite _
  let : Fintype r.Face := Fintype.ofFinite r.Face
  dsimp only
  have hLpos : 0 < L := by have := C.hL; omega
  have hq_rev : ∀ t : Fin L, q (Quotient.mk _ (C.dart t).reverse) = false := fun t => by
    have hbd := r.faceBoundary_dart q (C.dart t)
    rw [hq] at hbd
    have ht : (true : Bool) =
        q (Quotient.mk _ (C.dart t)) ^^ q (Quotient.mk _ (C.dart t).reverse) := by
      simpa using hbd
    rw [hq_pos t] at ht
    cases h : q (Quotient.mk _ (C.dart t).reverse) <;> simp_all
  -- Every dart with `q (face d) = false` is `(C.dart t).reverse` for some `t`.
  have hfalse_dart : ∀ d : Dart G, q (Quotient.mk _ d) = false →
      ∃ t : Fin L, d = (C.dart t).reverse := by
    intro d hd
    have hne : q (Quotient.mk _ d.reverse) = true := by
      rcases d with ⟨e, b⟩
      rcases hNoExt e with h | h <;> cases b <;> simp_all [Dart.reverse]
    have hbd := r.faceBoundary_dart q d
    rw [hd, hne] at hbd
    have hx : decide (∃ t : Fin L, (C.dart t).1 = d.1) = true := by
      have hqe := congrFun hq d.1
      rw [← hqe]; simpa using hbd
    obtain ⟨t, ht⟩ := decide_eq_true_eq.mp hx
    have hcases : d = C.dart t ∨ d = (C.dart t).reverse := by
      rcases d with ⟨e, b⟩; rcases hdt : C.dart t with ⟨e', b'⟩
      have : e' = e := by simpa [hdt] using ht
      subst this; cases b <;> cases b' <;> simp [Dart.reverse]
    rcases hcases with rfl | rfl
    · exact absurd (hd.symm.trans (hq_pos t)) (by decide)
    · exact ⟨t, rfl⟩
  -- Key step: `r.faceNext (C.dart (t+1)).reverse = (C.dart t).reverse` for all `t`!
  have hfaceNext_rev : ∀ t : Fin L,
      r.faceNext (C.dart ⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩).reverse = (C.dart t).reverse := by
    intro t
    let t' : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩
    let y := r.faceNext (C.dart t').reverse
    have hqy : q (Quotient.mk _ y) = false := by
      have heq : (Quotient.mk _ y : r.Face) = Quotient.mk _ (C.dart t').reverse :=
        Quotient.sound (Equiv.Perm.SameCycle.symm (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
      rw [heq, hq_rev t']
    obtain ⟨s, hs⟩ := hfalse_dart y hqy
    have hyv : y.vertex = (C.dart t').vertex := by
      change (r.rotate.symm (C.dart t').reverse.reverse).vertex = _
      rw [Dart.reverse_reverse]
      exact (r.vertex_rotate (r.rotate.symm (C.dart t'))).symm.trans
        (congrArg Dart.vertex (r.rotate.apply_symm_apply (C.dart t')))
    have hsv : (C.dart ⟨(s.val + 1) % L, Nat.mod_lt _ hLpos⟩).vertex = (C.dart t').vertex := by
      rw [← C.step s, ← hs, hyv]
    have hs' : (⟨(s.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t' := C.v_inj hsv
    have hst : s = t := by
      have hv : (s.val + 1) % L = (t.val + 1) % L := congrArg Fin.val hs'
      have hslt := s.isLt; have htlt := t.isLt
      ext
      by_cases h1 : s.val + 1 = L <;> by_cases h2 : t.val + 1 = L
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (show t.val + 1 < L by omega)] at hv; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (show s.val + 1 < L by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (show s.val + 1 < L by omega),
          Nat.mod_eq_of_lt (show t.val + 1 < L by omega)] at hv; omega
    subst hst; exact hs
  -- All `q = false` darts lie in a SINGLE face `f_ext := Quotient.mk _ (C.dart 0).reverse`!
  let f_ext : r.Face := Quotient.mk _ (C.dart ⟨0, hLpos⟩).reverse
  have hfalse_eq_ext : ∀ f : r.Face, q f = false → f = f_ext := by
    intro f hqf
    induction f using Quotient.inductionOn with | _ d =>
      obtain ⟨t, rfl⟩ := hfalse_dart d hqf
      suffices hsc : ∀ k : ℕ, (hk : k < L) →
          r.faceNext.SameCycle (C.dart ⟨k, hk⟩).reverse (C.dart ⟨0, hLpos⟩).reverse from
        Quotient.sound (hsc t.val t.isLt)
      intro k
      induction k with
      | zero => intro _; exact .rfl
      | succ k ih =>
          intro hk
          have hstep := hfaceNext_rev ⟨k, by omega⟩
          have hmod : (⟨(k + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨k + 1, hk⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk)
          rw [hmod] at hstep
          have h1 : r.faceNext.SameCycle (C.dart ⟨k + 1, hk⟩).reverse
              (C.dart ⟨k, by omega⟩).reverse := by
            rw [← hstep]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
          exact h1.trans (ih (by omega))
  -- Total counts across all edge-components of `G`!
  let F_pos : Finset r.Face := Finset.univ.filter (fun f : r.Face => q f = true)
  have hFpos_card : Nat.card {f : r.Face // q f = true} = F_pos.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hFpos_card]
  set E_in := Finset.univ.filter (fun e : Fin G.edges.length =>
    q (Quotient.mk _ (e, false)) = true ∧ q (Quotient.mk _ (e, true)) = true)
  set V_in := G.vertices.toFinset.filter (fun v =>
    (∀ t : Fin L, (C.dart t).vertex ≠ v) ∧
      ∃ d : Dart G, d.vertex = v ∧ q (Quotient.mk _ d) = true)
  -- 1. Total faces = `F_pos.card + 1`
  have hF_tot : Fintype.card r.Face = F_pos.card + 1 := by
    have hunion : (Finset.univ : Finset r.Face) = insert f_ext F_pos := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, F_pos, Finset.mem_filter, true_and, true_iff]
      cases h : q f
      · exact Or.inl (hfalse_eq_ext f h)
      · exact Or.inr rfl
    have hnot : f_ext ∉ F_pos := by
      simp [F_pos, f_ext, hq_rev ⟨0, hLpos⟩]
    rw [← Finset.card_univ, hunion, Finset.card_insert_of_notMem hnot]
  -- 2. Total edges = `E_in.card + L`
  have hE_tot : G.edges.length = E_in.card + L := by
    let E_C : Finset (Fin G.edges.length) := Finset.univ.image (fun t : Fin L => (C.dart t).1)
    have hEC_card : E_C.card = L := by
      rw [Finset.card_image_of_injective _ C.e_inj, Finset.card_fin]
    have hdisj : Disjoint E_in E_C := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he2
      have hqboth := (Finset.mem_filter.mp he1).2
      have hrev := hq_rev t
      rcases hdt : C.dart t with ⟨e', b⟩
      cases b <;> simp_all [Dart.reverse]
    have hunion : E_in ∪ E_C = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, E_in, E_C, Finset.mem_filter,
        Finset.mem_image, true_and]
      by_cases hex : ∃ t : Fin L, (C.dart t).1 = e
      · exact Or.inr hex
      · left
        have hbd : (q (Quotient.mk _ (e, false)) ^^ q (Quotient.mk _ (e, true))) = false := by
          have h1 := congrFun hq e
          rw [faceBoundary] at h1
          rw [h1, decide_eq_false_iff_not]; exact hex
        rcases hNoExt e with h | h
        · rw [h] at hbd; cases h2 : q (Quotient.mk _ (e, true)) <;> simp_all
        · rw [h] at hbd; cases h2 : q (Quotient.mk _ (e, false)) <;> simp_all
    calc G.edges.length = (Finset.univ : Finset (Fin G.edges.length)).card :=
          (Finset.card_fin G.edges.length).symm
      _ = (E_in ∪ E_C).card := by rw [hunion]
      _ = E_in.card + L := by rw [Finset.card_union_of_disjoint hdisj, hEC_card]
  -- 3. Total incident vertices = `V_in.card + L`
  let V_inc : Finset ℕ := G.vertices.toFinset.filter (fun v => ∃ d : Dart G, d.vertex = v)
  have hV_tot : V_inc.card = V_in.card + L := by
    let V_C : Finset ℕ := Finset.univ.image (fun t : Fin L => (C.dart t).vertex)
    have hVC_card : V_C.card = L := by
      rw [Finset.card_image_of_injective _ C.v_inj, Finset.card_fin]
    have hdisj : Disjoint V_in V_C := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv2
      exact (Finset.mem_filter.mp hv1).2.1 t rfl
    have hunion : V_in ∪ V_C = V_inc := by
      ext v
      simp only [Finset.mem_union, V_in, V_C, V_inc, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro (⟨hv, _, d, hdv, _⟩ | ⟨t, rfl⟩)
        · exact ⟨hv, d, hdv⟩
        · exact ⟨vertex_mem hDecl (C.dart t), C.dart t, rfl⟩
      · rintro ⟨hv, d, hdv⟩
        by_cases hvc : ∃ t : Fin L, (C.dart t).vertex = v
        · exact Or.inr hvc
        · left
          refine ⟨hv, fun t h => hvc ⟨t, h⟩, d, hdv, ?_⟩
          by_contra hqf
          have hqf' : q (Quotient.mk _ d) = false := Bool.eq_false_iff.mpr hqf
          obtain ⟨t, rfl⟩ := hfalse_dart d hqf'
          exact hvc ⟨⟨(t.val + 1) % L, Nat.mod_lt _ hLpos⟩, (C.step t).symm.trans hdv⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hVC_card]
  -- 4. Sum componentwise Euler over all edge components of `G`!
  let C_type := G.induced.ConnectedComponent
  let dartComp (d : Dart G) : C_type :=
    G.induced.connectedComponentMk ⟨d.vertex, vertex_mem hDecl d⟩
  let edgeComps : Finset C_type := Finset.univ.image dartComp
  have hcomp_euler : ∀ K ∈ edgeComps,
      (V_inc.filter fun v => ∃ hv : v ∈ G.vertices,
        G.induced.connectedComponentMk ⟨v, hv⟩ = K).card +
      (Finset.univ.filter fun f : r.Face =>
        ∃ d : Dart G, (Quotient.mk _ d : r.Face) = f ∧ dartComp d = K).card =
      (Finset.univ.filter fun e : Fin G.edges.length => dartComp (e, false) = K).card + 2 := by
    intro K hK
    obtain ⟨d₀, _, rfl⟩ := Finset.mem_image.mp hK
    have hEul := (r.numericalGenusZero_iff_component_cards hDecl).mp hr d₀
    have hV_eq : (V_inc.filter fun v => ∃ hv : v ∈ G.vertices,
        G.induced.connectedComponentMk ⟨v, hv⟩ = dartComp d₀) = G.componentVertexSet d₀.vertex := by
      ext v
      rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset,
        componentVertexSet, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨⟨hv, _⟩, _, hc⟩
        have hreach : G.induced.Reachable ⟨v, hv⟩ ⟨d₀.vertex, vertex_mem hDecl d₀⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp hc
        exact ⟨hv, vertex_mem hDecl d₀, hv, hreach.symm⟩
      · rintro ⟨hv, _, _, hreach⟩
        refine ⟨⟨hv, Dart.exists_of_sameComponent d₀ v ⟨vertex_mem hDecl d₀, hv, hreach⟩⟩,
          hv, SimpleGraph.ConnectedComponent.sound hreach.symm⟩
    have hE_eq : (Finset.univ.filter fun e : Fin G.edges.length =>
        dartComp (e, false) = dartComp d₀) = G.componentEdgeSet d₀.vertex := by
      ext e
      rw [Finset.mem_filter, componentEdgeSet, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hc
        have hreach := SimpleGraph.ConnectedComponent.eq.mp hc
        exact ⟨vertex_mem hDecl d₀, vertex_mem hDecl (e, false), hreach.symm⟩
      · rintro ⟨_, _, hreach⟩
        exact SimpleGraph.ConnectedComponent.sound hreach.symm
    have hF_eq : (Finset.univ.filter fun f : r.Face =>
        ∃ d : Dart G, (Quotient.mk _ d : r.Face) = f ∧ dartComp d = dartComp d₀).card =
        (r.componentFaceIndices d₀.vertex).card := by
      rw [← Nat.card_eq_finsetCard, ← Nat.card_eq_finsetCard,
        show Nat.card ↥(r.componentFaceIndices d₀.vertex) = Nat.card (ComponentFace r d₀.vertex) by
          rw [Nat.card_eq_finsetCard, r.card_componentFaceIndices,
            r.count_faceRepresentatives_eq_card_componentFace hDecl]]
      refine Nat.card_congr
        { toFun := fun ⟨f, hf⟩ => ⟨f, by
            obtain ⟨d, hd, hc⟩ := (Finset.mem_filter.mp hf).2
            exact ⟨d, ⟨vertex_mem hDecl d₀, vertex_mem hDecl d,
              (SimpleGraph.ConnectedComponent.eq.mp hc).symm⟩, hd⟩⟩
          invFun := fun ⟨f, hf⟩ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨d, hsc, hd⟩ := hf
            exact ⟨d, hd, SimpleGraph.ConnectedComponent.sound hsc.2.2.symm⟩⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hV_eq, hE_eq, hF_eq]
    exact hEul
  have hsum_eul := Finset.sum_congr rfl hcomp_euler
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_eul
  have hsumV : (∑ K ∈ edgeComps, (V_inc.filter fun v =>
      ∃ hv : v ∈ G.vertices, G.induced.connectedComponentMk ⟨v, hv⟩ = K).card) = V_inc.card := by
    have hpart : ∀ v ∈ V_inc, ∃! K ∈ edgeComps,
        ∃ hv : v ∈ G.vertices, G.induced.connectedComponentMk ⟨v, hv⟩ = K := by
      intro v hv
      obtain ⟨hvm, d, hdv⟩ := Finset.mem_filter.mp hv
      have hv' := List.mem_toFinset.mp hvm
      refine ⟨dartComp d, ⟨Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩, hv', ?_⟩, ?_⟩
      · simp only [dartComp, hdv]
      · rintro K ⟨_, _, rfl⟩; simp only [dartComp, hdv]
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun h => by
        obtain ⟨K, ⟨hKm, hKv⟩, _⟩ := hpart v h; exact ⟨K, hKm, h, hKv⟩⟩
    · intro K₁ _ K₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨_, hv1, rfl⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hv2, heq⟩ := Finset.mem_filter.mp h2
      exact hne (show G.induced.connectedComponentMk ⟨v, hv1⟩ = K₂ from heq)
  have hsumE : (∑ K ∈ edgeComps,
      (Finset.univ.filter fun e : Fin G.edges.length => dartComp (e, false) = K).card) =
      G.edges.length := by
    rw [← Finset.card_biUnion]
    · have hun : edgeComps.biUnion (fun K =>
          Finset.univ.filter fun e : Fin G.edges.length => dartComp (e, false) = K) =
          Finset.univ := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨dartComp (e, false), Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hun, Finset.card_fin]
    · intro K₁ _ K₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsumF : (∑ K ∈ edgeComps,
      (Finset.univ.filter fun f : r.Face =>
        ∃ d : Dart G, (Quotient.mk _ d : r.Face) = f ∧ dartComp d = K).card) =
      Fintype.card r.Face := by
    rw [← Finset.card_biUnion]
    · have hun : edgeComps.biUnion (fun K => Finset.univ.filter fun f : r.Face =>
          ∃ d : Dart G, (Quotient.mk _ d : r.Face) = f ∧ dartComp d = K) = Finset.univ := by
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        induction f using Quotient.inductionOn with | _ d =>
          exact ⟨dartComp d, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩, d, rfl, rfl⟩
      rw [hun, Finset.card_univ]
    · intro K₁ _ K₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f h1 h2
      obtain ⟨d₁, rfl, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨d₂, heq, rfl⟩ := (Finset.mem_filter.mp h2).2
      have hsc := r.sameComponent_of_sameFace hDecl (Quotient.exact heq)
      exact hne (SimpleGraph.ConnectedComponent.sound hsc.2.2.symm)
  rw [hsumV, hsumF, hsumE, hV_tot, hF_tot, hE_tot] at hsum_eul
  omega

/-- General interior Euler parity (arbitrary number of exterior edges), proved by induction on the
number of exterior edges via `exists_numericalGenusZero_deleteNonloopEdge`. -/
private theorem euler_interior_parity :
    ∀ (k : ℕ) {G : Graph} (r : RotationSystem G)
      (_hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
      (_hNoLoop : ∀ e : Fin G.edges.length,
        Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
      (_hr : r.NumericalGenusZero)
      {L : ℕ} (C : SimpleDirectedCycle G L) (q : r.Face → Bool)
      (_hq : r.faceBoundary q = fun e => decide (∃ t : Fin L, (C.dart t).1 = e))
      (_hq_pos : ∀ t : Fin L, q (Quotient.mk _ (C.dart t)) = true)
      (_hk : (Finset.univ.filter fun e : Fin G.edges.length =>
        q (Quotient.mk _ (e, false)) = false ∧ q (Quotient.mk _ (e, true)) = false).card = k),
      let E_in := Finset.univ.filter (fun e : Fin G.edges.length =>
        q (Quotient.mk _ (e, false)) = true ∧ q (Quotient.mk _ (e, true)) = true)
      let V_in := G.vertices.toFinset.filter (fun v =>
        (∀ t : Fin L, (C.dart t).vertex ≠ v) ∧
          ∃ d : Dart G, d.vertex = v ∧ q (Quotient.mk _ d) = true)
      (Nat.card {f : r.Face // q f = true} + E_in.card) % 2 = (1 + V_in.card) % 2
  | 0, G, r, hDecl, hNoLoop, hr, L, C, q, hq, hq_pos, hk => by
      classical
      refine euler_interior_parity_base r hDecl hNoLoop hr C q hq hq_pos fun e => ?_
      have hnot : e ∉ Finset.univ.filter (fun e : Fin G.edges.length =>
          q (Quotient.mk _ (e, false)) = false ∧ q (Quotient.mk _ (e, true)) = false) := by
        rw [Finset.card_eq_zero.mp hk]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
      cases h1 : q (Quotient.mk _ (e, false))
      · right; cases h2 : q (Quotient.mk _ (e, true))
        · exact absurd h2 (hnot h1)
        · rfl
      · exact Or.inl rfl
  | k + 1, G, r, hDecl, hNoLoop, hr, L, C, q, hq, hq_pos, hk => by
      classical
      let E_ext := Finset.univ.filter fun e : Fin G.edges.length =>
        q (Quotient.mk _ (e, false)) = false ∧ q (Quotient.mk _ (e, true)) = false
      have hne : E_ext.Nonempty :=
        Finset.card_pos.mp (by rw [show E_ext.card = k + 1 from hk]; omega)
      obtain ⟨i, hi_mem⟩ := hne
      have hi_q := (Finset.mem_filter.mp hi_mem).2
      have hi_qtag : ∀ tag : Bool, q (Quotient.mk _ (i, tag)) = false := by
        intro tag; cases tag <;> [exact hi_q.1; exact hi_q.2]
      obtain ⟨H, s, lift, hHV, hHE, hs_gen, hlift_props, hlift_rot⟩ :=
        r.exists_numericalGenusZero_deleteNonloopEdge hDecl hr i (hNoLoop i)
      have hlift_rev : ∀ a : Dart H, lift a.reverse = (lift a).reverse := fun a => by
        have hp1 := hlift_props a
        have hp2 := hlift_props a.reverse
        have h1 : (lift a.reverse).1 = (lift a).1 := Fin.ext (by rw [hp2.2.2, hp1.2.2]; rfl)
        have h2 : (lift a.reverse).2 = !(lift a).2 := by rw [hp2.2.1, hp1.2.1]; rfl
        exact Prod.ext h1 h2
      have hlift_ne_i : ∀ a : Dart H, (lift a).1 ≠ i := fun a h => by
        have hval := congrArg Fin.val h
        rw [(hlift_props a).2.2] at hval
        split_ifs at hval <;> omega
      have hH_len : H.edges.length + 1 = G.edges.length := by
        rw [hHE, List.length_eraseIdx_of_lt i.isLt]; have := i.isLt; omega
      have hH_decl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices := by
        intro v hv
        rw [hHV]
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
        let j : Fin (2 * H.edges.length) := ⟨idx, hidx.trans_eq (incidenceVertices_length H)⟩
        have hj : ((Dart.indexEquiv H).symm j).index = idx :=
          congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply j)
        have hdv : ((Dart.indexEquiv H).symm j).vertex = H.incidenceVertices[idx] := by
          rw [← Dart.vertex_index, hj, List.getD_eq_getElem _ _ hidx]
        rw [← hdv, ← (hlift_props _).1]
        exact vertex_mem hDecl _
      have hH_noloop : ∀ e : Fin H.edges.length,
          Dart.vertex (G := H) (e, false) ≠ Dart.vertex (G := H) (e, true) := fun e h => by
        have h1 := (hlift_props (e, false)).1
        have h2 := (hlift_props (e, true)).1
        have hrev := hlift_rev (e, false)
        have hnl : (lift (e, false)).vertex ≠ (lift (e, false)).reverse.vertex := by
          rcases hlf : lift (e, false) with ⟨e', b⟩
          cases b
          · exact hNoLoop e'
          · exact (hNoLoop e').symm
        exact hnl (h1.trans (h.trans (h2.symm.trans (congrArg Dart.vertex hrev))))
      have hlift_faceNext : ∀ a : Dart H, q (Quotient.mk _ (lift a)) = true →
          lift (s.faceNext a) = r.faceNext (lift a) := by
        intro a ha
        let b := s.faceNext a
        have hsb : s.rotate b = a.reverse := by
          change s.rotate (s.rotate.symm a.reverse) = a.reverse
          exact s.rotate.apply_symm_apply a.reverse
        rcases (hlift_rot b a.reverse).mp hsb with h | ⟨tag, h1, h2⟩
        · apply r.rotate.injective
          rw [h, hlift_rev]
          change (lift a).reverse = r.rotate (r.rotate.symm (lift a).reverse)
          exact (r.rotate.apply_symm_apply _).symm
        · have hfn : r.faceNext (lift a) = (i, tag) := by
            apply r.rotate.injective
            rw [h2, hlift_rev]
            change r.rotate (r.rotate.symm (lift a).reverse) = (lift a).reverse
            exact r.rotate.apply_symm_apply _
          have hsame : (Quotient.mk _ (i, tag) : r.Face) = Quotient.mk _ (lift a) := by
            rw [← hfn]
            exact Quotient.sound (Equiv.Perm.SameCycle.symm
              (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
          have hcontr : false = true := (hi_qtag tag).symm.trans ((congrArg q hsame).trans ha)
          exact absurd hcontr (by decide)
      have hqH_wd : ∀ a b : Dart H, s.faceNext.SameCycle a b →
          q (Quotient.mk _ (lift a)) = q (Quotient.mk _ (lift b)) := by
        have hdir : ∀ a b : Dart H, s.faceNext.SameCycle a b →
            q (Quotient.mk _ (lift a)) = true →
            q (Quotient.mk _ (lift b)) = true ∧ r.faceNext.SameCycle (lift a) (lift b) := by
          intro a b hsc ha
          obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
          clear hsc
          rw [← Equiv.Perm.iterate_eq_pow]
          induction n with
          | zero => exact ⟨ha, .rfl⟩
          | succ n ih =>
              obtain ⟨hqn, hscn⟩ := ih
              rw [Function.iterate_succ_apply', hlift_faceNext _ hqn]
              have hstep : r.faceNext.SameCycle (lift (s.faceNext^[n] a))
                  (r.faceNext (lift (s.faceNext^[n] a))) :=
                Equiv.Perm.sameCycle_apply_right.mpr .rfl
              have hsc' := hscn.trans hstep
              exact ⟨by rw [← Quotient.sound hsc', ha], hsc'⟩
        intro a b hsc
        cases ha : q (Quotient.mk _ (lift a)) <;> cases hb : q (Quotient.mk _ (lift b))
        · rfl
        · exact ((hdir b a hsc.symm hb).1.symm.trans ha).symm
        · exact (hdir a b hsc ha).1.symm.trans hb
        · rfl
      let qH : s.Face → Bool := Quotient.lift (fun a => q (Quotient.mk _ (lift a))) hqH_wd
      have hC_ne_i : ∀ t : Fin L, (C.dart t).1 ≠ i := fun t h => by
        have h1 := hq_pos t
        have h2 : q (Quotient.mk _ (C.dart t)) = false := by
          have : C.dart t = (i, (C.dart t).2) := Prod.ext h rfl
          rw [this]; exact hi_qtag _
        exact absurd (h2.symm.trans h1) (by decide)
      let pullDart (d : Dart G) (hd : d.1 ≠ i) : Dart H :=
        (⟨if d.1.val < i.val then d.1.val else d.1.val - 1, by
          have := d.1.isLt; have hne : d.1.val ≠ i.val := fun h => hd (Fin.ext h)
          split_ifs <;> omega⟩, d.2)
      have hlift_pull : ∀ (d : Dart G) (hd : d.1 ≠ i), lift (pullDart d hd) = d := by
        intro d hd
        have hp := hlift_props (pullDart d hd)
        have hne : d.1.val ≠ i.val := fun h => hd (Fin.ext h)
        refine Prod.ext (Fin.ext ?_) hp.2.1
        rw [hp.2.2]; dsimp only [pullDart]; split_ifs <;> omega
      let CH : SimpleDirectedCycle H L :=
        { hL := C.hL
          dart := fun t => pullDart (C.dart t) (hC_ne_i t)
          v_inj := fun t₁ t₂ h => C.v_inj (by
            dsimp only at h ⊢
            have h1 := (hlift_props (pullDart (C.dart t₁) (hC_ne_i t₁))).1
            have h2 := (hlift_props (pullDart (C.dart t₂) (hC_ne_i t₂))).1
            rw [hlift_pull _ (hC_ne_i t₁)] at h1
            rw [hlift_pull _ (hC_ne_i t₂)] at h2
            rw [h1, h2, h])
          e_inj := fun t₁ t₂ h => C.e_inj (by
            dsimp only at h ⊢
            have h1 := (hlift_props (pullDart (C.dart t₁) (hC_ne_i t₁))).2.2
            have h2 := (hlift_props (pullDart (C.dart t₂) (hC_ne_i t₂))).2.2
            rw [hlift_pull _ (hC_ne_i t₁)] at h1
            rw [hlift_pull _ (hC_ne_i t₂)] at h2
            exact Fin.ext (by rw [h1, h2, h]))
          step := fun t => by
            let t' : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ (by have := C.hL; omega)⟩
            have h1 := (hlift_props (pullDart (C.dart t) (hC_ne_i t)).reverse).1
            have h2 := (hlift_props (pullDart (C.dart t') (hC_ne_i t'))).1
            rw [hlift_rev, hlift_pull _ (hC_ne_i t)] at h1
            rw [hlift_pull _ (hC_ne_i t')] at h2
            rw [← h1, ← h2]; exact C.step t }
      have hqH_bd : s.faceBoundary qH = fun e => decide (∃ t : Fin L, (CH.dart t).1 = e) := by
        funext e
        rw [faceBoundary]
        change (q (Quotient.mk _ (lift (e, false))) ^^ q (Quotient.mk _ (lift (e, true)))) = _
        have h1 : lift (e, true) = (lift (e, false)).reverse := hlift_rev (e, false)
        rw [h1, ← r.faceBoundary_dart q (lift (e, false)), hq]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨t, Fin.ext ?_⟩
          have hp1 := (hlift_props (CH.dart t)).2.2
          have hp2 := (hlift_props (e, false)).2.2
          rw [hlift_pull _ (hC_ne_i t)] at hp1
          have hv : (C.dart t).1.val = (lift (e, false)).1.val := congrArg Fin.val ht
          rw [hp1, hp2] at hv
          dsimp only at hv
          split_ifs at hv <;> omega
        · rintro ⟨t, ht⟩
          refine ⟨t, Fin.ext ?_⟩
          have hp1 := (hlift_props (CH.dart t)).2.2
          have hp2 := (hlift_props (e, false)).2.2
          rw [hlift_pull _ (hC_ne_i t)] at hp1
          dsimp only at hp1 hp2
          rw [hp1, hp2, ht]
      have hqH_pos : ∀ t : Fin L, qH (Quotient.mk _ (CH.dart t)) = true := fun t => by
        change q (Quotient.mk _ (lift (CH.dart t))) = true
        rw [hlift_pull _ (hC_ne_i t)]; exact hq_pos t
      let eLift (e : Fin H.edges.length) : Fin G.edges.length := (lift (e, false)).1
      have heLift_inj : Function.Injective eLift := fun e₁ e₂ h => by
        have hp1 := (hlift_props (e₁, false)).2.2
        have hp2 := (hlift_props (e₂, false)).2.2
        have hv : (lift (e₁, false)).1.val = (lift (e₂, false)).1.val := congrArg Fin.val h
        rw [hp1, hp2] at hv; dsimp only at hv
        exact Fin.ext (by split_ifs at hv <;> omega)
      have heLift_dart : ∀ (e : Fin H.edges.length) (b : Bool), lift (e, b) = (eLift e, b) := by
        intro e b
        have hp := hlift_props (e, b)
        have hp0 := hlift_props (e, false)
        exact Prod.ext (Fin.ext (by rw [hp.2.2]; exact hp0.2.2.symm)) hp.2.1
      have hExtH : (Finset.univ.filter fun e : Fin H.edges.length =>
          qH (Quotient.mk _ (e, false)) = false ∧ qH (Quotient.mk _ (e, true)) = false).card =
          k := by
        have himg : (Finset.univ.filter fun e : Fin H.edges.length =>
            qH (Quotient.mk _ (e, false)) = false ∧
              qH (Quotient.mk _ (e, true)) = false).image eLift =
            E_ext.erase i := by
          ext eG
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, E_ext]
          constructor
          · rintro ⟨eH, ⟨h1, h2⟩, rfl⟩
            refine ⟨hlift_ne_i (eH, false), ?_, ?_⟩
            · simpa [qH, heLift_dart] using h1
            · simpa [qH, heLift_dart] using h2
          · rintro ⟨hne, h1, h2⟩
            let eH : Fin H.edges.length := ⟨if eG.val < i.val then eG.val else eG.val - 1, by
              have := eG.isLt; have hn : eG.val ≠ i.val := fun h => hne (Fin.ext h)
              split_ifs <;> omega⟩
            have hel : eLift eH = eG := by
              have hp := (hlift_props (eH, false)).2.2
              have hn : eG.val ≠ i.val := fun h => hne (Fin.ext h)
              exact Fin.ext (by rw [hp]; dsimp only [eH]; split_ifs <;> omega)
            refine ⟨eH, ⟨?_, ?_⟩, hel⟩
            · change q (Quotient.mk _ (lift (eH, false))) = false
              rw [heLift_dart, hel]; exact h1
            · change q (Quotient.mk _ (lift (eH, true))) = false
              rw [heLift_dart, hel]; exact h2
        have hc := congrArg Finset.card himg
        rw [Finset.card_image_of_injective _ heLift_inj, Finset.card_erase_of_mem hi_mem, hk] at hc
        omega
      have hEin_eq : (Finset.univ.filter fun e : Fin H.edges.length =>
          qH (Quotient.mk _ (e, false)) = true ∧ qH (Quotient.mk _ (e, true)) = true).card =
          (Finset.univ.filter fun e : Fin G.edges.length =>
            q (Quotient.mk _ (e, false)) = true ∧ q (Quotient.mk _ (e, true)) = true).card := by
        have himg : (Finset.univ.filter fun e : Fin H.edges.length =>
            qH (Quotient.mk _ (e, false)) = true ∧
              qH (Quotient.mk _ (e, true)) = true).image eLift =
            Finset.univ.filter (fun e : Fin G.edges.length =>
              q (Quotient.mk _ (e, false)) = true ∧ q (Quotient.mk _ (e, true)) = true) := by
          ext eG
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨eH, ⟨h1, h2⟩, rfl⟩
            exact ⟨by simpa [qH, heLift_dart] using h1, by simpa [qH, heLift_dart] using h2⟩
          · rintro ⟨h1, h2⟩
            have hne : eG ≠ i := fun h => by
              subst h; exact absurd (hi_q.1.symm.trans h1) (by decide)
            let eH : Fin H.edges.length := ⟨if eG.val < i.val then eG.val else eG.val - 1, by
              have := eG.isLt; have hn : eG.val ≠ i.val := fun h => hne (Fin.ext h)
              split_ifs <;> omega⟩
            have hel : eLift eH = eG := by
              have hp := (hlift_props (eH, false)).2.2
              have hn : eG.val ≠ i.val := fun h => hne (Fin.ext h)
              exact Fin.ext (by rw [hp]; dsimp only [eH]; split_ifs <;> omega)
            refine ⟨eH, ⟨?_, ?_⟩, hel⟩
            · change q (Quotient.mk _ (lift (eH, false))) = true
              rw [heLift_dart, hel]; exact h1
            · change q (Quotient.mk _ (lift (eH, true))) = true
              rw [heLift_dart, hel]; exact h2
        rw [← himg, Finset.card_image_of_injective _ heLift_inj]
      have hVin_eq : (H.vertices.toFinset.filter fun v =>
          (∀ t : Fin L, (CH.dart t).vertex ≠ v) ∧
            ∃ d : Dart H, d.vertex = v ∧ qH (Quotient.mk _ d) = true) =
          (G.vertices.toFinset.filter fun v =>
            (∀ t : Fin L, (C.dart t).vertex ≠ v) ∧
              ∃ d : Dart G, d.vertex = v ∧ q (Quotient.mk _ d) = true) := by
        ext v
        simp only [Finset.mem_filter, List.mem_toFinset, hHV]
        have hvC : ∀ t : Fin L, (CH.dart t).vertex = (C.dart t).vertex := fun t => by
          have hp := (hlift_props (CH.dart t)).1
          rw [hlift_pull _ (hC_ne_i t)] at hp; exact hp.symm
        simp only [hvC]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨d, hdv, hqd⟩
          exact ⟨lift d, (hlift_props d).1.trans hdv, hqd⟩
        · rintro ⟨d, hdv, hqd⟩
          have hne : d.1 ≠ i := fun h => by
            have hd_eq : d = (i, d.2) := Prod.ext h rfl
            rw [hd_eq] at hqd; exact absurd ((hi_qtag d.2).symm.trans hqd) (by decide)
          refine ⟨pullDart d hne, ?_, ?_⟩
          · have hp := (hlift_props (pullDart d hne)).1
            rw [hlift_pull _ hne] at hp; exact hp.symm.trans hdv
          · change q (Quotient.mk _ (lift (pullDart d hne))) = true
            rw [hlift_pull _ hne]; exact hqd
      have hFpos_eq : Nat.card {f : s.Face // qH f = true} =
          Nat.card {f : r.Face // q f = true} := by
        have hsc_fwd : ∀ a b : Dart H, s.faceNext.SameCycle a b →
            q (Quotient.mk _ (lift a)) = true → r.faceNext.SameCycle (lift a) (lift b) := by
          intro a b hsc ha
          obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
          clear hsc
          rw [← Equiv.Perm.iterate_eq_pow]
          induction n with
          | zero => exact .rfl
          | succ n ih =>
              have hqn : q (Quotient.mk _ (lift (s.faceNext^[n] a))) = true := by
                rw [← Quotient.sound ih, ha]
              rw [Function.iterate_succ_apply', hlift_faceNext _ hqn]
              exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
        have hsc_bwd : ∀ a b : Dart H, r.faceNext.SameCycle (lift a) (lift b) →
            q (Quotient.mk _ (lift a)) = true → s.faceNext.SameCycle a b := by
          intro a b hsc ha
          obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
          rw [← Equiv.Perm.iterate_eq_pow] at hn
          have hiter : ∀ k : ℕ, lift (s.faceNext^[k] a) = r.faceNext^[k] (lift a) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
                have hqk : q (Quotient.mk _ (lift (s.faceNext^[k] a))) = true := by
                  rw [ih]
                  have hsc_k : r.faceNext.SameCycle (lift a) (r.faceNext^[k] (lift a)) :=
                    ⟨(k : ℤ), by simp [Equiv.Perm.iterate_eq_pow]⟩
                  rw [← Quotient.sound hsc_k, ha]
                rw [Function.iterate_succ_apply', hlift_faceNext _ hqk, ih,
                  ← Function.iterate_succ_apply' r.faceNext]
          have hkn : s.faceNext^[n] a = b := lift.injective ((hiter n).trans hn)
          exact ⟨(n : ℤ), by simpa [Equiv.Perm.iterate_eq_pow] using hkn⟩
        let fMap : {f : s.Face // qH f = true} → {f : r.Face // q f = true} := fun ⟨f, hf⟩ =>
          let a := Quotient.out f
          have ha_eq : (Quotient.mk _ a : s.Face) = f := Quotient.out_eq f
          have hqa : q (Quotient.mk _ (lift a)) = true := by
            change qH (Quotient.mk _ a) = true; rw [ha_eq]; exact hf
          ⟨Quotient.mk _ (lift a), hqa⟩
        have hfMap_mk : ∀ (a : Dart H) (ha : qH (Quotient.mk _ a) = true),
            (fMap ⟨Quotient.mk _ a, ha⟩).val = Quotient.mk _ (lift a) := by
          intro a ha
          dsimp only [fMap]
          have hout : s.faceNext.SameCycle (Quotient.out (Quotient.mk _ a : s.Face)) a :=
            Quotient.exact (Quotient.out_eq (Quotient.mk _ a : s.Face))
          have hqa' :
              q (Quotient.mk _ (lift (Quotient.out (Quotient.mk _ a : s.Face)))) = true := by
            change qH (Quotient.mk _ _) = true; rw [Quotient.out_eq]; exact ha
          exact Quotient.sound (hsc_fwd _ _ hout hqa')
        have hbij : Function.Bijective fMap := by
          constructor
          · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
            induction f₁ using Quotient.inductionOn with | _ a₁ =>
              induction f₂ using Quotient.inductionOn with | _ a₂ =>
                have h1 := congrArg Subtype.val heq
                rw [hfMap_mk a₁ hf₁, hfMap_mk a₂ hf₂] at h1
                exact Subtype.ext (Quotient.sound (hsc_bwd a₁ a₂ (Quotient.exact h1) hf₁))
          · rintro ⟨f, hf⟩
            induction f using Quotient.inductionOn with | _ d =>
              have hne : d.1 ≠ i := fun h => by
                have hd_eq : d = (i, d.2) := Prod.ext h rfl
                rw [hd_eq] at hf; exact absurd ((hi_qtag d.2).symm.trans hf) (by decide)
              let a := pullDart d hne
              have ha_q : qH (Quotient.mk _ a) = true := by
                change q (Quotient.mk _ (lift a)) = true
                rw [hlift_pull d hne]; exact hf
              refine ⟨⟨Quotient.mk _ a, ha_q⟩, Subtype.ext ?_⟩
              rw [hfMap_mk a ha_q, hlift_pull d hne]
        exact Nat.card_congr (Equiv.ofBijective fMap hbij)
      have hIH := euler_interior_parity k s hH_decl hH_noloop hs_gen CH qH hqH_bd hqH_pos hExtH
      dsimp only at hIH ⊢
      rw [← hFpos_eq, ← hEin_eq, ← hVin_eq]
      exact hIH

/-! ### Kasteleyn Parity for Alternating Even Cycles -/

/-- **Kasteleyn Even-Cycle Parity Theorem**: for any Kasteleyn orientation `orient` of a loopless
genus-zero rotation system `r`, any simple alternating even cycle `C` (`L = 2 * t`, `t ≥ 1`) whose
vertices are closed under a perfect matching `M₁` has an ODD number of clockwise-agreeing darts. -/
theorem kasteleyn_simple_even_cycle_parity {G : Graph} (r : RotationSystem G)
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hr : r.NumericalGenusZero) {orient : Fin G.edges.length → Bool}
    (hkast : IsKasteleynOrientation r orient)
    {m : ℕ} (hEven : G.vertices.length = 2 * m) (M₁ : EdgePerfMatch G)
    {t : ℕ} (C : SimpleDirectedCycle G (2 * t))
    (hM1_closed : ∀ i : Fin (2 * m),
      (∃ k : Fin (2 * t), (C.dart k).vertex = G.vertices[i.val]'(by omega)) →
      ∃ k' : Fin (2 * t), (C.dart k').vertex = (matchDart hEven M₁ i).reverse.vertex) :
    (Finset.univ.filter fun k : Fin (2 * t) => agrees orient (C.dart k) = true).card % 2 = 1 := by
  classical
  have : Finite r.Face := Quotient.finite _
  let : Fintype r.Face := Fintype.ofFinite r.Face
  suffices hsum_true : (∑ k : Fin (2 * t), agrees orient (C.dart k)) = true by
    have hite : (∑ k : Fin (2 * t), agrees orient (C.dart k)) =
        ∑ k : Fin (2 * t), if agrees orient (C.dart k) = true then true else false :=
      Finset.sum_congr rfl fun k _ => by cases agrees orient (C.dart k) <;> rfl
    rw [hite, bool_sum_ite_true] at hsum_true
    exact decide_eq_true_eq.mp hsum_true
  have htpos : 0 < 2 * t := by have := C.hL; omega
  let d₀ := C.dart ⟨0, htpos⟩
  let xC : Fin G.edges.length → Bool := fun e => decide (∃ k : Fin (2 * t), (C.dart k).1 = e)
  have hve : G.VertexEven xC := simpleCycle_vertexEven hNoLoop C
  obtain ⟨q₀, hq₀⟩ := (r.vertexEven_iff_exists_faceColors hDecl hr xC).mp hve
  have hC_comp : ∀ k : Fin (2 * t), SameComponent G d₀.vertex (C.dart k).vertex := by
    have hnat : ∀ j : ℕ, (hj : j < 2 * t) →
        SameComponent G d₀.vertex (C.dart ⟨j, hj⟩).vertex := by
      intro j
      induction j with
      | zero => intro _; exact .refl (vertex_mem hDecl d₀)
      | succ j ih =>
          intro hj
          have hstep := sameComponent_reverse hDecl (C.dart ⟨j, by omega⟩)
          have hv := C.step ⟨j, by omega⟩
          have hmod : (⟨(j + 1) % (2 * t), Nat.mod_lt _ htpos⟩ : Fin (2 * t)) = ⟨j + 1, hj⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hj)
          rw [hmod] at hv
          rw [hv] at hstep
          exact (ih (by omega)).trans hstep
    intro k; exact hnat k.val k.isLt
  let inComp (f : r.Face) : Prop :=
    ∃ d : Dart G, SameComponent G d₀.vertex d.vertex ∧ (Quotient.mk _ d : r.Face) = f
  have hinComp_mk : ∀ d : Dart G, inComp (Quotient.mk _ d) ↔ SameComponent G d₀.vertex d.vertex :=
    fun d => r.componentFace_mk_iff hDecl d₀.vertex d
  let flipBit : Bool :=
    decide (∃ f : r.Face, inComp f ∧ faceOrientParity r orient f = false ∧ q₀ f = true)
  let q : r.Face → Bool := fun f => if inComp f then q₀ f ^^ flipBit else false
  have hq_bd : r.faceBoundary q = xC := by
    funext e
    rw [faceBoundary]
    have hrev_comp : SameComponent G d₀.vertex (Dart.vertex (G := G) (e, false)) ↔
        SameComponent G d₀.vertex (Dart.vertex (G := G) (e, true)) := by
      have hs := sameComponent_reverse hDecl ((e, false) : Dart G)
      exact ⟨fun h => h.trans hs, fun h => h.trans hs.symm⟩
    by_cases hc : SameComponent G d₀.vertex (Dart.vertex (G := G) (e, false))
    · have hc1 : inComp (Quotient.mk _ (e, false)) := (hinComp_mk _).mpr hc
      have hc2 : inComp (Quotient.mk _ (e, true)) := (hinComp_mk _).mpr (hrev_comp.mp hc)
      simp only [q, hc1, hc2, ↓reduceIte]
      have hxor : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [hxor]
      exact congrFun hq₀ e
    · have hc1 : ¬ inComp (Quotient.mk _ (e, false)) := fun h => hc ((hinComp_mk _).mp h)
      have hc2 : ¬ inComp (Quotient.mk _ (e, true)) :=
        fun h => hc (hrev_comp.mpr ((hinComp_mk _).mp h))
      simp only [q, hc1, hc2, ↓reduceIte, Bool.xor_self]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨k, hk⟩
      have hk_comp := hC_comp k
      rcases hdk : C.dart k with ⟨e', b⟩
      have he' : e' = e := by simpa [hdk] using hk
      subst he'
      cases b
      · exact hc (by simpa [hdk] using hk_comp)
      · exact hc (hrev_comp.mpr (by simpa [hdk] using hk_comp))
  have hq_odd : ∀ f : r.Face, q f = true → faceOrientParity r orient f = true := by
    intro f hqf
    by_contra heven
    have hpar : faceOrientParity r orient f = false := Bool.eq_false_iff.mpr heven
    have hin : inComp f := by
      by_contra hnin; simp [q, hnin] at hqf
    simp only [q, hin, ↓reduceIte] at hqf
    by_cases hfl : flipBit = true
    · obtain ⟨f₀, hin₀, hpar₀, hq₀_f₀⟩ := decide_eq_true_eq.mp hfl
      obtain ⟨d₁, hc₁, rfl⟩ := hin
      obtain ⟨d₂, hc₂, rfl⟩ := hin₀
      have hsc : r.faceNext.SameCycle d₁ d₂ := hkast d₁ d₂ (hc₁.symm.trans hc₂) hpar hpar₀
      have hfeq : (Quotient.mk _ d₁ : r.Face) = Quotient.mk _ d₂ := Quotient.sound hsc
      rw [hfeq, hq₀_f₀, hfl] at hqf
      exact absurd hqf (by decide)
    · have hfl' : flipBit = false := Bool.eq_false_iff.mpr hfl
      rw [hfl', Bool.xor_false] at hqf
      exact hfl (decide_eq_true_eq.mpr ⟨f, hin, hpar, hqf⟩)
  have hconst := simpleCycle_faceColor_const r C q hq_bd
  let revIdx (k : Fin (2 * t)) : Fin (2 * t) := ⟨2 * t - 1 - k.val, by omega⟩
  have hC'_exists : ∃ C' : SimpleDirectedCycle G (2 * t),
      (∀ e, decide (∃ k, (C'.dart k).1 = e) = xC e) ∧
      (∀ v, (∃ k, (C'.dart k).vertex = v) ↔ (∃ k, (C.dart k).vertex = v)) ∧
      (∀ k, q (Quotient.mk _ (C'.dart k)) = true) ∧
      (∑ k : Fin (2 * t), agrees orient (C'.dart k)) =
        ∑ k : Fin (2 * t), agrees orient (C.dart k) := by
    by_cases hq0 : q (Quotient.mk _ d₀) = true
    · exact ⟨C, fun _ => rfl, fun _ => Iff.rfl, fun k => (hconst k).trans hq0, rfl⟩
    · have hq0F : q (Quotient.mk _ d₀) = false := Bool.eq_false_iff.mpr hq0
      let C' : SimpleDirectedCycle G (2 * t) :=
        { hL := C.hL
          dart := fun k => (C.dart (revIdx k)).reverse
          v_inj := fun k₁ k₂ h => by
            have h1 := C.step (revIdx k₁)
            have h2 := C.step (revIdx k₂)
            have heq := C.v_inj (h1.symm.trans (h.trans h2))
            have hv : (2 * t - 1 - k₁.val + 1) % (2 * t) =
                (2 * t - 1 - k₂.val + 1) % (2 * t) := congrArg Fin.val heq
            have hk1 := k₁.isLt; have hk2 := k₂.isLt
            ext
            by_cases h01 : k₁.val = 0 <;> by_cases h02 : k₂.val = 0
            · omega
            · have ha : 2 * t - 1 - 0 + 1 = 2 * t := by omega
              have hb : 2 * t - 1 - k₂.val + 1 < 2 * t := by omega
              rw [h01, ha, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
            · have ha : 2 * t - 1 - k₁.val + 1 < 2 * t := by omega
              have hb : 2 * t - 1 - 0 + 1 = 2 * t := by omega
              rw [h02, hb, Nat.mod_self, Nat.mod_eq_of_lt ha] at hv; omega
            · have ha : 2 * t - 1 - k₁.val + 1 < 2 * t := by omega
              have hb : 2 * t - 1 - k₂.val + 1 < 2 * t := by omega
              rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
          e_inj := fun k₁ k₂ h => by
            have h1 : revIdx k₁ = revIdx k₂ := C.e_inj h
            have hv := congrArg Fin.val h1
            simp only [revIdx] at hv; ext; omega
          step := fun k => by
            rw [Dart.reverse_reverse]
            let j : Fin (2 * t) := ⟨(k.val + 1) % (2 * t), Nat.mod_lt _ htpos⟩
            have hstep := C.step (revIdx j)
            have hnext : (⟨((revIdx j).val + 1) % (2 * t), Nat.mod_lt _ htpos⟩ : Fin (2 * t)) =
                revIdx k := by
              ext; simp only [revIdx, j]
              have hk := k.isLt
              by_cases hlast : k.val + 1 = 2 * t
              · rw [hlast, Nat.mod_self]
                have h1 : 2 * t - 1 - 0 + 1 = 2 * t := by omega
                rw [h1, Nat.mod_self]; omega
              · have hmod : (k.val + 1) % (2 * t) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hmod]
                have h1 : 2 * t - 1 - (k.val + 1) + 1 = 2 * t - 1 - k.val := by omega
                rw [h1, Nat.mod_eq_of_lt (show 2 * t - 1 - k.val < 2 * t by omega)]
            rw [hnext] at hstep; exact hstep.symm }
      refine ⟨C', ?_, ?_, ?_, ?_⟩
      · intro e
        dsimp only [xC]
        rw [decide_eq_decide]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨revIdx k, by simpa [C', Dart.reverse] using hk⟩
        · rintro ⟨k, hk⟩
          refine ⟨revIdx k, ?_⟩
          have hrr : revIdx (revIdx k) = k := by ext; simp [revIdx]; omega
          simpa [C', Dart.reverse, hrr] using hk
      · intro v; simp only [C']
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨⟨((revIdx k).val + 1) % (2 * t), Nat.mod_lt _ htpos⟩,
            (C.step (revIdx k)).symm.trans hk⟩
        · rintro ⟨k, hk⟩
          let p : Fin (2 * t) := ⟨(k.val + 2 * t - 1) % (2 * t), Nat.mod_lt _ htpos⟩
          refine ⟨revIdx p, ?_⟩
          have hrr : revIdx (revIdx p) = p := by ext; simp [revIdx]; omega
          rw [hrr, C.step p]
          have hpnext : (⟨(p.val + 1) % (2 * t), Nat.mod_lt _ htpos⟩ : Fin (2 * t)) = k := by
            ext; simp only [p]; have hklt := k.isLt
            by_cases h0 : k.val = 0
            · rw [h0]; simp [Nat.mod_eq_of_lt (show 2 * t - 1 < 2 * t by omega),
                Nat.sub_add_cancel htpos]
            · have h1 : k.val + 2 * t - 1 = 2 * t + (k.val - 1) := by omega
              have h2 : k.val - 1 < 2 * t := by omega
              have h3 : 1 ≤ k.val := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel h3,
                Nat.mod_eq_of_lt hklt]
          rw [hpnext]; exact hk
      · intro k
        have hbd := r.faceBoundary_dart q (C.dart (revIdx k))
        rw [hq_bd] at hbd
        have hx : xC (C.dart (revIdx k)).1 = true := by simp [xC]
        rw [hx, hconst (revIdx k)] at hbd
        change true = (q (Quotient.mk _ d₀) ^^ q (Quotient.mk _ (C.dart (revIdx k)).reverse)) at hbd
        rw [hq0F, Bool.false_xor] at hbd
        exact hbd.symm
      · let revEquiv : Fin (2 * t) ≃ Fin (2 * t) :=
          ⟨revIdx, revIdx, fun k => by ext; simp [revIdx]; omega,
            fun k => by ext; simp [revIdx]; omega⟩
        simp only [C', agrees_reverse]
        have hnot : ∀ b : Bool, (!b) = b + true := fun b => by cases b <;> rfl
        simp_rw [hnot]
        rw [Finset.sum_add_distrib, bool_sum_const_true, Finset.card_fin]
        have hev : ¬ ((2 * t) % 2 = 1) := by omega
        rw [decide_eq_false hev, Bool.add_eq_xor, Bool.xor_false]
        exact Equiv.sum_comp revEquiv (fun k => agrees orient (C.dart k))
  obtain ⟨C', hC'_e, hC'_v, hC'_qpos, hC'_sum⟩ := hC'_exists
  rw [← hC'_sum]
  have hq_bd' : r.faceBoundary q = fun e => decide (∃ k : Fin (2 * t), (C'.dart k).1 = e) := by
    rw [hq_bd]; funext e; exact (hC'_e e).symm
  let F_pos := Finset.univ.filter (fun f : r.Face => q f = true)
  let E_in := Finset.univ.filter (fun e : Fin G.edges.length =>
    q (Quotient.mk _ (e, false)) = true ∧ q (Quotient.mk _ (e, true)) = true)
  let V_in := G.vertices.toFinset.filter (fun v =>
    (∀ k : Fin (2 * t), (C'.dart k).vertex ≠ v) ∧
      ∃ d : Dart G, d.vertex = v ∧ q (Quotient.mk _ d) = true)
  have hEul := euler_interior_parity
    (Finset.univ.filter fun e : Fin G.edges.length =>
      q (Quotient.mk _ (e, false)) = false ∧ q (Quotient.mk _ (e, true)) = false).card
    r hDecl hNoLoop hr C' q hq_bd' hC'_qpos rfl
  have hFpos_card : Nat.card {f : r.Face // q f = true} = F_pos.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only at hEul
  rw [hFpos_card] at hEul
  -- Show `V_in.card` is EVEN via the fixed-point-free involution `fpfOfMatch M₁`!
  have hVin_even : V_in.card % 2 = 0 := by
    have hq_const_v : ∀ (d₁ d₂ : Dart G), d₁.vertex = d₂.vertex →
        (∀ k : Fin (2 * t), (C'.dart k).vertex ≠ d₁.vertex) →
        q (Quotient.mk _ d₁) = q (Quotient.mk _ d₂) := by
      intro d₁ d₂ hv hnotC
      have hsc : r.rotate.SameCycle d₁ d₂ := (r.sameCycle_iff d₁ d₂).mpr hv
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      clear hv hsc
      rw [← Equiv.Perm.iterate_eq_pow]
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [ih, Function.iterate_succ_apply']
          let y := r.rotate (r.rotate^[n] d₁)
          have hbd := r.faceBoundary_rotate q y
          have hyv : y.vertex = d₁.vertex :=
            ((r.sameCycle_iff d₁ y).mp ⟨((n + 1 : ℕ) : ℤ), by
              rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, Function.iterate_succ_apply']⟩).symm
          have hx0 : r.faceBoundary q y.1 = false := by
            rw [hq_bd', decide_eq_false_iff_not]
            rintro ⟨k, hk⟩
            have hcases : y = C'.dart k ∨ y = (C'.dart k).reverse := by
              rcases hy : y with ⟨e, b⟩; rcases hdk : C'.dart k with ⟨e', b'⟩
              have : e' = e := by simpa [hy, hdk] using hk
              subst this; cases b <;> cases b' <;> simp [Dart.reverse]
            rcases hcases with h | h
            · exact hnotC k (h ▸ hyv)
            · exact hnotC ⟨(k.val + 1) % (2 * t), Nat.mod_lt _ htpos⟩
                ((C'.step k).symm.trans (h ▸ hyv))
          rw [hx0, Bool.add_eq_xor] at hbd
          have hsym : r.rotate.symm y = r.rotate^[n] d₁ := r.rotate.symm_apply_apply _
          rw [hsym] at hbd
          cases h1 : q (Quotient.mk _ y) <;> cases h2 : q (Quotient.mk _ (r.rotate^[n] d₁)) <;>
            simp only [h1, h2] at hbd <;> first | rfl | exact absurd hbd (by decide)
    let τ := (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).val
    let S_idx : Finset (Fin (2 * m)) :=
      Finset.univ.filter fun i => G.vertices[i.val]'(by omega) ∈ V_in
    have hcard_eq : S_idx.card = V_in.card := by
      have himg : S_idx.image (fun i : Fin (2 * m) => G.vertices[i.val]'(by omega)) = V_in := by
        ext v
        simp only [Finset.mem_image, S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          have hvm : v ∈ G.vertices := List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
          exact ⟨vIdx hEven v hvm, by rwa [getElem_vIdx], getElem_vIdx hEven v hvm⟩
      rw [← himg, Finset.card_image_of_injective _ (fun i j h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp h))]
    have hclosed : ∀ i ∈ S_idx, τ i ∈ S_idx := by
      intro i hi
      simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨_, hnotC, d, hdv, hqd⟩ := Finset.mem_filter.mp hi
      let dm := matchDart hEven M₁ i
      have hdm := matchDart_spec hEven M₁ i
      have hτv : G.vertices[(τ i).val]'(by omega) = dm.reverse.vertex :=
        getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁ i
      have hnotC_τ : ∀ k : Fin (2 * t),
          (C'.dart k).vertex ≠ G.vertices[(τ i).val]'(by omega) := by
        intro k hk
        have hvC : ∃ k', (C.dart k').vertex = G.vertices[(τ i).val]'(by omega) :=
          (hC'_v _).mp ⟨k, hk⟩
        obtain ⟨k₂, hk₂⟩ := hM1_closed (τ i) hvC
        have hτ2 : (matchDart hEven M₁ (τ i)).reverse.vertex = G.vertices[i.val]'(by omega) := by
          have hsq := congrArg (fun p => p i) (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).property.1
          change τ (τ i) = i at hsq
          have h1 : G.vertices[(τ (τ i)).val]'(by omega) =
              (matchDart hEven M₁ (τ i)).reverse.vertex :=
            getElem_fpfOfMatch hNodup hDecl hNoLoop hEven M₁ (τ i)
          simp only [hsq] at h1; exact h1.symm
        rw [hτ2] at hk₂
        obtain ⟨k₃, hk₃⟩ := (hC'_v _).mpr ⟨k₂, hk₂⟩
        exact hnotC k₃ hk₃
      have hqdm : q (Quotient.mk _ dm) = true := by
        rw [← hq_const_v dm d (hdm.2.1.trans hdv.symm) (by rw [hdm.2.1]; exact hnotC)] at hqd
        exact hqd
      have hdm_notC : r.faceBoundary q dm.1 = false := by
        rw [hq_bd', decide_eq_false_iff_not]
        rintro ⟨k, hk⟩
        have hcases : dm = C'.dart k ∨ dm = (C'.dart k).reverse := by
          rcases h1 : dm with ⟨e, b⟩; rcases h2 : C'.dart k with ⟨e', b'⟩
          have : e' = e := by simpa [h1, h2] using hk
          subst this; cases b <;> cases b' <;> simp [Dart.reverse]
        rcases hcases with h | h
        · exact hnotC k (h ▸ hdm.2.1)
        · exact hnotC ⟨(k.val + 1) % (2 * t), Nat.mod_lt _ htpos⟩
            ((C'.step k).symm.trans (h ▸ hdm.2.1))
      have hqdm_rev : q (Quotient.mk _ dm.reverse) = true := by
        have hbd := r.faceBoundary_dart q dm
        rw [hdm_notC, hqdm] at hbd
        cases h : q (Quotient.mk _ dm.reverse)
        · rw [h] at hbd; exact absurd hbd (by decide)
        · rfl
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
        hnotC_τ, dm.reverse, hτv.symm, hqdm_rev⟩
    have heven_card : ∀ (S : Finset (Fin (2 * m))),
        (∀ i ∈ S, τ i ∈ S) → S.card % 2 = 0 := by
      intro S
      induction hSc : S.card using Nat.strong_induction_on generalizing S with
      | _ n ih =>
          intro hcl
          by_cases hemp : S = ∅
          · subst hemp; simp at hSc; omega
          · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            let b := τ a
            have hb : b ∈ S := hcl a ha
            have hab : b ≠ a := (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).property.2 a
            let S' := (S.erase a).erase b
            have hcl' : ∀ i ∈ S', τ i ∈ S' := by
              intro i hi
              have hib : i ≠ b := (Finset.mem_erase.mp hi).1
              have hi' := (Finset.mem_erase.mp hi).2
              have hia : i ≠ a := (Finset.mem_erase.mp hi').1
              have hiS : i ∈ S := (Finset.mem_erase.mp hi').2
              have hsq : ∀ x, τ (τ x) = x := fun x =>
                congrArg (fun p => p x) (fpfOfMatch hNodup hDecl hNoLoop hEven M₁).property.1
              refine Finset.mem_erase.mpr ⟨fun h => hia (by rw [← hsq i, h, hsq a]),
                Finset.mem_erase.mpr ⟨fun h => hib (by rw [← hsq i, h]), hcl i hiS⟩⟩
            have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab, hb⟩
            have hcard' : S'.card + 2 = S.card := by
              have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb'
              have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
              omega
            have hih := ih S'.card (by omega) S' rfl hcl'
            omega
    rw [← hcard_eq]
    exact heven_card S_idx hclosed
  have hsum_F : (∑ f ∈ F_pos, faceOrientParity r orient f) = decide (F_pos.card % 2 = 1) := by
    rw [← bool_sum_const_true F_pos]
    exact Finset.sum_congr rfl fun f hf => hq_odd f (Finset.mem_filter.mp hf).2
  have h0f : (0 : Bool) = false := rfl
  have hsum_darts : (∑ f ∈ F_pos, faceOrientParity r orient f) =
      ∑ d : Dart G, if q (Quotient.mk _ d) = true then agrees orient d else false := by
    simp_rw [faceOrientParity_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hqd : q (Quotient.mk _ d) = true
    · rw [ite_eq_left hqd, Finset.sum_eq_single (Quotient.mk _ d)]
      · simp
      · intro f _ hne; rw [ite_eq_right hne.symm]; rfl
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (Quotient.mk _ d : r.Face), hqd⟩) h
    · rw [ite_eq_right hqd, ← h0f]
      refine Finset.sum_eq_zero fun f hf => ?_
      have hne : (Quotient.mk _ d : r.Face) ≠ f := fun h => hqd (h ▸ (Finset.mem_filter.mp hf).2)
      rw [ite_eq_right hne]
  have hq_rev' : ∀ k : Fin (2 * t), q (Quotient.mk _ (C'.dart k).reverse) = false := fun k => by
    have hbd := r.faceBoundary_dart q (C'.dart k)
    rw [hq_bd'] at hbd
    have hx : decide (∃ j : Fin (2 * t), (C'.dart j).1 = (C'.dart k).1) = true :=
      decide_eq_true_eq.mpr ⟨k, rfl⟩
    change decide (∃ j : Fin (2 * t), (C'.dart j).1 = (C'.dart k).1) =
      (q (Quotient.mk _ (C'.dart k)) ^^ q (Quotient.mk _ (C'.dart k).reverse)) at hbd
    rw [hx, hC'_qpos k, Bool.true_xor] at hbd
    cases h : q (Quotient.mk _ (C'.dart k).reverse)
    · rfl
    · rw [h] at hbd; exact absurd hbd (by decide)
  have hsum_edges : (∑ d : Dart G, if q (Quotient.mk _ d) = true then agrees orient d else false) =
      decide (E_in.card % 2 = 1) + ∑ k : Fin (2 * t), agrees orient (C'.dart k) := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ e : Fin G.edges.length,
        (∑ b : Bool, if q (Quotient.mk _ (e, b)) = true then agrees orient (e, b) else false) =
          (if e ∈ E_in then true else false) +
          (∑ k : Fin (2 * t), if (C'.dart k).1 = e then agrees orient (C'.dart k) else false) := by
      intro e
      rw [Fintype.sum_bool]
      by_cases hex : ∃ k : Fin (2 * t), (C'.dart k).1 = e
      · obtain ⟨k₀, hk₀⟩ := hex
        have hnotIn : e ∉ E_in := by
          intro hm
          have hboth := (Finset.mem_filter.mp hm).2
          have hrev := hq_rev' k₀
          rcases hdk : C'.dart k₀ with ⟨e', b⟩
          have he' : e' = e := by simpa [hdk] using hk₀
          subst he'; cases b <;> simp_all [Dart.reverse]
        rw [ite_eq_right hnotIn, ← h0f, zero_add, Finset.sum_eq_single k₀]
        · rw [ite_eq_left hk₀]
          have hpos := hC'_qpos k₀
          have hrev := hq_rev' k₀
          rcases hdk : C'.dart k₀ with ⟨e', b⟩
          have he' : e' = e := by simpa [hdk] using hk₀
          subst he'
          rw [hdk] at hpos hrev
          cases b
          · simp only [Dart.reverse, Bool.not_false] at hrev
            rw [h0f, hpos, hrev]; simp [Bool.add_eq_xor]
          · simp only [Dart.reverse, Bool.not_true] at hrev
            rw [h0f, hpos, hrev]; simp [Bool.add_eq_xor]
        · intro k _ hne; exact ite_eq_right (fun h => hne (C'.e_inj (h.trans hk₀.symm)))
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · have hsum0 : (∑ k : Fin (2 * t),
            if (C'.dart k).1 = e then agrees orient (C'.dart k) else false) = false := by
          rw [← h0f]
          refine Finset.sum_eq_zero fun k _ => ?_
          exact ite_eq_right (fun h => hex ⟨k, h⟩)
        rw [hsum0, ← h0f, add_zero]
        have hbd : (q (Quotient.mk _ (e, false)) ^^ q (Quotient.mk _ (e, true))) = false := by
          have h1 := congrFun hq_bd' e
          rw [faceBoundary] at h1
          rw [h1, decide_eq_false_iff_not]; exact hex
        cases hF : q (Quotient.mk _ (e, false)) <;> cases hT : q (Quotient.mk _ (e, true))
        · simp [E_in, hF, hT]
        · simp [hF, hT] at hbd
        · simp [hF, hT] at hbd
        · simp only [E_in, Finset.mem_filter, Finset.mem_univ, hF, hT, and_self, ↓reduceIte]
          have hrev := agrees_reverse orient ((e, false) : Dart G)
          change agrees orient (e, true) = !agrees orient (e, false) at hrev
          rw [hrev, Bool.add_eq_xor]
          cases agrees orient (e, false) <;> rfl
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, bool_sum_ite_true]
    have hfilt : (Finset.univ.filter fun e : Fin G.edges.length => e ∈ E_in) = E_in := by
      ext e; simp
    rw [hfilt]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (C'.dart k).1]
    · simp
    · intro e _ hne; rw [ite_eq_right hne.symm]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_F] at hsum_darts
  rw [← hsum_darts] at hsum_edges
  have hpar_eq : decide (F_pos.card % 2 = 1) = !decide (E_in.card % 2 = 1) := by
    have h1 : (F_pos.card + E_in.card) % 2 = 1 := by
      dsimp only [F_pos, E_in, V_in] at hEul hVin_even ⊢; omega
    by_cases hF : F_pos.card % 2 = 1 <;> by_cases hE : E_in.card % 2 = 1 <;>
      simp [hF, hE] <;> omega
  rw [hpar_eq, Bool.add_eq_xor] at hsum_edges
  cases hE : decide (E_in.card % 2 = 1) <;>
    cases hS : (∑ k : Fin (2 * t), agrees orient (C'.dart k)) <;>
    simp_all

end Papers.arxiv_1001_0464
