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

public import Papers.arxiv_1001_0464.FKTExpand

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hadamard Holographic Reduction to Weighted Perfect Matchings

Proves `hol3Raw_diag_eq_matchSum`: on any planar 3-regular multigraph `(G, c)` and any `x ≠ 1`,
`hol3Raw x 1 x G` equals `(1 / 4) ^ |V| * (2 * (x - 1)) ^ |E|` times the weighted sum over all
perfect matchings of `fisherExpandGraph G c` with spoke weight `(x + 1) / (x - 1)` and triangle
edge weight `1`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate
open scoped BigOperators Matrix

/-! ### Hadamard Holographic Reduction to Weighted Perfect Matchings -/

private theorem tri_match_bool (s0 s1 s2 t0 t1 t2 : Bool)
    (h0 : (if s0 then 1 else 0) + (if t0 then 1 else 0) + (if t2 then 1 else 0) = 1)
    (h1 : (if s1 then 1 else 0) + (if t1 then 1 else 0) + (if t0 then 1 else 0) = 1)
    (h2 : (if s2 then 1 else 0) + (if t2 then 1 else 0) + (if t1 then 1 else 0) = 1) :
    ((!s0 ^^ !s1 ^^ !s2) = false) ∧
      (t0 = (!s0 && !s1)) ∧ (t1 = (!s1 && !s2)) ∧ (t2 = (!s2 && !s0)) := by
  revert s0 s1 s2 t0 t1 t2 h0 h1 h2; decide

private noncomputable def fisherDartEquiv {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) : Dart G ≃ Fin G.vertices.length × Fin 3 :=
  Equiv.ofBijective _ (fisherDartMap_bijective hP.1 ((verifyGenusZero_eq_true_iff G c).mp hP.2).1)

private noncomputable def fisherSpoke {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) (j : Fin G.vertices.length) (r : Fin 3) : Dart G :=
  (fisherDartEquiv hP).symm (j, r)

private abbrev fisherEvenAt {G : Graph} {c : RotationCertificate} (hP : IsPlaneReg3 (G, c))
    (η : Fin G.edges.length → Bool) (j : Fin G.vertices.length) : Prop :=
  (η (fisherSpoke hP j 0).1 ^^ η (fisherSpoke hP j 1).1 ^^ η (fisherSpoke hP j 2).1) = false

private theorem fisherSpoke_vertex {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) (j : Fin G.vertices.length) (r : Fin 3) :
    (fisherSpoke hP j r).vertex = G.vertices[j.val] := by
  have h1 := congrArg Prod.fst ((fisherDartEquiv hP).apply_symm_apply (j, r))
  have hidx : G.vertices.idxOf (fisherSpoke hP j r).vertex = j.val := congrArg Fin.val h1
  have hm := List.idxOf_lt_length_iff.mpr
    (RotationSystem.vertex_mem ((endpointsDeclared_iff G).mpr hP.1.2.1) (fisherSpoke hP j r))
  calc (fisherSpoke hP j r).vertex = G.vertices[G.vertices.idxOf (fisherSpoke hP j r).vertex]'hm :=
      (List.getElem_idxOf hm).symm
    _ = G.vertices[j.val] := by simp [hidx]

private theorem fisherSpoke_slot {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) (j : Fin G.vertices.length) (r : Fin 3) :
    fisherDartSlot G c (fisherSpoke hP j r) = r :=
  congrArg Prod.snd ((fisherDartEquiv hP).apply_symm_apply (j, r))

private theorem fisherSpoke_inj {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) (j : Fin G.vertices.length) :
    Function.Injective (fisherSpoke hP j) := fun _ _ h =>
  congrArg Prod.snd ((fisherDartEquiv hP).symm.injective h)

private theorem hol3Raw_diag_eq_evenSum (x : ℂ) (hx1 : x ≠ 1) {G : Graph}
    {c : RotationCertificate} (hP : IsPlaneReg3 (G, c)) :
    hol3Raw x 1 x G =
      (1 / 4 : ℂ) ^ G.vertices.length * (2 * (x - 1)) ^ G.edges.length *
        ∑ η : {η : Fin G.edges.length → Bool // ∀ j, fisherEvenAt hP η j},
          ∏ e : Fin G.edges.length, if η.val e = false then (x + 1) / (x - 1) else 1 := by
  classical
  have hG := hP.1
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, -(1 / 2)]
  have hTS : T * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hol3Raw_holographic_transform x x hG T S hTS]
  have hEdgeVal : ∀ b0 b1 : Bool,
      (∑ i : Bool, ∑ j : Bool,
        T (boolToFin2 i) (boolToFin2 b0) * T (boolToFin2 j) (boolToFin2 b1) *
          edgeWeight x 1 x i j) =
      if b0 = b1 then (if b0 = false then 2 * (x + 1) else 2 * (x - 1)) else 0 := by
    intro b0 b1
    cases b0 <;> cases b1 <;> simp [T] <;> ring
  simp_rw [hEdgeVal]
  have hSumEdge :
      (∑ τ : Dart G → Bool,
        (∏ e : Fin G.edges.length,
          if τ (e, false) = τ (e, true) then
            (if τ (e, false) = false then 2 * (x + 1) else 2 * (x - 1))
          else 0) *
        (∏ v : Fin G.vertices.length,
          ∑ c0 : Bool, ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
            S (boolToFin2 (τ d)) (boolToFin2 c0))) =
      ∑ η : Fin G.edges.length → Bool,
        (∏ e : Fin G.edges.length, if η e = false then 2 * (x + 1) else 2 * (x - 1)) *
        (∏ v : Fin G.vertices.length,
          ∑ c0 : Bool, ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
            S (boolToFin2 (η d.1)) (boolToFin2 c0)) := by
    let emb : (Fin G.edges.length → Bool) → (Dart G → Bool) := fun η d => η d.1
    have hemb_inj : Function.Injective emb := fun _ _ h => funext fun e => congrFun h (e, false)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      exact Finset.sum_congr rfl fun η _ => by simp [emb]
    · intro τ _ hnot
      have hex : ∃ e : Fin G.edges.length, τ (e, false) ≠ τ (e, true) := by
        by_contra hall; push Not at hall; apply hnot
        refine Finset.mem_image.mpr ⟨fun e => τ (e, false), Finset.mem_univ _, ?_⟩
        funext ⟨e, b⟩
        cases b
        · rfl
        · exact hall e
      obtain ⟨e₀, he₀⟩ := hex
      have h0 : (∏ e : Fin G.edges.length,
          if τ (e, false) = τ (e, true) then
            (if τ (e, false) = false then 2 * (x + 1) else 2 * (x - 1))
          else (0 : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e₀) (by rw [ite_eq_right he₀])
      rw [h0, zero_mul]
  rw [hSumEdge]
  have hfilt_v : ∀ j : Fin G.vertices.length,
      (Finset.univ.filter fun d : Dart G => d.vertex = G.vertices[j.val]) =
        Finset.univ.image (fisherSpoke hP j) := by
    intro j; ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hdv
      refine ⟨fisherDartSlot G c d, ?_⟩
      apply (fisherDartEquiv hP).injective
      rw [show fisherDartEquiv hP (fisherSpoke hP j (fisherDartSlot G c d)) =
        (j, fisherDartSlot G c d) from (fisherDartEquiv hP).apply_symm_apply _]
      exact Prod.ext (Fin.ext (by simp [fisherDartEquiv, hdv, hG.1.idxOf_getElem j.val j.isLt]))
        rfl
    · rintro ⟨r, rfl⟩; exact fisherSpoke_vertex hP j r
  have hVertVal : ∀ (η : Fin G.edges.length → Bool) (j : Fin G.vertices.length),
      (∑ c0 : Bool, ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[j.val]),
        S (boolToFin2 (η d.1)) (boolToFin2 c0)) =
      if fisherEvenAt hP η j then (1 / 4 : ℂ) else 0 := by
    intro η j; rw [hfilt_v j]
    have hprod : ∀ c0 : Bool,
        (∏ d ∈ Finset.univ.image (fisherSpoke hP j), S (boolToFin2 (η d.1)) (boolToFin2 c0)) =
        S (boolToFin2 (η (fisherSpoke hP j 0).1)) (boolToFin2 c0) *
        S (boolToFin2 (η (fisherSpoke hP j 1).1)) (boolToFin2 c0) *
        S (boolToFin2 (η (fisherSpoke hP j 2).1)) (boolToFin2 c0) := fun c0 => by
      rw [Finset.prod_image (fun _ _ _ _ h => fisherSpoke_inj hP j h), Fin.prod_univ_three]
    simp_rw [hprod, Fintype.sum_bool]
    dsimp only [fisherEvenAt]
    by_cases h0 : η (fisherSpoke hP j 0).1 = true <;>
      by_cases h1 : η (fisherSpoke hP j 1).1 = true <;>
      by_cases h2 : η (fisherSpoke hP j 2).1 = true <;>
      simp [S, h0, h1, h2] <;> ring
  simp_rw [hVertVal]
  have hEdgeFactor : ∀ η : Fin G.edges.length → Bool,
      (∏ e : Fin G.edges.length, if η e = false then 2 * (x + 1) else 2 * (x - 1)) =
      (2 * (x - 1)) ^ G.edges.length *
        ∏ e : Fin G.edges.length, if η e = false then (x + 1) / (x - 1) else 1 := by
    intro η
    have hc : (2 * (x - 1)) ^ G.edges.length = ∏ _e : Fin G.edges.length, (2 * (x - 1)) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases η e
    · simp only [↓reduceIte]; field_simp [hxm1]
    · simp
  have hVertProd : ∀ η : Fin G.edges.length → Bool,
      (∏ j : Fin G.vertices.length, if fisherEvenAt hP η j then (1 / 4 : ℂ) else 0) =
      if ∀ j, fisherEvenAt hP η j then (1 / 4 : ℂ) ^ G.vertices.length else 0 := by
    intro η
    by_cases hall : ∀ j, fisherEvenAt hP η j
    · rw [ite_eq_left hall]
      have h1 : ∀ j ∈ (Finset.univ : Finset (Fin G.vertices.length)),
          (if fisherEvenAt hP η j then (1 / 4 : ℂ) else 0) = 1 / 4 :=
        fun j _ => ite_eq_left (hall j)
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_fin]
    · rw [ite_eq_right hall]
      push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
  simp_rw [hEdgeFactor, hVertProd]
  let P : (Fin G.edges.length → Bool) → Prop := fun η => ∀ j, fisherEvenAt hP η j
  have hsub : (∑ η : {η : Fin G.edges.length → Bool // P η},
        ∏ e : Fin G.edges.length, if η.val e = false then (x + 1) / (x - 1) else (1 : ℂ)) =
      ∑ η ∈ Finset.univ.filter P,
        ∏ e : Fin G.edges.length, if η e = false then (x + 1) / (x - 1) else (1 : ℂ) :=
    (Finset.sum_subtype (Finset.univ.filter P) (fun η => by simp [P])
      (fun η => ∏ e : Fin G.edges.length,
        if η e = false then (x + 1) / (x - 1) else (1 : ℂ))).symm
  change _ = (1 / 4 : ℂ) ^ G.vertices.length * (2 * (x - 1)) ^ G.edges.length *
      ∑ η : {η : Fin G.edges.length → Bool // P η},
        ∏ e : Fin G.edges.length, if η.val e = false then (x + 1) / (x - 1) else (1 : ℂ)
  rw [hsub, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)]
  · refine Finset.sum_congr rfl fun η hη => ?_
    rw [ite_eq_left (Finset.mem_filter.mp hη).2]; ring
  · intro η _ hnot
    have hnf : ¬ P η := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [ite_eq_right hnf, mul_zero]

private theorem evenSum_eq_matchSum (w : ℂ) {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) :
    (∑ η : {η : Fin G.edges.length → Bool // ∀ j, fisherEvenAt hP η j},
        ∏ e : Fin G.edges.length, if η.val e = false then w else 1) =
      ∑ M : EdgePerfMatch (fisherExpandGraph G c),
        ∏ e ∈ M.val, if e.val < G.edges.length then w else (1 : ℂ) := by
  classical
  have hG := hP.1
  let G' := fisherExpandGraph G c
  have hG'_elen : G'.edges.length = G.edges.length + 3 * G.vertices.length :=
    fisherExpandGraph_edges_len G c
  let triEdge (j : Fin G.vertices.length) (r : Fin 3) : Fin G'.edges.length :=
    ⟨G.edges.length + 3 * j.val + r.val, by rw [hG'_elen]; omega⟩
  let spokeEdge (e : Fin G.edges.length) : Fin G'.edges.length :=
    ⟨e.val, by rw [hG'_elen]; omega⟩
  have hDartsAt : ∀ (j : Fin G.vertices.length) (r : Fin 3) (d : Dart G'),
      d.vertex = G.vertices.sum + 1 + 3 * j.val + r.val ↔
        d = (spokeEdge (fisherSpoke hP j r).1, (fisherSpoke hP j r).2) ∨
        d = (triEdge j r, false) ∨
        d = (triEdge j ⟨(r.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, true) := by
    intro j r d
    constructor
    · intro hdv
      by_cases hlt : d.1.val < G.edges.length
      · left
        let dg : Dart G := (⟨d.1.val, hlt⟩, d.2)
        have hdg_v := fisherExpand_spoke_vertex (c := c) hG dg
        have heq : G.vertices.sum + 1 + 3 * G.vertices.idxOf dg.vertex +
            (fisherDartSlot G c dg).val = G.vertices.sum + 1 + 3 * j.val + r.val :=
          hdg_v.symm.trans hdv
        have hdg_eq : dg = fisherSpoke hP j r := by
          apply (fisherDartEquiv hP).injective
          rw [show fisherDartEquiv hP (fisherSpoke hP j r) = (j, r) from
            (fisherDartEquiv hP).apply_symm_apply _]
          exact Prod.ext (Fin.ext (by dsimp [fisherDartEquiv]; omega))
            (Fin.ext (by dsimp [fisherDartEquiv]; omega))
        exact Prod.ext (Fin.ext (congrArg (fun z : Dart G => z.1.val) hdg_eq))
          (congrArg (fun z : Dart G => z.2) hdg_eq)
      · right
        rcases d with ⟨e, b⟩
        dsimp only at hlt
        set t := e.val - G.edges.length
        have ht : t < 3 * G.vertices.length := by have := e.isLt; omega
        have hj' : t / 3 < G.vertices.length := by omega
        have hr' : t % 3 < 3 := Nat.mod_lt t (by decide)
        have he_eq : G.edges.length + 3 * (t / 3) + t % 3 = e.val := by omega
        have hte := fisherExpand_tri_edge G c hj' hr'
        have hget : G'.edges[e.val] =
            (G.vertices.sum + 1 + 3 * (t / 3) + t % 3,
              G.vertices.sum + 1 + 3 * (t / 3) + (t % 3 + 1) % 3) := by
          simpa only [he_eq] using hte
        cases b
        · left
          rw [dart_vertex_eq_edges_fst, hget] at hdv
          have hj_eq : t / 3 = j.val := by omega
          have hr_eq : t % 3 = r.val := by omega
          exact Prod.ext (Fin.ext (by dsimp [triEdge]; omega)) rfl
        · right
          rw [dart_vertex_eq_edges_snd, hget] at hdv
          have hmod_lt : (t % 3 + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
          have hj_eq : t / 3 = j.val := by omega
          have hr_eq : (t % 3 + 1) % 3 = r.val := by omega
          have htmod : t % 3 = (r.val + 2) % 3 := by omega
          exact Prod.ext (Fin.ext (by dsimp [triEdge]; omega)) rfl
    · rintro (rfl | rfl | rfl)
      · have h := fisherExpand_spoke_vertex (c := c) hG (fisherSpoke hP j r)
        rw [h, fisherSpoke_vertex hP j r, hG.1.idxOf_getElem j.val j.isLt, fisherSpoke_slot hP j r]
      · rw [dart_vertex_eq_edges_fst]
        simpa [triEdge] using congrArg Prod.fst (fisherExpand_tri_edge G c j.isLt r.isLt)
      · rw [dart_vertex_eq_edges_snd]
        have h := congrArg Prod.snd
          (fisherExpand_tri_edge G c j.isLt (Nat.mod_lt (r.val + 2) (by decide)))
        have hmod : ((r.val + 2) % 3 + 1) % 3 = r.val := by
          rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr | hr | hr <;> omega
        simpa [triEdge, hmod] using h
  let toSet (η : Fin G.edges.length → Bool) : Finset (Fin G'.edges.length) :=
    Finset.univ.filter fun e =>
      if hlt : e.val < G.edges.length then η ⟨e.val, hlt⟩ = false
      else
        let t := e.val - G.edges.length
        let j : Fin G.vertices.length := ⟨t / 3, by have := e.isLt; omega⟩
        let r : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
        let r' : Fin 3 := ⟨(t % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩
        η (fisherSpoke hP j r).1 = true ∧ η (fisherSpoke hP j r').1 = true
  have hmem_spoke : ∀ η e, spokeEdge e ∈ toSet η ↔ η e = false := fun η e => by
    simp [toSet, spokeEdge, e.isLt]
  have hmem_tri : ∀ η j r,
      triEdge j r ∈ toSet η ↔
        η (fisherSpoke hP j r).1 = true ∧
          η (fisherSpoke hP j ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 = true := by
    intro η j r
    have hnot : ¬ (G.edges.length + 3 * j.val + r.val < G.edges.length) := by omega
    have hdiv : (G.edges.length + 3 * j.val + r.val - G.edges.length) / 3 = j.val := by omega
    have hmod : (G.edges.length + 3 * j.val + r.val - G.edges.length) % 3 = r.val := by omega
    simp only [toSet, triEdge, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceDIte]
    have h1 : (⟨(G.edges.length + 3 * j.val + r.val - G.edges.length) / 3, by omega⟩ :
        Fin G.vertices.length) = j := Fin.ext hdiv
    have h2 : (⟨(G.edges.length + 3 * j.val + r.val - G.edges.length) % 3,
        Nat.mod_lt _ (by decide)⟩ : Fin 3) = r := Fin.ext hmod
    have h3 : (⟨((G.edges.length + 3 * j.val + r.val - G.edges.length) % 3 + 1) % 3,
        Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by rw [hmod])
    rw [h1, h2, h3]
  have hCardAt : ∀ (M : Finset (Fin G'.edges.length)) (j : Fin G.vertices.length) (r : Fin 3),
      (Finset.univ.filter fun d : Dart G' =>
          d.1 ∈ M ∧ d.vertex = G.vertices.sum + 1 + 3 * j.val + r.val).card =
        (if spokeEdge (fisherSpoke hP j r).1 ∈ M then 1 else 0) +
        (if triEdge j r ∈ M then 1 else 0) +
        (if triEdge j ⟨(r.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ ∈ M then 1 else 0) := by
    intro M j r
    let dA : Dart G' := (spokeEdge (fisherSpoke hP j r).1, (fisherSpoke hP j r).2)
    let dB : Dart G' := (triEdge j r, false)
    let dC : Dart G' := (triEdge j ⟨(r.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, true)
    have hAB : dA ≠ dB := fun h => by
      have hv := congrArg (fun z : Dart G' => z.1.val) h
      dsimp [dA, dB, spokeEdge, triEdge] at hv; have := (fisherSpoke hP j r).1.isLt; omega
    have hAC : dA ≠ dC := fun h => by
      have hv := congrArg (fun z : Dart G' => z.1.val) h
      dsimp [dA, dC, spokeEdge, triEdge] at hv; have := (fisherSpoke hP j r).1.isLt; omega
    have hBC : dB ≠ dC := fun h =>
      absurd (show false = true from congrArg Prod.snd h) (by decide)
    have hEqSet : (Finset.univ.filter fun d : Dart G' =>
        d.1 ∈ M ∧ d.vertex = G.vertices.sum + 1 + 3 * j.val + r.val) =
        ({dA, dB, dC} : Finset (Dart G')).filter (fun d => d.1 ∈ M) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hDartsAt j r d, dA, dB, dC]
      tauto
    rw [hEqSet, Finset.card_filter, Finset.sum_insert (by simp [hAB, hAC]),
      Finset.sum_insert (by simp [hBC]), Finset.sum_singleton]
    dsimp only [dA, dB, dC]; omega
  let toMatch : {η : Fin G.edges.length → Bool // ∀ j, fisherEvenAt hP η j} → EdgePerfMatch G' :=
    fun ⟨η, hη⟩ => ⟨toSet η, fun v hv => by
      rw [fisherExpandGraph_vertices] at hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      have ht' : t < 3 * G.vertices.length := List.mem_range.mp ht
      let j : Fin G.vertices.length := ⟨t / 3, by omega⟩
      let r : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
      have hteq : G.vertices.sum + 1 + t = G.vertices.sum + 1 + 3 * j.val + r.val := by
        dsimp [j, r]; omega
      rw [hteq, hCardAt (toSet η) j r]
      simp only [hmem_spoke, hmem_tri]
      have hev := hη j
      dsimp only [fisherEvenAt] at hev
      have h01 : (⟨((0 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
      have h02 : (⟨((0 : Fin 3).val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
      have h12 : (⟨((1 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
      have h10 : (⟨((1 : Fin 3).val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
      have h20 : (⟨((2 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
      have h21 : (⟨((2 : Fin 3).val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
        rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with hr | hr | hr
        · left; exact Fin.ext hr
        · right; left; exact Fin.ext hr
        · right; right; exact Fin.ext hr
      rcases hr3 with hr | hr | hr
      · rw [hr]; simp only [h01, h02]
        cases h0 : η (fisherSpoke hP j 0).1 <;> cases h1 : η (fisherSpoke hP j 1).1 <;>
          cases h2 : η (fisherSpoke hP j 2).1 <;> simp_all
      · rw [hr]; simp only [h12, h10]
        cases h0 : η (fisherSpoke hP j 0).1 <;> cases h1 : η (fisherSpoke hP j 1).1 <;>
          cases h2 : η (fisherSpoke hP j 2).1 <;> simp_all
      · rw [hr]; simp only [h20, h21]
        cases h0 : η (fisherSpoke hP j 0).1 <;> cases h1 : η (fisherSpoke hP j 1).1 <;>
          cases h2 : η (fisherSpoke hP j 2).1 <;> simp_all⟩
  have hbij : Function.Bijective toMatch := by
    constructor
    · rintro ⟨η₁, _⟩ ⟨η₂, _⟩ heq
      apply Subtype.ext; funext e
      have hset : toSet η₁ = toSet η₂ := congrArg Subtype.val heq
      have hiff : η₁ e = false ↔ η₂ e = false := by
        rw [← hmem_spoke η₁ e, ← hmem_spoke η₂ e, hset]
      cases h1' : η₁ e <;> cases h2' : η₂ e <;> simp_all
    · intro M
      let η : Fin G.edges.length → Bool := fun e => decide (spokeEdge e ∉ M.val)
      have hη_spec : ∀ j, fisherEvenAt hP η j ∧
          ∀ r : Fin 3, triEdge j r ∈ M.val ↔
            η (fisherSpoke hP j r).1 = true ∧
              η (fisherSpoke hP j ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩).1 = true := by
        intro j
        have hM_at : ∀ r : Fin 3,
            (if spokeEdge (fisherSpoke hP j r).1 ∈ M.val then 1 else 0) +
            (if triEdge j r ∈ M.val then 1 else 0) +
            (if triEdge j ⟨(r.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ ∈ M.val then 1 else 0) = 1 :=
          fun r => by
            rw [← hCardAt M.val j r]
            apply M.property
            rw [fisherExpandGraph_vertices]
            exact List.mem_map.mpr ⟨3 * j.val + r.val, List.mem_range.mpr (by omega), by omega⟩
        let s0 := decide (spokeEdge (fisherSpoke hP j 0).1 ∈ M.val)
        let s1 := decide (spokeEdge (fisherSpoke hP j 1).1 ∈ M.val)
        let s2 := decide (spokeEdge (fisherSpoke hP j 2).1 ∈ M.val)
        let t0 := decide (triEdge j 0 ∈ M.val)
        let t1 := decide (triEdge j 1 ∈ M.val)
        let t2 := decide (triEdge j 2 ∈ M.val)
        have htri := tri_match_bool s0 s1 s2 t0 t1 t2
          (by simpa [s0, t0, t2] using hM_at 0)
          (by simpa [s1, t1, t0] using hM_at 1)
          (by simpa [s2, t2, t1] using hM_at 2)
        have hnot : ∀ r : Fin 3,
            η (fisherSpoke hP j r).1 = !(decide (spokeEdge (fisherSpoke hP j r).1 ∈ M.val)) :=
          fun r => by simp [η]
        refine ⟨?_, fun r => ?_⟩
        · dsimp only [fisherEvenAt]; rw [hnot 0, hnot 1, hnot 2]; exact htri.1
        · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by fin_cases r <;> simp) with rfl | rfl | rfl
          · have h01 : (⟨((0 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
            rw [h01, show (triEdge j 0 ∈ M.val) ↔ t0 = true by simp [t0], htri.2.1]
            simp [s0, s1, η]
          · have h12 : (⟨((1 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
            rw [h12, show (triEdge j 1 ∈ M.val) ↔ t1 = true by simp [t1], htri.2.2.1]
            simp [s1, s2, η]
          · have h20 : (⟨((2 : Fin 3).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
            rw [h20, show (triEdge j 2 ∈ M.val) ↔ t2 = true by simp [t2], htri.2.2.2]
            simp [s2, s0, η]
      refine ⟨⟨η, fun j => (hη_spec j).1⟩, Subtype.ext ?_⟩
      ext e
      by_cases hlt : e.val < G.edges.length
      · have he_eq : e = spokeEdge ⟨e.val, hlt⟩ := Fin.ext rfl
        rw [he_eq]
        change spokeEdge ⟨e.val, hlt⟩ ∈ toSet η ↔ spokeEdge ⟨e.val, hlt⟩ ∈ M.val
        rw [hmem_spoke]; simp [η]
      · set t := e.val - G.edges.length
        have ht : t < 3 * G.vertices.length := by have := e.isLt; omega
        let j : Fin G.vertices.length := ⟨t / 3, by omega⟩
        let r : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
        have he_eq : e = triEdge j r := Fin.ext (by dsimp [triEdge, j, r]; omega)
        rw [he_eq]
        change triEdge j r ∈ toSet η ↔ triEdge j r ∈ M.val
        rw [hmem_tri, (hη_spec j).2 r]
  rw [← Equiv.sum_comp (Equiv.ofBijective toMatch hbij)]
  refine Finset.sum_congr rfl fun η _ => ?_
  change (∏ e : Fin G.edges.length, if η.val e = false then w else 1) =
    ∏ e ∈ toSet η.val, if e.val < G.edges.length then w else 1
  have hsplit : (∏ e ∈ toSet η.val, if e.val < G.edges.length then w else (1 : ℂ)) =
      ∏ e ∈ (toSet η.val).filter (fun e => e.val < G.edges.length), w := by
    rw [← Finset.prod_filter_mul_prod_filter_not (toSet η.val) (fun e => e.val < G.edges.length)]
    have h1 : (∏ e ∈ (toSet η.val).filter (fun e => e.val < G.edges.length),
        if e.val < G.edges.length then w else (1 : ℂ)) =
        ∏ e ∈ (toSet η.val).filter (fun e => e.val < G.edges.length), w :=
      Finset.prod_congr rfl fun e he => ite_eq_left (Finset.mem_filter.mp he).2
    have h2 : (∏ e ∈ (toSet η.val).filter (fun e => ¬ e.val < G.edges.length),
        if e.val < G.edges.length then w else (1 : ℂ)) = 1 :=
      Finset.prod_eq_one fun e he => ite_eq_right (Finset.mem_filter.mp he).2
    rw [h1, h2, mul_one]
  rw [hsplit]
  have himg : (Finset.univ.filter fun e : Fin G.edges.length => η.val e = false).image spokeEdge =
      (toSet η.val).filter (fun e => e.val < G.edges.length) := by
    ext e
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e₀, h0, rfl⟩
      exact ⟨(hmem_spoke η.val e₀).mpr (Finset.mem_filter.mp h0).2, e₀.isLt⟩
    · rintro ⟨hmem, hlt⟩
      have he : e = spokeEdge ⟨e.val, hlt⟩ := Fin.ext rfl
      rw [he] at hmem
      exact ⟨⟨e.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmem_spoke η.val ⟨e.val, hlt⟩).mp hmem⟩, he.symm⟩
  have hspokeEdge_inj : Function.Injective spokeEdge :=
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin G'.edges.length → ℕ) h)
  rw [← himg, Finset.prod_const, Finset.card_image_of_injective _ hspokeEdge_inj,
    ← Finset.prod_const]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun e : Fin G.edges.length => η.val e = false)]
  have h1 : (∏ e ∈ Finset.univ.filter (fun e : Fin G.edges.length => η.val e = false),
      if η.val e = false then w else (1 : ℂ)) =
      ∏ e ∈ Finset.univ.filter (fun e : Fin G.edges.length => η.val e = false), w :=
    Finset.prod_congr rfl fun e he => ite_eq_left (Finset.mem_filter.mp he).2
  have h2 : (∏ e ∈ Finset.univ.filter (fun e : Fin G.edges.length => ¬ η.val e = false),
      if η.val e = false then w else (1 : ℂ)) = 1 :=
    Finset.prod_eq_one fun e he => ite_eq_right (Finset.mem_filter.mp he).2
  rw [h1, h2, mul_one]

/-- **Hadamard holographic identity**: on any planar 3-regular multigraph `(G, c)` and any
`x ∈ ℂ` with `x ≠ 1`, `hol3Raw x 1 x G` equals an explicit scalar times the weighted sum over all
perfect matchings of `fisherExpandGraph G c` with spoke weight `(x + 1) / (x - 1)` and triangle
edge weight `1`. -/
theorem hol3Raw_diag_eq_matchSum (x : ℂ) (hx1 : x ≠ 1) {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) :
    hol3Raw x 1 x G =
      (1 / 4 : ℂ) ^ G.vertices.length * (2 * (x - 1)) ^ G.edges.length *
        ∑ M : EdgePerfMatch (fisherExpandGraph G c),
          ∏ e ∈ M.val,
            if e.val < G.edges.length then (x + 1) / (x - 1) else (1 : ℂ) := by
  rw [hol3Raw_diag_eq_evenSum x hx1 hP, evenSum_eq_matchSum ((x + 1) / (x - 1)) hP]

end Papers.arxiv_1001_0464
