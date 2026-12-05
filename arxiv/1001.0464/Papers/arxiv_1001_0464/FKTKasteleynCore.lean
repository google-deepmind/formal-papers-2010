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

public import Papers.arxiv_1001_0464.Pfaffian
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Kasteleyn Adjacency Matrix, Edge Matchings, and Pfaffian Expansion

Core combinatorial definitions and Pfaffian expansion for Kasteleyn orientations on loopless
multigraphs (`Cslib.Complexity.Graph.RotationSystem`):

* `agrees`, `dartSign`: dart-orientation agreement and `±1` signs.
* `kasteleynMat`, `isSkewSym_kasteleynMat`: weighted skew-symmetric Kasteleyn adjacency matrix
  (automatically summing over parallel multigraph edges).
* `IsEdgePerfMatch`, `EdgePerfMatch`, `matchDart`, `fpfOfMatch`, `canonOfMatch`, `edgeMatchSign`:
  edge-indexed perfect matchings and their `±1` Pfaffian signs.
* `pfaffian_kasteleynMat_eq_sum_edgePerfMatch`: exact expansion of the Pfaffian of `kasteleynMat`
  over `EdgePerfMatch G` over any commutative ring `K`.
* `faceOrientParity`, `IsKasteleynOrientation`, `SimpleDirectedCycle`: Kasteleyn orientation
  condition and simple directed cycles.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate
open scoped BigOperators Matrix

/-! ### Kasteleyn Orientation and Weighted Skew-Symmetric Matrix -/

/-- A dart `d = (e, b)` agrees with the edge orientation `orient` when `orient e = b`.
Thus `orient e = false` directs edge `e` from `(e, false)` to `(e, true)`, and `orient e = true`
directs it from `(e, true)` to `(e, false)`. -/
@[expose] def agrees {G : Graph} (orient : Fin G.edges.length → Bool) (d : Dart G) : Bool :=
  orient d.1 == d.2

theorem agrees_eq {G : Graph} (orient : Fin G.edges.length → Bool) (d : Dart G) :
    agrees orient d = (orient d.1 == d.2) := rfl

/-- Sign `±1` of a dart under `orient`: `+1` along the oriented direction, `-1` opposite. -/
@[expose] def dartSign {G : Graph} (orient : Fin G.edges.length → Bool) (d : Dart G) : ℤ :=
  if agrees orient d then 1 else -1

theorem dartSign_eq {G : Graph} (orient : Fin G.edges.length → Bool) (d : Dart G) :
    dartSign orient d = if agrees orient d then 1 else -1 := rfl

theorem agrees_reverse {G : Graph} (orient : Fin G.edges.length → Bool) (d : Dart G) :
    agrees orient d.reverse = !agrees orient d := by
  rcases d with ⟨e, b⟩
  cases h : orient e <;> cases b <;> simp [agrees, Dart.reverse, h]

theorem dartSign_reverse {G : Graph} (orient : Fin G.edges.length → Bool) (d : Dart G) :
    dartSign orient d.reverse = -dartSign orient d := by
  simp only [dartSign, agrees_reverse]
  cases agrees orient d <;> decide

/-- Weighted Kasteleyn adjacency matrix of a multigraph `G` with `2 * m` declared vertices,
summing `(dartSign orient d : K) * w d.1` over all darts from `G.vertices[i]` to
`G.vertices[j]`. -/
@[expose] def kasteleynMat {K : Type*} [CommRing K] (G : Graph) {m : ℕ}
    (hEven : G.vertices.length = 2 * m) (orient : Fin G.edges.length → Bool)
    (w : Fin G.edges.length → K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun i j =>
    ∑ d : Dart G,
      if d.vertex = G.vertices[i.val]'(by omega) ∧ d.reverse.vertex = G.vertices[j.val]'(by omega)
      then (dartSign orient d : K) * w d.1 else 0

theorem kasteleynMat_entry {K : Type*} [CommRing K] (G : Graph) {m : ℕ}
    (hEven : G.vertices.length = 2 * m) (orient : Fin G.edges.length → Bool)
    (w : Fin G.edges.length → K) (i j : Fin (2 * m)) :
    kasteleynMat G hEven orient w i j =
      ∑ d : Dart G,
        if d.vertex = G.vertices[i.val]'(by omega) ∧ d.reverse.vertex = G.vertices[j.val]'(by omega)
        then (dartSign orient d : K) * w d.1 else 0 := rfl

/-- The weighted Kasteleyn matrix of any loopless multigraph is skew-symmetric. -/
theorem isSkewSym_kasteleynMat {K : Type*} [CommRing K] {G : Graph} {m : ℕ}
    (hEven : G.vertices.length = 2 * m)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (orient : Fin G.edges.length → Bool) (w : Fin G.edges.length → K) :
    IsSkewSym (kasteleynMat G hEven orient w) := by
  have hNoLoopDart : ∀ d : Dart G, d.vertex ≠ d.reverse.vertex := by
    rintro ⟨e, b⟩
    cases b
    · exact hNoLoop e
    · exact (hNoLoop e).symm
  constructor
  · intro i
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hNoLoopDart d (h1.trans h2.symm)
  · intro i j
    unfold kasteleynMat
    rw [← Equiv.sum_comp (Dart.reversal G), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Dart.reversal, Equiv.coe_fn_mk, Dart.reverse_reverse, dartSign_reverse,
      Int.cast_neg, neg_mul]
    change (if d.reverse.vertex = G.vertices[j.val]'(by omega) ∧
        d.vertex = G.vertices[i.val]'(by omega) then -(↑(dartSign orient d) * w d.1) else 0) =
      -(if d.vertex = G.vertices[i.val]'(by omega) ∧
        d.reverse.vertex = G.vertices[j.val]'(by omega)
        then ↑(dartSign orient d) * w d.1 else 0)
    by_cases h : d.vertex = G.vertices[i.val]'(by omega) ∧
        d.reverse.vertex = G.vertices[j.val]'(by omega)
    · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
    · have h' : ¬ (d.reverse.vertex = G.vertices[j.val]'(by omega) ∧
          d.vertex = G.vertices[i.val]'(by omega)) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      rw [ite_eq_right h', ite_eq_right h, neg_zero]

/-! ### Edge-Indexed Perfect Matchings and Pfaffian Expansion -/

/-- An edge-indexed subset `M` of `G.edges` is a perfect matching when every declared vertex has
exactly one incident dart belonging to `M`. -/
@[expose] def IsEdgePerfMatch (G : Graph) (M : Finset (Fin G.edges.length)) : Prop :=
  ∀ v ∈ G.vertices, (Finset.univ.filter fun d : Dart G => d.1 ∈ M ∧ d.vertex = v).card = 1

instance instDecidableIsEdgePerfMatch (G : Graph) (M : Finset (Fin G.edges.length)) :
    Decidable (IsEdgePerfMatch G M) :=
  inferInstanceAs (Decidable (∀ v ∈ G.vertices,
    (Finset.univ.filter fun d : Dart G => d.1 ∈ M ∧ d.vertex = v).card = 1))

/-- Subtype of edge-indexed perfect matchings of `G`. -/
abbrev EdgePerfMatch (G : Graph) : Type :=
  {M : Finset (Fin G.edges.length) // IsEdgePerfMatch G M}

/-- Position of a declared vertex `v ∈ G.vertices` inside `Fin (2 * m)`. -/
@[expose] def vIdx {G : Graph} {m : ℕ} (hEven : G.vertices.length = 2 * m)
    (v : ℕ) (hv : v ∈ G.vertices) : Fin (2 * m) :=
  ⟨G.vertices.idxOf v, by rw [← hEven]; exact List.idxOf_lt_length_iff.mpr hv⟩

theorem getElem_vIdx {G : Graph} {m : ℕ} (hEven : G.vertices.length = 2 * m)
    (v : ℕ) (hv : v ∈ G.vertices) :
    G.vertices[(vIdx hEven v hv).val]'(by omega) = v :=
  List.getElem_idxOf (by rw [hEven]; exact (vIdx hEven v hv).isLt)

theorem vIdx_getElem {G : Graph} {m : ℕ} (hNodup : G.vertices.Nodup)
    (hEven : G.vertices.length = 2 * m) (i : Fin (2 * m)) :
    vIdx hEven (G.vertices[i.val]'(by omega)) (List.getElem_mem _) = i := by
  ext; exact hNodup.idxOf_getElem i.val (by omega)

theorem vIdx_eq_iff {G : Graph} {m : ℕ} (hNodup : G.vertices.Nodup)
    (hEven : G.vertices.length = 2 * m) {v : ℕ} (hv : v ∈ G.vertices) (i : Fin (2 * m)) :
    vIdx hEven v hv = i ↔ v = G.vertices[i.val]'(by omega) := by
  constructor
  · intro h; rw [← h, getElem_vIdx]
  · intro h; subst h; exact vIdx_getElem hNodup hEven i

private theorem invOfPerm_apply_evenIdx {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (k : Fin m) :
    invOfPerm π (π (evenIdx k)) = π (oddIdx k) := by
  change π (pairSwap m (π.symm (π (evenIdx k)))) = π (oddIdx k)
  rw [Equiv.symm_apply_apply, pairSwap_evenIdx]

/-- The unique dart in `M` incident to vertex `G.vertices[i]`. -/
noncomputable def matchDart {G : Graph} {m : ℕ} (hEven : G.vertices.length = 2 * m)
    (M : EdgePerfMatch G) (i : Fin (2 * m)) : Dart G :=
  (Finset.card_eq_one.mp (M.property (G.vertices[i.val]'(by omega)) (List.getElem_mem _))).choose

theorem matchDart_spec {G : Graph} {m : ℕ} (hEven : G.vertices.length = 2 * m)
    (M : EdgePerfMatch G) (i : Fin (2 * m)) :
    (matchDart hEven M i).1 ∈ M.val ∧
      (matchDart hEven M i).vertex = G.vertices[i.val]'(by omega) ∧
      ∀ d : Dart G, d.1 ∈ M.val → d.vertex = G.vertices[i.val]'(by omega) →
        d = matchDart hEven M i := by
  have h := (Finset.card_eq_one.mp
    (M.property (G.vertices[i.val]'(by omega)) (List.getElem_mem _))).choose_spec
  have hmem : matchDart hEven M i ∈
      Finset.univ.filter (fun d : Dart G =>
        d.1 ∈ M.val ∧ d.vertex = G.vertices[i.val]'(by omega)) := by
    rw [h]; exact Finset.mem_singleton_self _
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
  refine ⟨h1, h2, fun d hd1 hd2 => ?_⟩
  have hdm : d ∈ Finset.univ.filter
      (fun d : Dart G => d.1 ∈ M.val ∧ d.vertex = G.vertices[i.val]'(by omega)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩
  rw [h] at hdm
  exact Finset.mem_singleton.mp hdm

/-- Fixed-point-free involution on `Fin (2 * m)` induced by an edge perfect matching `M`. -/
noncomputable def fpfOfMatch {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (M : EdgePerfMatch G) : FPFInv m :=
  let partner (i : Fin (2 * m)) : Fin (2 * m) :=
    vIdx hEven (matchDart hEven M i).reverse.vertex (vertex_mem hDecl _)
  have hrev : ∀ i, matchDart hEven M (partner i) = (matchDart hEven M i).reverse := fun i => by
    have hsp := matchDart_spec hEven M (partner i)
    have hmi := matchDart_spec hEven M i
    exact (hsp.2.2 (matchDart hEven M i).reverse hmi.1 (getElem_vIdx hEven _ _).symm).symm
  have hinv : ∀ i, partner (partner i) = i := fun i => by
    dsimp only [partner]
    rw [hrev i, Dart.reverse_reverse]
    exact (vIdx_eq_iff hNodup hEven _ i).mpr (matchDart_spec hEven M i).2.1
  let τ : Equiv.Perm (Fin (2 * m)) := ⟨partner, partner, hinv, hinv⟩
  ⟨τ, Equiv.ext hinv, fun i h => by
    have h1 := (vIdx_eq_iff hNodup hEven (vertex_mem hDecl (matchDart hEven M i).reverse) i).mp h
    have h2 := (matchDart_spec hEven M i).2.1
    have hnl : ∀ d : Dart G, d.reverse.vertex ≠ d.vertex := by
      rintro ⟨e, b⟩; cases b
      · exact (hNoLoop e).symm
      · exact hNoLoop e
    exact hnl (matchDart hEven M i) (h1.trans h2.symm)⟩

theorem getElem_fpfOfMatch {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (M : EdgePerfMatch G) (i : Fin (2 * m)) :
    G.vertices[((fpfOfMatch hNodup hDecl hNoLoop hEven M).val i).val]'(by omega) =
      (matchDart hEven M i).reverse.vertex :=
  getElem_vIdx hEven _ (vertex_mem hDecl _)

/-- Canonical matching permutation corresponding to `M : EdgePerfMatch G`. -/
noncomputable def canonOfMatch {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (M : EdgePerfMatch G) : CanonMatch m :=
  (canonMatchEquivFPF m).symm (fpfOfMatch hNodup hDecl hNoLoop hEven M)

theorem invOfPerm_canonOfMatch {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (M : EdgePerfMatch G) :
    invOfPerm (canonOfMatch hNodup hDecl hNoLoop hEven M).val =
      (fpfOfMatch hNodup hDecl hNoLoop hEven M).val :=
  congrArg Subtype.val
    ((canonMatchEquivFPF m).apply_symm_apply (fpfOfMatch hNodup hDecl hNoLoop hEven M))

/-- Pfaffian sign (`∈ {±1}`) of an edge perfect matching `M` under orientation `orient`. -/
noncomputable def edgeMatchSign {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (orient : Fin G.edges.length → Bool)
    (M : EdgePerfMatch G) : ℤ :=
  matchTerm (kasteleynMat G hEven orient (fun e => if e ∈ M.val then (1 : ℤ) else 0))
    (canonOfMatch hNodup hDecl hNoLoop hEven M).val

/-- Any pairing permutation `π` with `invOfPerm π = fpfOfMatch M` evaluates `edgeMatchSign M`. -/
theorem edgeMatchSign_eq_of_perm {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (orient : Fin G.edges.length → Bool)
    (M : EdgePerfMatch G) (π : Equiv.Perm (Fin (2 * m)))
    (hπ : invOfPerm π = (fpfOfMatch hNodup hDecl hNoLoop hEven M).val) :
    edgeMatchSign hNodup hDecl hNoLoop hEven orient M =
      (Equiv.Perm.sign π : ℤ) *
        ∏ k : Fin m, dartSign orient (matchDart hEven M (π (evenIdx k))) := by
  let A_M := kasteleynMat G hEven orient (fun e => if e ∈ M.val then (1 : ℤ) else 0)
  have hskew : IsSkewSym A_M := isSkewSym_kasteleynMat hEven hNoLoop orient _
  have hinv : invOfPerm (canonOfMatch hNodup hDecl hNoLoop hEven M).val = invOfPerm π :=
    (invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M).trans hπ.symm
  rw [edgeMatchSign, matchTerm_eq_of_invOfPerm_eq hskew hinv, matchTerm_eq_sign_mul_prod]
  simp only [Int.cast_id]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  let d₀ := matchDart hEven M (π (evenIdx k))
  have hd₀ := matchDart_spec hEven M (π (evenIdx k))
  have hpartner : (fpfOfMatch hNodup hDecl hNoLoop hEven M).val (π (evenIdx k)) = π (oddIdx k) := by
    rw [← hπ]; exact invOfPerm_apply_evenIdx π k
  have hd₀_rev : d₀.reverse.vertex = G.vertices[(π (oddIdx k)).val]'(by omega) :=
    (vIdx_eq_iff hNodup hEven (vertex_mem hDecl d₀.reverse) _).mp hpartner
  unfold A_M kasteleynMat
  rw [Finset.sum_eq_single d₀]
  · simp [d₀, hd₀.1, hd₀.2.1, hd₀_rev]
  · intro d _ hne
    by_cases hcond : d.vertex = G.vertices[(π (evenIdx k)).val]'(by omega) ∧
        d.reverse.vertex = G.vertices[(π (oddIdx k)).val]'(by omega)
    · rw [ite_eq_left hcond]
      by_cases hmem : d.1 ∈ M.val
      · exact absurd (hd₀.2.2 d hmem hcond.1) hne
      · simp [hmem]
    · rw [ite_eq_right hcond]
  · intro h; exact absurd (Finset.mem_univ d₀) h

theorem edgeMatchSign_sq {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (orient : Fin G.edges.length → Bool)
    (M : EdgePerfMatch G) :
    edgeMatchSign hNodup hDecl hNoLoop hEven orient M *
      edgeMatchSign hNodup hDecl hNoLoop hEven orient M = 1 := by
  let c := canonOfMatch hNodup hDecl hNoLoop hEven M
  rw [edgeMatchSign_eq_of_perm hNodup hDecl hNoLoop hEven orient M c.val
    (invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M)]
  have h1 : (Equiv.Perm.sign c.val : ℤ) * (Equiv.Perm.sign c.val : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign c.val) with h | h <;> simp [h]
  have h2 : (∏ k : Fin m, dartSign orient (matchDart hEven M (c.val (evenIdx k)))) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun k _ => ?_
    unfold dartSign; cases agrees orient _ <;> decide
  calc _ = ((Equiv.Perm.sign c.val : ℤ) * (Equiv.Perm.sign c.val : ℤ)) *
        (∏ k : Fin m, dartSign orient (matchDart hEven M (c.val (evenIdx k)))) ^ 2 := by ring
    _ = 1 := by rw [h1, h2, mul_one]

/-- **Pfaffian expansion over edge-indexed perfect matchings** (valid for loopless multigraphs
with parallel edges over any commutative ring `K`). -/
theorem pfaffian_kasteleynMat_eq_sum_edgePerfMatch {K : Type*} [CommRing K] {G : Graph} {m : ℕ}
    (hNodup : G.vertices.Nodup) (hDecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hNoLoop : ∀ e : Fin G.edges.length,
      Dart.vertex (G := G) (e, false) ≠ Dart.vertex (G := G) (e, true))
    (hEven : G.vertices.length = 2 * m) (orient : Fin G.edges.length → Bool)
    (w : Fin G.edges.length → K) :
    pfaffian (kasteleynMat G hEven orient w) =
      ∑ M : EdgePerfMatch G,
        (edgeMatchSign hNodup hDecl hNoLoop hEven orient M : K) * ∏ e ∈ M.val, w e := by
  classical
  rw [pfaffian_eq_sum_canonMatch]
  let D (c : CanonMatch m) (k : Fin m) : Finset (Dart G) :=
    Finset.univ.filter fun d : Dart G =>
      d.vertex = G.vertices[(c.val (evenIdx k)).val]'(by omega) ∧
        d.reverse.vertex = G.vertices[(c.val (oddIdx k)).val]'(by omega)
  let PairT := Σ c : CanonMatch m, ∀ k : Fin m, ↥(D c k)
  have hLHS : (∑ c : CanonMatch m, matchTerm (kasteleynMat G hEven orient w) c.val) =
      ∑ q : PairT,
        ((Equiv.Perm.sign q.1.val : ℤ) : K) *
          ∏ k : Fin m, (dartSign orient (q.2 k).val : K) * w (q.2 k).val.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [matchTerm_eq_sign_mul_prod]
    have hprod : (∏ k : Fin m, kasteleynMat G hEven orient w (c.val (evenIdx k))
        (c.val (oddIdx k))) =
        ∑ f : (k : Fin m) → ↥(D c k),
          ∏ k : Fin m, (dartSign orient (f k).val : K) * w (f k).val.1 := by
      have hterm : ∀ k : Fin m,
          kasteleynMat G hEven orient w (c.val (evenIdx k)) (c.val (oddIdx k)) =
            ∑ d : ↥(D c k), (dartSign orient d.val : K) * w d.val.1 := fun k => by
        unfold kasteleynMat
        rw [← Finset.sum_filter, ← Finset.sum_coe_sort (D c k)]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
    rw [hprod, Finset.mul_sum]
  rw [hLHS]
  -- Bijection `φ : EdgePerfMatch G ≃ PairT`
  let toPair (M : EdgePerfMatch G) : PairT :=
    let c := canonOfMatch hNodup hDecl hNoLoop hEven M
    ⟨c, fun k => ⟨matchDart hEven M (c.val (evenIdx k)), by
      have hsp := matchDart_spec hEven M (c.val (evenIdx k))
      have hinv := invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M
      have hp : (fpfOfMatch hNodup hDecl hNoLoop hEven M).val (c.val (evenIdx k)) =
          c.val (oddIdx k) := by
        rw [← hinv]; exact invOfPerm_apply_evenIdx c.val k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2.1,
        (vIdx_eq_iff hNodup hEven (vertex_mem hDecl _) _).mp hp⟩⟩⟩
  let ofPair (q : PairT) : EdgePerfMatch G :=
    ⟨Finset.univ.image (fun k : Fin m => (q.2 k).val.1), by
      intro v hv
      let i := vIdx hEven v hv
      have hi : G.vertices[i.val]'(by omega) = v := getElem_vIdx hEven v hv
      let j := q.1.val⁻¹ i
      let k : Fin m := ⟨j.val / 2, by omega⟩
      have hcj : q.1.val j = i := by
        change (q.1.val * q.1.val⁻¹) i = i; rw [mul_inv_cancel]; rfl
      have hk_dart : ∀ d : Dart G, d.1 ∈ Finset.univ.image (fun k' : Fin m => (q.2 k').val.1) →
          d.vertex = v →
          d = if j.val % 2 = 0 then (q.2 k).val else (q.2 k).val.reverse := by
        intro d hd hdv
        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hd
        have hqk' := (Finset.mem_filter.mp (q.2 k').property).2
        have hcases : d = (q.2 k').val ∨ d = (q.2 k').val.reverse := by
          rcases d with ⟨e, b⟩; rcases hq : (q.2 k').val with ⟨e', b'⟩
          have he : e' = e := by simpa [hq] using hk'
          subst he; cases b <;> cases b' <;> simp [Dart.reverse]
        rcases hcases with rfl | rfl
        · have heq_i : q.1.val (evenIdx k') = i := by
            have := hqk'.1.symm.trans hdv
            rw [← hi] at this
            exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp this)
          have hj_eq : j = evenIdx k' := q.1.val.injective (hcj.trans heq_i.symm)
          have hmod : j.val % 2 = 0 := by simp [hj_eq]
          have hkeq : k = k' := Fin.ext (by simp [k, hj_eq])
          rw [ite_eq_left hmod, hkeq]
        · have heq_i : q.1.val (oddIdx k') = i := by
            have := hqk'.2.symm.trans hdv
            rw [← hi] at this
            exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp this)
          have hj_eq : j = oddIdx k' := q.1.val.injective (hcj.trans heq_i.symm)
          have hmod : ¬ (j.val % 2 = 0) := by simp [hj_eq]
          have hkeq : k = k' := Fin.ext (by simp [k, hj_eq]; omega)
          rw [ite_eq_right hmod, hkeq]
      refine Finset.card_eq_one.mpr
        ⟨if j.val % 2 = 0 then (q.2 k).val else (q.2 k).val.reverse, ?_⟩
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hd1, hd2⟩; exact hk_dart d hd1 hd2
      · rintro rfl
        have hqk := (Finset.mem_filter.mp (q.2 k).property).2
        by_cases hmod : j.val % 2 = 0
        · rw [ite_eq_left hmod]
          refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
          have hj_eq : evenIdx k = j := Fin.ext (by simp [k]; omega)
          rw [hqk.1]; simp only [hj_eq, hcj, hi]
        · rw [ite_eq_right hmod]
          refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
          have hj_eq : oddIdx k = j := Fin.ext (by simp [k]; omega)
          rw [hqk.2]; simp only [hj_eq, hcj, hi]⟩
  have hbij : Function.Bijective toPair := by
    refine ⟨?_, ?_⟩
    · intro M₁ M₂ heq
      have hleft : ∀ M : EdgePerfMatch G, ofPair (toPair M) = M := fun M => by
        apply Subtype.ext; ext e
        simp only [ofPair, toPair, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact (matchDart_spec hEven M _).1
        · intro he
          let i := vIdx hEven (Dart.vertex (G := G) (e, false)) (vertex_mem hDecl _)
          let c := canonOfMatch hNodup hDecl hNoLoop hEven M
          let j := c.val⁻¹ i
          let k : Fin m := ⟨j.val / 2, by omega⟩
          have hcj : c.val j = i := by
            change (c.val * c.val⁻¹) i = i; rw [mul_inv_cancel]; rfl
          have hd_i : matchDart hEven M i = (e, false) :=
            ((matchDart_spec hEven M i).2.2 (e, false) he (getElem_vIdx hEven _ _).symm).symm
          refine ⟨k, ?_⟩
          by_cases hmod : j.val % 2 = 0
          · have hjk : evenIdx k = j := Fin.ext (by simp [k]; omega)
            rw [hjk, hcj, hd_i]
          · have hjk : oddIdx k = j := Fin.ext (by simp [k]; omega)
            have hinv := invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M
            have hp : (fpfOfMatch hNodup hDecl hNoLoop hEven M).val (c.val (evenIdx k)) = i := by
              rw [← hinv, invOfPerm_apply_evenIdx, hjk, hcj]
            have hsp := matchDart_spec hEven M (c.val (evenIdx k))
            have hrev_v : (matchDart hEven M (c.val (evenIdx k))).reverse.vertex =
                G.vertices[i.val]'(by omega) :=
              (vIdx_eq_iff hNodup hEven (vertex_mem hDecl _) _).mp hp
            have heq_d := (matchDart_spec hEven M i).2.2
              (matchDart hEven M (c.val (evenIdx k))).reverse hsp.1 hrev_v
            rw [hd_i] at heq_d
            exact congrArg Prod.fst heq_d
      rw [← hleft M₁, ← hleft M₂, heq]
    · intro q
      refine ⟨ofPair q, ?_⟩
      have hfpf : (fpfOfMatch hNodup hDecl hNoLoop hEven (ofPair q)).val = invOfPerm q.1.val := by
        ext i
        let j := q.1.val⁻¹ i
        let k : Fin m := ⟨j.val / 2, by omega⟩
        have hcj : q.1.val j = i := by
          change (q.1.val * q.1.val⁻¹) i = i; rw [mul_inv_cancel]; rfl
        have hqk := (Finset.mem_filter.mp (q.2 k).property).2
        have hmem_k : (q.2 k).val.1 ∈ (ofPair q).val :=
          Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        change (vIdx hEven (matchDart hEven (ofPair q) i).reverse.vertex (vertex_mem hDecl _)).val =
          (q.1.val (pairSwap m j)).val
        by_cases hmod : j.val % 2 = 0
        · have hjk : j = evenIdx k := Fin.ext (by simp [k]; omega)
          have hmd : matchDart hEven (ofPair q) i = (q.2 k).val :=
            ((matchDart_spec hEven (ofPair q) i).2.2 (q.2 k).val hmem_k
              (by rw [hqk.1]; simp only [← hjk, hcj])).symm
          rw [hmd, hjk, pairSwap_evenIdx]
          exact congrArg Fin.val ((vIdx_eq_iff hNodup hEven (vertex_mem hDecl _) _).mpr hqk.2)
        · have hjk : j = oddIdx k := Fin.ext (by simp [k]; omega)
          have hmd : matchDart hEven (ofPair q) i = (q.2 k).val.reverse :=
            ((matchDart_spec hEven (ofPair q) i).2.2 (q.2 k).val.reverse hmem_k
              (by rw [hqk.2]; simp only [← hjk, hcj])).symm
          rw [hmd, Dart.reverse_reverse, hjk, pairSwap_oddIdx]
          exact congrArg Fin.val ((vIdx_eq_iff hNodup hEven (vertex_mem hDecl _) _).mpr hqk.1)
      have hc : canonOfMatch hNodup hDecl hNoLoop hEven (ofPair q) = q.1 := by
        apply (canonMatchEquivFPF m).injective
        apply Subtype.ext
        exact (invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven (ofPair q)).trans hfpf
      have hheq : ∀ (c₁ c₂ : CanonMatch m) (h : c₁ = c₂)
          (f₁ : ∀ k : Fin m, ↥(D c₁ k)) (f₂ : ∀ k : Fin m, ↥(D c₂ k)),
          (∀ k : Fin m, (f₁ k).val = (f₂ k).val) → HEq f₁ f₂ := by
        rintro c _ rfl f₁ f₂ hf
        exact heq_of_eq (funext fun k => Subtype.ext (hf k))
      refine Sigma.ext hc (hheq _ _ hc _ _ fun k => ?_)
      change matchDart hEven (ofPair q)
        ((canonOfMatch hNodup hDecl hNoLoop hEven (ofPair q)).val (evenIdx k)) = (q.2 k).val
      rw [hc]
      have hqk := (Finset.mem_filter.mp (q.2 k).property).2
      have hmem_k : (q.2 k).val.1 ∈ (ofPair q).val :=
        Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      exact ((matchDart_spec hEven (ofPair q) (q.1.val (evenIdx k))).2.2
        (q.2 k).val hmem_k hqk.1).symm
  let φ : EdgePerfMatch G ≃ PairT := Equiv.ofBijective toPair hbij
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun M _ => ?_
  change ((Equiv.Perm.sign (canonOfMatch hNodup hDecl hNoLoop hEven M).val : ℤ) : K) *
      ∏ k : Fin m, (dartSign orient
        (matchDart hEven M ((canonOfMatch hNodup hDecl hNoLoop hEven M).val (evenIdx k))) : K) *
        w (matchDart hEven M ((canonOfMatch hNodup hDecl hNoLoop hEven M).val (evenIdx k))).1 =
    (edgeMatchSign hNodup hDecl hNoLoop hEven orient M : K) * ∏ e ∈ M.val, w e
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  · rw [edgeMatchSign_eq_of_perm hNodup hDecl hNoLoop hEven orient M _
      (invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M), Int.cast_mul, Int.cast_prod]
  · let eFun : Fin m → Fin G.edges.length := fun k =>
      (matchDart hEven M ((canonOfMatch hNodup hDecl hNoLoop hEven M).val (evenIdx k))).1
    have hinj : Function.Injective eFun := fun k₁ k₂ heq => by
      let c := canonOfMatch hNodup hDecl hNoLoop hEven M
      let d₁ := matchDart hEven M (c.val (evenIdx k₁))
      let d₂ := matchDart hEven M (c.val (evenIdx k₂))
      have hd₁ := matchDart_spec hEven M (c.val (evenIdx k₁))
      have hd₂ := matchDart_spec hEven M (c.val (evenIdx k₂))
      have hcases : d₁ = d₂ ∨ d₁ = d₂.reverse := by
        rcases h1 : d₁ with ⟨e₁, b₁⟩; rcases h2 : d₂ with ⟨e₂, b₂⟩
        have he : e₁ = e₂ := by simpa [eFun, d₁, d₂, c, h1, h2] using heq
        subst he; cases b₁ <;> cases b₂ <;> simp [Dart.reverse]
      rcases hcases with h | h
      · have hv := hd₁.2.1.symm.trans ((congrArg Dart.vertex h).trans hd₂.2.1)
        have hi : c.val (evenIdx k₁) = c.val (evenIdx k₂) :=
          Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hv)
        exact evenIdx_inj (c.val.injective hi)
      · have hinv := invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M
        have hp : (fpfOfMatch hNodup hDecl hNoLoop hEven M).val (c.val (evenIdx k₂)) =
            c.val (oddIdx k₂) := by
          rw [← hinv]; exact invOfPerm_apply_evenIdx c.val k₂
        have hv2 : d₂.reverse.vertex = G.vertices[(c.val (oddIdx k₂)).val]'(by omega) :=
          (vIdx_eq_iff hNodup hEven (vertex_mem hDecl _) _).mp hp
        have hv := hd₁.2.1.symm.trans ((congrArg Dart.vertex h).trans hv2)
        have hi : c.val (evenIdx k₁) = c.val (oddIdx k₂) :=
          Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hv)
        exact absurd (c.val.injective hi) (evenIdx_ne_oddIdx k₁ k₂)
    have himg : Finset.univ.image eFun = M.val := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact (matchDart_spec hEven M _).1
      · intro he
        let i := vIdx hEven (Dart.vertex (G := G) (e, false)) (vertex_mem hDecl _)
        let c := canonOfMatch hNodup hDecl hNoLoop hEven M
        let j := c.val⁻¹ i
        let k : Fin m := ⟨j.val / 2, by omega⟩
        have hcj : c.val j = i := by
          change (c.val * c.val⁻¹) i = i; rw [mul_inv_cancel]; rfl
        have hd_i : matchDart hEven M i = (e, false) :=
          ((matchDart_spec hEven M i).2.2 (e, false) he (getElem_vIdx hEven _ _).symm).symm
        refine ⟨k, ?_⟩
        by_cases hmod : j.val % 2 = 0
        · have hjk : evenIdx k = j := Fin.ext (by simp [k]; omega)
          dsimp only [eFun]; rw [hjk, hcj, hd_i]
        · have hjk : oddIdx k = j := Fin.ext (by simp [k]; omega)
          have hinv := invOfPerm_canonOfMatch hNodup hDecl hNoLoop hEven M
          have hp : (fpfOfMatch hNodup hDecl hNoLoop hEven M).val (c.val (evenIdx k)) = i := by
            rw [← hinv, invOfPerm_apply_evenIdx, hjk, hcj]
          have hsp := matchDart_spec hEven M (c.val (evenIdx k))
          have hrev_v : (matchDart hEven M (c.val (evenIdx k))).reverse.vertex =
              G.vertices[i.val]'(by omega) :=
            (vIdx_eq_iff hNodup hEven (vertex_mem hDecl _) _).mp hp
          have heq_d := (matchDart_spec hEven M i).2.2
            (matchDart hEven M (c.val (evenIdx k))).reverse hsp.1 hrev_v
          rw [hd_i] at heq_d
          exact congrArg Prod.fst heq_d
    rw [← himg, Finset.prod_image (fun x _ y _ h => hinj h)]

/-! ### Kasteleyn Orientation Predicate and Simple Directed Cycles -/

/-- Clockwise orientation parity of a face `f` of `r`: `true` (odd) iff an odd number of darts
along the face boundary agree with `orient`. -/
@[expose] noncomputable def faceOrientParity {G : Graph} (r : RotationSystem G)
    (orient : Fin G.edges.length → Bool) (f : r.Face) : Bool :=
  let _ := Classical.decEq r.Face
  decide ((Finset.univ.filter fun d : Dart G =>
    (Quotient.mk _ d : r.Face) = f ∧ agrees orient d = true).card % 2 = 1)

theorem faceOrientParity_eq_decide {G : Graph} (r : RotationSystem G)
    (orient : Fin G.edges.length → Bool) (f : r.Face) [DecidableEq r.Face] :
    faceOrientParity r orient f =
      decide ((Finset.univ.filter fun d : Dart G =>
        (Quotient.mk _ d : r.Face) = f ∧ agrees orient d = true).card % 2 = 1) := by
  unfold faceOrientParity
  exact congrArg (fun n => decide (n % 2 = 1))
    (congrArg Finset.card (by ext d; simp))

/-- `orient` is a **Kasteleyn orientation** for `r` if within every connected component at most
one face has even (`false`) clockwise orientation parity. -/
@[expose] def IsKasteleynOrientation {G : Graph} (r : RotationSystem G)
    (orient : Fin G.edges.length → Bool) : Prop :=
  ∀ d₁ d₂ : Dart G,
    SameComponent G d₁.vertex d₂.vertex →
    faceOrientParity r orient (Quotient.mk _ d₁) = false →
    faceOrientParity r orient (Quotient.mk _ d₂) = false →
    r.faceNext.SameCycle d₁ d₂

/-- A simple directed cycle of `L ≥ 2` darts in `G`: pairwise distinct starting vertices,
pairwise distinct underlying edge indices, and consecutive incidence
`d_t.reverse.vertex = d_{t+1}.vertex`. -/
structure SimpleDirectedCycle (G : Graph) (L : ℕ) where
  hL : 2 ≤ L
  /-- The sequence of `L` darts traversing the directed cycle in order. -/
  dart : Fin L → Dart G
  v_inj : Function.Injective (fun t => (dart t).vertex)
  e_inj : Function.Injective (fun t => (dart t).1)
  step : ∀ t : Fin L,
    (dart t).reverse.vertex = (dart ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩).vertex

end Papers.arxiv_1001_0464
