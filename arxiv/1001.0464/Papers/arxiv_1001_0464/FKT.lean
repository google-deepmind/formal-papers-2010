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

public import Papers.arxiv_1001_0464.BSS
public import Papers.arxiv_1001_0464.HolantDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1001_0464.BSSAlgo
import Papers.arxiv_1001_0464.FKTExpand
import Papers.arxiv_1001_0464.FKTHadamard
import Papers.arxiv_1001_0464.FKTKasteleyn
import Papers.arxiv_1001_0464.FKTOrient
import Papers.arxiv_1001_0464.FKTPfaffian

/-!
# FKT Polynomial-Time Algorithm for Diagonal Planar 3-Regular Holant (`Hol_Pl(x, x)`)

Assembles the full Fisher–Kasteleyn–Temperley (FKT) polynomial-time BSS algorithm over `ℂ` on
planar 3-regular multigraphs:

1. **Inversion parity (`invParityList`) & reference sign (`fisherRefSignBool`)**: computes the
   exact `±1` sign `edgeMatchSign ... orient (fisherAllSpokes hP)` on the canonical all-spokes
   perfect matching in `O(|E|²)` deterministic polynomial time without any square roots.
2. **Straight-line program compiler (`compileFKT`)**: runs Fisher's triangle expansion
   (`fisherExpandGraph`, `fisherExpandCert`), constructs a dual spanning-forest Kasteleyn
   orientation (`kasteleynOrient`), emits an SLP initializing `(1/4)^|V| * (2*(x-1))^|E|` and the
   `(2|E|) × (2|E|)` weighted Kasteleyn matrix `kasteleynMat`, and feeds the result to
   `BSSPolyTime.of_slp_pfaffian`.
3. **Main result (`hol3Plane_diag_polyTime`)**: for every `x ∈ ℂ` with `x ≠ 1`,
   `BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane x x)`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Inversion Parity and Zero-Square-Root Reference Sign -/

/-- Inversion parity of a list `L` (`true` iff the number of pairs `i < j` with `L[j] < L[i]` is
odd). -/
private def invParityList (L : List ℕ) : Bool :=
  let n := L.length
  (List.range n).foldl (fun acc i =>
    (List.range n).foldl (fun acc' j =>
      if i < j ∧ L.getD j 0 < L.getD i 0 then !acc' else acc') acc) false

private theorem invParityList_eq_sign {N : ℕ} (π : Equiv.Perm (Fin N)) (L : List ℕ)
    (hlen : L.length = N) (hL : ∀ i : Fin N, L.getD i.val 0 = (π i).val) :
    (if invParityList L then (-1 : ℤ) else 1) = (Equiv.Perm.sign π : ℤ) := by
  have hfold_inner : ∀ (i : ℕ) (k : ℕ) (hk : k ≤ N) (init : Bool),
      (if (List.range k).foldl (fun acc j =>
          if i < j ∧ L.getD j 0 < L.getD i 0 then !acc else acc) init then (-1 : ℤ) else 1) =
        (if init then (-1 : ℤ) else 1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
            if i < j.val ∧ L.getD j.val 0 < L.getD i 0 then (-1 : ℤ) else 1 := by
    intro i k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
        intro hk init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let jK : Fin N := ⟨k, by omega⟩
        have hS : (Finset.univ.filter fun j : Fin N => j.val < k + 1) =
            insert jK (Finset.univ.filter fun j : Fin N => j.val < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jK]
          omega
        have hnot : jK ∉ Finset.univ.filter (fun j : Fin N => j.val < k) := by simp [jK]
        rw [hS, Finset.prod_insert hnot]
        have hih := ih (by omega) init
        set acc0 := (List.range k).foldl (fun acc j =>
          if i < j ∧ L.getD j 0 < L.getD i 0 then !acc else acc) init
        by_cases hc : i < k ∧ L.getD k 0 < L.getD i 0
        · have hc' : i < jK.val ∧ L.getD jK.val 0 < L.getD i 0 := hc
          rw [ite_eq_left hc, ite_eq_left hc']
          have hneg : (if !acc0 then (-1 : ℤ) else 1) = -(if acc0 then (-1 : ℤ) else 1) := by
            cases acc0 <;> decide
          rw [hneg, hih]; ring
        · have hc' : ¬ (i < jK.val ∧ L.getD jK.val 0 < L.getD i 0) := hc
          rw [ite_eq_right hc, ite_eq_right hc', one_mul, hih]
  have hfold_outer : ∀ (k : ℕ) (hk : k ≤ N) (init : Bool),
      (if (List.range k).foldl (fun acc i =>
          (List.range N).foldl (fun acc' j =>
            if i < j ∧ L.getD j 0 < L.getD i 0 then !acc' else acc') acc) init
        then (-1 : ℤ) else 1) =
        (if init then (-1 : ℤ) else 1) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k),
            ∏ j : Fin N,
              if i.val < j.val ∧ L.getD j.val 0 < L.getD i.val 0 then (-1 : ℤ) else 1 := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
        intro hk init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let iK : Fin N := ⟨k, by omega⟩
        have hS : (Finset.univ.filter fun i : Fin N => i.val < k + 1) =
            insert iK (Finset.univ.filter fun i : Fin N => i.val < k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, iK]
          omega
        have hnot : iK ∉ Finset.univ.filter (fun i : Fin N => i.val < k) := by simp [iK]
        rw [hS, Finset.prod_insert hnot, hfold_inner k N le_rfl, ih (by omega) init]
        have huniv : (Finset.univ.filter fun j : Fin N => j.val < N) = Finset.univ := by
          ext j; simp
        rw [huniv]; ring
  have hmain := hfold_outer N le_rfl false
  have huniv : (Finset.univ.filter fun i : Fin N => i.val < N) = Finset.univ := by
    ext i; simp
  rw [huniv] at hmain
  unfold invParityList
  rw [hlen, hmain]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi π, ← Units.coeHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  simp only [Units.coeHom_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => i < j)]
  have hnot_prod : (∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬ i < j),
      if i.val < j.val ∧ L.getD j.val 0 < L.getD i.val 0 then (-1 : ℤ) else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hnj : ¬ i.val < j.val := (Finset.mem_filter.mp hj).2
    simp [hnj]
  rw [hnot_prod, mul_one]
  have hioi : Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i := by
    ext j; simp
  rw [hioi]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hijv : i.val < j.val := hij
  have hne : π i ≠ π j := fun h => ne_of_lt hij (π.injective h)
  rw [hL i, hL j]
  by_cases hlt : π i < π j
  · have hnl : ¬ (π j).val < (π i).val := Nat.not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnl]
  · have hgt : (π j).val < (π i).val := by
      have hle : π j ≤ π i := not_lt.mp hlt
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h).symm)
    simp [hlt, hijv, hgt]

private theorem computableInPolyTime_invParityList :
    ComputableInPolyTime invParityList (encList encNat) encBool := by
  let encL := encList encNat
  have hN : ComputableInPolyTime (fun L : List ℕ => L.length) encL encUnary :=
    ComputableInPolyTime.length encNat
  have hInner : ComputableInPolyTime
      (fun q : (List ℕ × Bool) × ℕ =>
        (List.range q.1.1.length).foldl (fun acc' j =>
          if q.2 < j ∧ q.1.1.getD j 0 < q.1.1.getD q.2 0 then !acc' else acc') q.1.2)
      (encPair (encPair encL encBool) encUnary) encBool := by
    let encQ := encPair (encPair encL encBool) encUnary
    have hL : ComputableInPolyTime (fun q : (List ℕ × Bool) × ℕ => q.1.1) encQ encL :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hInit : ComputableInPolyTime (fun q : (List ℕ × Bool) × ℕ => q.1.2) encQ encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hI : ComputableInPolyTime (fun q : (List ℕ × Bool) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    let encS := encPair (encPair encQ encBool) encUnary
    have hStep : ComputableInPolyTime
        (fun r : (((List ℕ × Bool) × ℕ) × Bool) × ℕ =>
          if r.1.1.2 < r.2 ∧ r.1.1.1.1.getD r.2 0 < r.1.1.1.1.getD r.1.1.2 0 then !r.1.2
          else r.1.2)
        encS encBool := by
      have hQ : ComputableInPolyTime (fun r : (((List ℕ × Bool) × ℕ) × Bool) × ℕ => r.1.1)
          encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hAcc : ComputableInPolyTime (fun r : (((List ℕ × Bool) × ℕ) × Bool) × ℕ => r.1.2)
          encS encBool := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hJ : ComputableInPolyTime (fun r : (((List ℕ × Bool) × ℕ) × Bool) × ℕ => r.2)
          encS encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hLI := listGetD_binary_encList (0 : ℕ) (hL.comp hQ) (hI.comp hQ)
      have hLJ := listGetD_binary_encList (0 : ℕ) (hL.comp hQ) hJ
      have hc1 := ComputableInPolyTime.binary_lt' (hI.comp hQ) hJ
      have hc2 := ComputableInPolyTime.binary_lt' hLJ hLI
      have hcond := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
      convert ComputableInPolyTime.ite' hcond (ComputableInPolyTime.bool_not.comp hAcc) hAcc
        using 1
      funext r; by_cases h : r.1.1.2 < r.2 ∧ r.1.1.1.1.getD r.2 0 < r.1.1.1.1.getD r.1.1.2 0 <;>
        simp [h]
    exact ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encQ)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_range' (hN.comp hL)) hInit hStep (.const 0)
      (fun _ s _ _ => by cases s <;> split_ifs <;> decide)
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encL)
    ComputableInPolyTime.id' (ComputableInPolyTime.unary_range' hN)
    (ComputableInPolyTime.const false) hInner (.const 0)
    (fun _ s _ _ => by cases s <;> cases (List.range _).foldl _ _ <;> decide)

/-- Pairing permutation list of `fisherAllSpokes` (`2*e ↦ vIdx(e,0)`, `2*e+1 ↦ vIdx(e,1)`). -/
private def fisherSpokePermList (G : Graph) (c : RotationCertificate) : List ℕ :=
  let G' := fisherExpandGraph G c
  let base := G.vertices.sum + 1
  (List.range G.edges.length).flatMap fun e =>
    let eg := G'.edges.getD e (0, 0)
    [eg.1 - base, eg.2 - base]

/-- Executable reference sign bit (`true` iff `edgeMatchSign ... (fisherAllSpokes hP) = -1`). -/
private def fisherRefSignBool (G : Graph) (c : RotationCertificate) (orient : List Bool) : Bool :=
  let invBit := invParityList (fisherSpokePermList G c)
  let orBit := (List.range G.edges.length).foldl (fun acc e => acc ^^ orient.getD e false) false
  invBit ^^ orBit

private theorem fisherRefSignBool_eq {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) (orient : List Bool) :
    (if fisherRefSignBool G c orient then (-1 : ℤ) else 1) =
      edgeMatchSign (fisherExpandGraph_nodup G c) (fisherExpandGraph_decl hP)
        (fisherExpandGraph_noLoop hP) (fisherExpandGraph_vertices_len hP.1 c)
        (fun e => orient.getD e.val false) (fisherAllSpokes hP) := by
  let G' := fisherExpandGraph G c
  let m0 := G.edges.length
  let base := G.vertices.sum + 1
  have hEven : G'.vertices.length = 2 * m0 := fisherExpandGraph_vertices_len hP.1 c
  have hNodup : G'.vertices.Nodup := fisherExpandGraph_nodup G c
  have hDecl : ∀ u ∈ G'.incidenceVertices, u ∈ G'.vertices := fisherExpandGraph_decl hP
  have hNoLoop := fisherExpandGraph_noLoop hP
  have hElen : G'.edges.length = m0 + 3 * G.vertices.length := fisherExpandGraph_edges_len G c
  let orientFn : Fin G'.edges.length → Bool := fun e => orient.getD e.val false
  let spokeE (e : Fin m0) : Fin G'.edges.length := ⟨e.val, by rw [hElen]; omega⟩
  -- Build permutation `π : Equiv.Perm (Fin (2 * m0))` matching `fisherSpokePermList`
  let πFun (j : Fin (2 * m0)) : Fin (2 * m0) :=
    let e : Fin m0 := ⟨j.val / 2, by omega⟩
    let b : Bool := decide (j.val % 2 = 1)
    vIdx hEven (Dart.vertex (G := G') (spokeE e, b)) (vertex_mem hDecl _)
  have hπ_inj : Function.Injective πFun := by
    intro j₁ j₂ heq
    let e₁ : Fin m0 := ⟨j₁.val / 2, by omega⟩
    let b₁ : Bool := decide (j₁.val % 2 = 1)
    let e₂ : Fin m0 := ⟨j₂.val / 2, by omega⟩
    let b₂ : Bool := decide (j₂.val % 2 = 1)
    have hv : Dart.vertex (G := G') (spokeE e₁, b₁) = Dart.vertex (G := G') (spokeE e₂, b₂) := by
      have h1 := getElem_vIdx hEven (Dart.vertex (G := G') (spokeE e₁, b₁)) (vertex_mem hDecl _)
      have h2 := getElem_vIdx hEven (Dart.vertex (G := G') (spokeE e₂, b₂)) (vertex_mem hDecl _)
      rw [← h1, ← h2]
      exact congrArg (fun x : Fin (2 * m0) => G'.vertices[x.val]'(by rw [hEven]; exact x.isLt)) heq
    have hmem1 : spokeE e₁ ∈ (fisherAllSpokes hP).val :=
      (mem_fisherAllSpokes hP (spokeE e₁)).mpr e₁.isLt
    have hmem2 : spokeE e₂ ∈ (fisherAllSpokes hP).val :=
      (mem_fisherAllSpokes hP (spokeE e₂)).mpr e₂.isLt
    have huniq := (matchDart_spec hEven (fisherAllSpokes hP) (πFun j₁)).2.2
    have hgv := (getElem_vIdx hEven (Dart.vertex (G := G') (spokeE e₁, b₁))
      (vertex_mem hDecl _)).symm
    have hd1 : (spokeE e₁, b₁) = matchDart hEven (fisherAllSpokes hP) (πFun j₁) :=
      huniq (spokeE e₁, b₁) hmem1 hgv
    have hd2 : (spokeE e₂, b₂) = matchDart hEven (fisherAllSpokes hP) (πFun j₁) :=
      huniq (spokeE e₂, b₂) hmem2 (hv.symm.trans hgv)
    have hdeq : ((spokeE e₁, b₁) : Dart G') = (spokeE e₂, b₂) := hd1.trans hd2.symm
    have he_eq : j₁.val / 2 = j₂.val / 2 := congrArg (fun d : Dart G' => d.1.val) hdeq
    have hb_eq : b₁ = b₂ := congrArg Prod.snd hdeq
    have hmod : j₁.val % 2 = j₂.val % 2 := by
      have : decide (j₁.val % 2 = 1) = decide (j₂.val % 2 = 1) := hb_eq
      by_cases h1 : j₁.val % 2 = 1 <;> by_cases h2 : j₂.val % 2 = 1 <;> simp_all
    exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin (2 * m0)) :=
    Equiv.ofBijective πFun ⟨hπ_inj, Finite.injective_iff_surjective.mp hπ_inj⟩
  have hπ_inv : invOfPerm π = (fpfOfMatch hNodup hDecl hNoLoop hEven (fisherAllSpokes hP)).val := by
    apply Equiv.ext; intro x
    obtain ⟨j, rfl⟩ := π.surjective x
    change π (pairSwap m0 (π.symm (π j))) = _
    rw [Equiv.symm_apply_apply]
    let e : Fin m0 := ⟨j.val / 2, by omega⟩
    let b : Bool := decide (j.val % 2 = 1)
    have hmem : spokeE e ∈ (fisherAllSpokes hP).val :=
      (mem_fisherAllSpokes hP (spokeE e)).mpr e.isLt
    have hmd : matchDart hEven (fisherAllSpokes hP) (π j) = (spokeE e, b) :=
      ((matchDart_spec hEven (fisherAllSpokes hP) (π j)).2.2 (spokeE e, b) hmem
        (getElem_vIdx hEven _ (vertex_mem hDecl (spokeE e, b))).symm).symm
    have hps_div : (pairSwap m0 j).val / 2 = j.val / 2 := pairSwap_div_two j
    have hps_b : decide ((pairSwap m0 j).val % 2 = 1) = !b := by
      dsimp only [b]; by_cases h : j.val % 2 = 0
      · have h1 : (pairSwap m0 j).val = j.val + 1 := pairSwap_val_of_even h
        rw [h1]; simp [show (j.val + 1) % 2 = 1 by omega, show ¬ j.val % 2 = 1 by omega]
      · have h1 : (pairSwap m0 j).val = j.val - 1 := pairSwap_val_of_odd h
        rw [h1]; simp [show ¬ (j.val - 1) % 2 = 1 by omega, show j.val % 2 = 1 by omega]
    have hveq : G'.vertices[(π (pairSwap m0 j)).val]'(by omega) =
        G'.vertices[((fpfOfMatch hNodup hDecl hNoLoop hEven (fisherAllSpokes hP)).val
          (π j)).val]'(by omega) := by
      rw [getElem_fpfOfMatch, hmd]
      change G'.vertices[(πFun (pairSwap m0 j)).val]'(by omega) =
        Dart.vertex (G := G') (spokeE e, !b)
      rw [getElem_vIdx]
      have hdeq : ((spokeE ⟨(pairSwap m0 j).val / 2, by omega⟩,
          decide ((pairSwap m0 j).val % 2 = 1)) : Dart G') = (spokeE e, !b) :=
        Prod.ext (Fin.ext (by simp [spokeE, e, hps_div])) hps_b
      rw [hdeq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hveq)
  -- Show `fisherSpokePermList` agrees entrywise with `π`
  have hpermLen : (fisherSpokePermList G c).length = 2 * m0 := by
    simp [fisherSpokePermList, List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm, m0]
  have hpermGet : ∀ j : Fin (2 * m0), (fisherSpokePermList G c).getD j.val 0 = (π j).val := by
    intro j
    have hidx_eq : ∀ v : ℕ, (hv : v ∈ G'.vertices) → (vIdx hEven v hv).val = v - base := by
      intro v hv
      have hget := getElem_vIdx hEven v hv
      have hvs := fisherExpandGraph_vertices G c
      have hlt : (vIdx hEven v hv).val < 3 * G.vertices.length := by
        have hhand : 2 * m0 = 3 * G.vertices.length := handshaking_reg3 hP.1
        have := (vIdx hEven v hv).isLt
        omega
      have hget' : G'.vertices[(vIdx hEven v hv).val]'(by omega) =
          base + (vIdx hEven v hv).val := by
        simp only [G', hvs, List.getElem_map, List.getElem_range, base]
      omega
    have hlist_get : ∀ (n : ℕ) (jval : ℕ) (hj : jval < 2 * n),
        (((List.range n).flatMap fun e =>
          let eg := G'.edges.getD e (0, 0)
          [eg.1 - base, eg.2 - base]).getD jval 0) =
        if jval % 2 = 0 then (G'.edges.getD (jval / 2) (0, 0)).1 - base
        else (G'.edges.getD (jval / 2) (0, 0)).2 - base := by
      intro n
      induction n with
      | zero => intro _ h; omega
      | succ n ihn =>
          intro jval hj
          have hlen_n : ((List.range n).flatMap fun e =>
              let eg := G'.edges.getD e (0, 0)
              [eg.1 - base, eg.2 - base]).length = 2 * n := by
            simp [List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
          simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_n]; simp; omega)]
          by_cases hlt : jval < 2 * n
          · rw [List.getElem_append_left (by rw [hlen_n]; exact hlt),
              ← List.getD_eq_getElem _ 0 (by rw [hlen_n]; exact hlt)]
            exact ihn jval hlt
          · rw [List.getElem_append_right (by rw [hlen_n]; omega)]
            have hcase : jval = 2 * n ∨ jval = 2 * n + 1 := by omega
            rcases hcase with rfl | rfl
            · simp only [hlen_n, Nat.sub_self, List.getElem_cons_zero, Nat.mul_mod_right,
                ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
            · have hdiv : (2 * n + 1) / 2 = n := by omega
              have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
              simp only [hlen_n, Nat.add_sub_cancel_left, List.getElem_cons_succ,
                List.getElem_cons_zero, hdiv, hmod, ↓reduceIte]
    change (fisherSpokePermList G c).getD j.val 0 = (πFun j).val
    rw [fisherSpokePermList, hlist_get m0 j.val j.isLt, hidx_eq]
    let e : Fin m0 := ⟨j.val / 2, by omega⟩
    have he_lt : e.val < G'.edges.length := by rw [hElen]; have := e.isLt; omega
    rw [List.getD_eq_getElem _ _ he_lt]
    by_cases hev : j.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact congrArg (· - base) (dart_vertex_eq_edges_fst (spokeE e)).symm
    · have hmod1 : j.val % 2 = 1 := by omega
      simp only [hmod1, Nat.one_ne_zero, ↓reduceIte]
      exact congrArg (· - base) (dart_vertex_eq_edges_snd (spokeE e)).symm
  -- Evaluate `edgeMatchSign` via `edgeMatchSign_eq_of_perm`
  rw [edgeMatchSign_eq_of_perm hNodup hDecl hNoLoop hEven orientFn (fisherAllSpokes hP) π hπ_inv]
  have hsign1 : (if invParityList (fisherSpokePermList G c) then (-1 : ℤ) else 1) =
      (Equiv.Perm.sign π : ℤ) := invParityList_eq_sign π _ hpermLen hpermGet
  have hdart_prod :
      (∏ k : Fin m0, dartSign orientFn (matchDart hEven (fisherAllSpokes hP) (π (evenIdx k)))) =
      (if (List.range m0).foldl (fun acc e => acc ^^ orient.getD e false) false
        then (-1 : ℤ) else 1) := by
    have hmd_k : ∀ k : Fin m0,
        matchDart hEven (fisherAllSpokes hP) (π (evenIdx k)) = (spokeE k, false) := fun k => by
      have hmem : spokeE k ∈ (fisherAllSpokes hP).val :=
        (mem_fisherAllSpokes hP (spokeE k)).mpr k.isLt
      have hπk : π (evenIdx k) =
          vIdx hEven (Dart.vertex (G := G') (spokeE k, false)) (vertex_mem hDecl _) := by
        change πFun (evenIdx k) = _
        have hmod : decide ((evenIdx k).val % 2 = 1) = false := by
          rw [evenIdx_val]; simp
        dsimp only [πFun]
        have hdeq : ((spokeE ⟨(evenIdx k).val / 2, by omega⟩,
            decide ((evenIdx k).val % 2 = 1)) : Dart G') = (spokeE k, false) :=
          Prod.ext (Fin.ext (by simp [spokeE])) hmod
        congr 1; exact congrArg Dart.vertex hdeq
      rw [hπk]
      exact ((matchDart_spec hEven (fisherAllSpokes hP) _).2.2 (spokeE k, false) hmem
        (getElem_vIdx hEven _ _).symm).symm
    have hterm : ∀ k : Fin m0,
        dartSign orientFn (matchDart hEven (fisherAllSpokes hP) (π (evenIdx k))) =
          if orient.getD k.val false then -1 else 1 := fun k => by
      rw [hmd_k k, dartSign_eq, agrees_eq]
      dsimp only [orientFn, spokeE]
      rcases Bool.eq_false_or_eq_true (orient.getD k.val false) with h | h <;>
        simp only [h] <;> decide
    simp_rw [hterm]
    have hfold : ∀ r ≤ m0,
        (if (List.range r).foldl (fun acc e => acc ^^ orient.getD e false) false
          then (-1 : ℤ) else 1) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin m0 => k.val < r),
          if orient.getD k.val false then (-1 : ℤ) else 1 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ihr =>
          intro hr
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          let kR : Fin m0 := ⟨r, by omega⟩
          have hS : (Finset.univ.filter fun k : Fin m0 => k.val < r + 1) =
              insert kR (Finset.univ.filter fun k : Fin m0 => k.val < r) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, kR]
            omega
          have hnot : kR ∉ Finset.univ.filter (fun k : Fin m0 => k.val < r) := by simp [kR]
          rw [hS, Finset.prod_insert hnot, ← ihr (by omega)]
          set b0 := (List.range r).foldl (fun acc e => acc ^^ orient.getD e false) false
          cases b0 <;> cases orient.getD r false <;> decide
    have hf := hfold m0 le_rfl
    have huniv : (Finset.univ.filter fun k : Fin m0 => k.val < m0) = Finset.univ := by
      ext k; simp
    rw [huniv] at hf
    exact hf.symm
  rw [hdart_prod, ← hsign1]
  unfold fisherRefSignBool
  cases invParityList (fisherSpokePermList G c) <;>
    cases (List.range m0).foldl (fun acc e => acc ^^ orient.getD e false) false <;> decide

/-! ### SLP Group-Sum Compiler for Kasteleyn Matrix Entries -/

/-- Compile a list of register-index lists `groups` into sequential additions starting at register
`baseOff`, returning `(ops, outRegs)` where `outRegs[p]` holds `∑ r ∈ groups[p], consts[r]`. -/
private def compileGroupsSum (baseOff : ℕ) (groups : List (List ℕ)) :
    List (SLPOp Empty) × List ℕ :=
  let offs := groups.zipIdx.map fun q =>
    baseOff + ((groups.take q.2).map List.length).sum
  let ops := (groups.zip offs).flatMap fun q =>
    q.1.zipIdx.map fun x =>
      SLPOp.fop .add (if x.2 = 0 then 0 else q.2 + x.2 - 1) x.1
  let outRegs := (groups.zip offs).map fun q =>
    if q.1.length = 0 then 0 else q.2 + q.1.length - 1
  (ops, outRegs)

private theorem evalSLPRegs_sumGroup {K : Type*} [Field K] (consts : List K)
    (hconsts0 : consts.getD 0 0 = 0) (base : ℕ) (hpos : 0 < base) :
    ∀ (off : ℕ) (regs : List K) (g : List ℕ),
      regs.length = off →
      base ≤ off →
      (∀ r < base, regs.getD r 0 = consts.getD r 0) →
      (∀ r ∈ g, r < base) →
      let ops := g.zipIdx.map fun x =>
        SLPOp.fop (β := Empty) .add (if x.2 = 0 then 0 else off + x.2 - 1) x.1
      let regs' := evalSLPRegs Empty.elim regs ops
      regs'.length = off + g.length ∧
      (∀ r < regs.length, regs'.getD r 0 = regs.getD r 0) ∧
      regs'.getD (if g.length = 0 then 0 else off + g.length - 1) 0 =
        (g.map fun r => consts.getD r 0).sum := by
  intro off regs g hlen hbo hpres hg
  have haux : ∀ (k : ℕ) (rg : List K) (l : List ℕ),
      rg.length = off + k →
      (∀ r < base, rg.getD r 0 = consts.getD r 0) →
      (∀ r ∈ l, r < base) →
      let accReg := if k = 0 then 0 else off + k - 1
      let ops := (l.zipIdx k).map fun x =>
        SLPOp.fop (β := Empty) .add (if x.2 = 0 then 0 else off + x.2 - 1) x.1
      let rg' := evalSLPRegs Empty.elim rg ops
      rg'.length = off + k + l.length ∧
      (∀ r < rg.length, rg'.getD r 0 = rg.getD r 0) ∧
      rg'.getD (if l.length = 0 then accReg else off + (k + l.length) - 1) 0 =
        rg.getD accReg 0 + (l.map fun r => consts.getD r 0).sum := by
    intro k rg l
    induction l generalizing k rg with
    | nil => intro hl _ _; simp [hl]
    | cons r rest ih =>
        intro hl hpr hlb
        have hr_lt : r < base := hlb r List.mem_cons_self
        let accReg := if k = 0 then 0 else off + k - 1
        let v := rg.getD accReg 0 + rg.getD r 0
        have hv_eq : v = rg.getD accReg 0 + consts.getD r 0 := by
          dsimp only [v]; rw [hpr r hr_lt]
        have hl1 : (rg ++ [v]).length = off + (k + 1) := by simp [hl]; omega
        have hpr1 : ∀ idx < base, (rg ++ [v]).getD idx 0 = consts.getD idx 0 := fun idx hidx => by
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
            ← List.getD_eq_getElem _ _ (by omega)]
          exact hpr idx hidx
        have hnew : (rg ++ [v]).getD (off + (k + 1) - 1) 0 = v := by
          have heq : off + (k + 1) - 1 = rg.length := by omega
          rw [heq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
        obtain ⟨hL', hP', hV'⟩ := ih (k + 1) (rg ++ [v]) hl1 hpr1
          (fun x hx => hlb x (List.mem_cons_of_mem r hx))
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnew] at hV'
        refine ⟨by simp only [List.zipIdx_cons, List.map_cons, evalSLPRegs_cons_fop,
            FieldOp.eval_add, List.length_cons]; rw [hL']; omega, ?_, ?_⟩
        · intro idx hidx
          simp only [List.zipIdx_cons, List.map_cons, evalSLPRegs_cons_fop, FieldOp.eval_add]
          rw [hP' idx (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
        · simp only [List.zipIdx_cons, List.map_cons, evalSLPRegs_cons_fop, FieldOp.eval_add,
            List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.sum_cons]
          have hidx_eq : off + (k + (rest.length + 1)) - 1 =
              if rest.length = 0 then off + (k + 1) - 1 else off + (k + 1 + rest.length) - 1 := by
            split_ifs <;> omega
          rw [hidx_eq]
          change (evalSLPRegs Empty.elim (rg ++ [v]) _).getD _ 0 = _
          rw [hV', hv_eq, add_assoc]
  obtain ⟨h1, h2, h3⟩ := haux 0 regs g (by omega) hpres hg
  refine ⟨by simpa using h1, h2, ?_⟩
  have h0 : regs.getD 0 0 = 0 := (hpres 0 hpos).trans hconsts0
  simp only [↓reduceIte, h0, zero_add] at h3
  exact h3

private theorem evalSLPRegs_compileGroupsSum {K : Type*} [Field K] (consts : List K)
    (hconsts0 : consts.getD 0 0 = 0) (base : ℕ) (hpos : 0 < base)
    (regs0 : List K) (hbo : base ≤ regs0.length)
    (hpres : ∀ r < base, regs0.getD r 0 = consts.getD r 0)
    (groups : List (List ℕ)) (hgroups : ∀ g ∈ groups, ∀ r ∈ g, r < base) :
    let res := compileGroupsSum regs0.length groups
    let regs1 := evalSLPRegs Empty.elim regs0 res.1
    res.2.length = groups.length ∧
    (∀ r ∈ res.2, r < regs1.length) ∧
    ∀ (idx : ℕ) (hidx : idx < groups.length),
      regs1.getD (res.2.getD idx 0) 0 = (groups[idx].map fun r => consts.getD r 0).sum := by
  -- Prove by induction on `groups` (generalizing `regs0`) using a shifted prefix
  have hgen : ∀ (gs : List (List ℕ)) (rg : List K) (pre : List (List ℕ)),
      rg.length = pre.length →
      base ≤ rg.length →
      (∀ r < base, rg.getD r 0 = consts.getD r 0) →
      (∀ g ∈ gs, ∀ r ∈ g, r < base) →
      let offs := gs.zipIdx.map fun q => rg.length + ((gs.take q.2).map List.length).sum
      let ops := (gs.zip offs).flatMap fun q =>
        q.1.zipIdx.map fun x =>
          SLPOp.fop (β := Empty) .add (if x.2 = 0 then 0 else q.2 + x.2 - 1) x.1
      let outs := (gs.zip offs).map fun q =>
        if q.1.length = 0 then 0 else q.2 + q.1.length - 1
      let rg' := evalSLPRegs Empty.elim rg ops
      rg'.length = rg.length + (gs.map List.length).sum ∧
      outs.length = gs.length ∧
      (∀ r < rg.length, rg'.getD r 0 = rg.getD r 0) ∧
      (∀ r ∈ outs, r < rg'.length) ∧
      ∀ (idx : ℕ) (hidx : idx < gs.length),
        rg'.getD (outs.getD idx 0) 0 = (gs[idx].map fun r => consts.getD r 0).sum := by
    intro gs
    induction gs with
    | nil =>
        intro rg _ _ _ _ _
        exact ⟨by simp, rfl, fun _ _ => rfl, by simp, fun _ h => by simp at h⟩
    | cons g gs ih =>
        intro rg _ _ hbo' hpr' hgs
        have hg : ∀ r ∈ g, r < base := hgs g List.mem_cons_self
        have hgs' : ∀ g' ∈ gs, ∀ r ∈ g', r < base :=
          fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
        have hzip_step : ((g :: gs).zip ((g :: gs).zipIdx.map fun q =>
            rg.length + (((g :: gs).take q.2).map List.length).sum)) =
            (g, rg.length) :: (gs.zip (gs.zipIdx.map fun q =>
              (rg.length + g.length) + ((gs.take q.2).map List.length).sum)) := by
          rw [List.zipIdx_cons, List.map_cons, List.zip_cons_cons]
          simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero]
          congr 1
          have hzipIdx_shift : ∀ (l : List (List ℕ)) (s : ℕ),
              l.zipIdx (s + 1) = (l.zipIdx s).map (fun q => (q.1, q.2 + 1)) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a t iht => intro s; simp [List.zipIdx_cons, iht (s + 1)]
          rw [hzipIdx_shift gs 0, List.map_map]
          congr 1
          refine List.map_congr_left fun q _ => ?_
          simp [Nat.add_assoc]
        obtain ⟨hL1, hP1, hV1⟩ :=
          evalSLPRegs_sumGroup consts hconsts0 base hpos rg.length rg g rfl hbo' hpr' hg
        set rg1 := evalSLPRegs Empty.elim rg (g.zipIdx.map fun x =>
          SLPOp.fop (β := Empty) .add (if x.2 = 0 then 0 else rg.length + x.2 - 1) x.1)
        have hpr1 : ∀ r < base, rg1.getD r 0 = consts.getD r 0 := fun r hr =>
          (hP1 r (lt_of_lt_of_le hr hbo')).trans (hpr' r hr)
        obtain ⟨hL2, hOL2, hP2, hB2, hV2⟩ :=
          ih rg1 (List.replicate rg1.length []) (by simp) (by omega) hpr1 hgs'
        dsimp only
        rw [hzip_step, List.flatMap_cons, List.map_cons, evalSLPRegs_append]
        dsimp only
        have hrg1_eq : rg.length + g.length = rg1.length := hL1.symm
        simp only [hrg1_eq]
        refine ⟨by rw [hL2, ← hrg1_eq]; simp [Nat.add_assoc], by simp, ?_, ?_, ?_⟩
        · intro r hr
          exact (hP2 r (by omega)).trans (hP1 r hr)
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · rw [hL2]; dsimp only; split_ifs <;> omega
          · exact hB2 r hr
        · intro idx hidx
          cases idx with
          | zero =>
              simp only [List.map_cons, List.getD_cons_zero, List.getElem_cons_zero]
              rw [hP2 _ (by split_ifs <;> omega)]
              exact hV1
          | succ idx' =>
              have hidx' : idx' < gs.length := Nat.lt_of_succ_lt_succ hidx
              simp only [List.map_cons, List.getD_cons_succ, List.getElem_cons_succ]
              exact hV2 idx' hidx'
  obtain ⟨_, hOL, _, hB, hV⟩ := hgen groups regs0 (List.replicate regs0.length [])
    (by simp) hbo hpres hgroups
  exact ⟨hOL, hB, hV⟩

/-! ### Complete FKT SLP Compiler and `hol3Plane_diag_polyTime` -/

/-- List of constant-register indices (`∈ {1, 4, 5, 6}`) of all darts of `G'` from `base + i` to
`base + j`, under orientation `orient`. -/
private def dartRegsBetween (m base : ℕ) (es : List (ℕ × ℕ)) (orient : List Bool)
    (i j : ℕ) : List ℕ :=
  es.zipIdx.flatMap fun q =>
    let u := q.1.1; let v := q.1.2; let e := q.2
    let ob := orient.getD e false
    let r0 := if u = base + i ∧ v = base + j then
        [if e < m then (if !ob then 4 else 5) else (if !ob then 1 else 6)]
      else []
    let r1 := if v = base + i ∧ u = base + j then
        [if e < m then (if ob then 4 else 5) else (if ob then 1 else 6)]
      else []
    r0 ++ r1

/-- Full FKT SLP compiler for `hol3Plane x x` (`consts = [0, 1, 1/4, 2*(x-1), w, -w, -1]`). -/
private def compileFKT (p : Graph × RotationCertificate) :
    List (SLPOp Empty) × ((ℕ × List ℕ) × (ℕ × Bool)) :=
  if isPlaneReg3Bool p then
    let G := p.1; let c := p.2
    let G' := fisherExpandGraph G c
    let c' := fisherExpandCert G c
    let orient := kasteleynOrient G' c'
    let m := G.edges.length
    let n := G.vertices.length
    let base := G.vertices.sum + 1
    let scalIdxs := List.replicate n 2 ++ List.replicate m 3
    let scal := constProdProg (β := Empty) 7 scalIdxs
    let pairs := (List.range (2 * m)).flatMap fun i =>
      (List.range (2 * m)).map fun j => (i, j)
    let groups := pairs.map fun q => dartRegsBetween m base G'.edges orient q.1 q.2
    let matRes := compileGroupsSum (7 + scal.1.length) groups
    let neg := fisherRefSignBool G c orient
    (scal.1 ++ matRes.1, ((m, matRes.2), (scal.2, neg)))
  else
    ([], ((0, []), (0, false)))

private theorem computableInPolyTime_compileGroupsSum :
    ComputableInPolyTime (fun q : ℕ × List (List ℕ) => compileGroupsSum q.1 q.2)
      (encPair encNat (encList (encList encNat)))
      (encPair (encList (encSLPOp encEmpty)) (encList encNat)) := by
  let encQ := encPair encNat (encList (encList encNat))
  have hOff : ComputableInPolyTime (fun q : ℕ × List (List ℕ) => q.1) encQ encNat :=
    ComputableInPolyTime.fst _ _
  have hGs : ComputableInPolyTime (fun q : ℕ × List (List ℕ) => q.2) encQ
      (encList (encList encNat)) := ComputableInPolyTime.snd _ _
  have hOffs : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) =>
        q.2.zipIdx.map fun x => q.1 + ((q.2.take x.2).map List.length).sum)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.zipIdx (encList encNat)).comp hGs) ?_
    let encX := encPair encQ (encPair (encList encNat) encUnary)
    have hQ' : ComputableInPolyTime (fun r : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.1)
        encX encQ := ComputableInPolyTime.fst _ _
    have hIdx : ComputableInPolyTime (fun r : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.2.2)
        encX encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hTake := ComputableInPolyTime.listTakeWithInput (hGs.comp hQ') hIdx
    have hLens := (ComputableInPolyTime.map
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length encNat))).comp
      hTake
    exact ComputableInPolyTime.binary_add' (hOff.comp hQ')
      (ComputableInPolyTime.binary_sum.comp hLens)
  have hZip := (ComputableInPolyTime.zip (encList encNat) encNat).comp (hGs.prod hOffs)
  have hOps : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => (compileGroupsSum q.1 q.2).1)
      encQ (encList (encSLPOp encEmpty)) := by
    refine ComputableInPolyTime.flatMapWithInput hZip ?_
    let encZ := encPair encQ (encPair (encList encNat) encNat)
    have hG_l : ComputableInPolyTime (fun r : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.2.1)
        encZ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hO : ComputableInPolyTime (fun r : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.2.2)
        encZ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encNat).comp hG_l) ?_
    let encM := encPair encZ (encPair encNat encUnary)
    have hZ : ComputableInPolyTime
        (fun s : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) => s.1) encM encZ :=
      ComputableInPolyTime.fst _ _
    have hR : ComputableInPolyTime
        (fun s : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) => s.2.1) encM encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hSt : ComputableInPolyTime
        (fun s : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) => s.2.2) encM encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hPrev := ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hSt (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encNat) 0)
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' (hO.comp hZ) hSt) (ComputableInPolyTime.const 1))
    convert computableInPolyTime_slpFop (encB := encEmpty)
      (ComputableInPolyTime.const FieldOp.add) hPrev hR using 1
    funext s; by_cases h : s.2.2 = 0 <;> simp [h]
  have hOuts : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => (compileGroupsSum q.1 q.2).2) encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hZip ?_
    let encZ := encPair encQ (encPair (encList encNat) encNat)
    have hGLen : ComputableInPolyTime
        (fun r : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.2.1.length) encZ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encNat).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hO : ComputableInPolyTime (fun r : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.2.2)
        encZ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    convert ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hGLen (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encNat) 0)
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' hO hGLen) (ComputableInPolyTime.const 1)) using 1
    funext r; by_cases h : r.2.1.length = 0 <;> simp [h]
  exact hOps.prod hOuts

private theorem computableInPolyTime_fktGroups_aux :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        ((List.range (2 * p.1.1)).flatMap fun i =>
          (List.range (2 * p.1.1)).map fun j => (i, j)).map fun q =>
            dartRegsBetween p.1.1 p.1.2 p.2.1 p.2.2 q.1 q.2)
      (encPair (encPair encUnary encNat)
        (encPair (encList (encPair encNat encNat)) (encList encBool)))
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encUnary encNat)
    (encPair (encList (encPair encNat encNat)) (encList encBool))
  have hMu : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hMb := ComputableInPolyTime.unary_to_binary.comp hMu
  have h2Mu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hMu)
  have hBase : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hEs' : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.2.1) encIn
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hOr : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.2.2) encIn (encList encBool) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hPairs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        (List.range (2 * p.1.1)).flatMap fun i =>
          (List.range (2 * p.1.1)).map fun j => (i, j))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' h2Mu) ?_
    let encI := encPair encIn encUnary
    have hP : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × ℕ => q.1) encI encIn :=
      ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' (h2Mu.comp hP)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.mapWithInput hPairs ?_
  let encQ := encPair encIn (encPair encNat encNat)
  have hP : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ) => q.1) encQ encIn :=
    ComputableInPolyTime.fst _ _
  have hI : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hJ : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp (hEs'.comp hP)) ?_
  let encE := encPair encQ (encPair (encPair encNat encNat) encUnary)
  have hQ : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => r.1)
      encE encQ := ComputableInPolyTime.fst _ _
  have hU : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => r.2.1.1)
      encE encNat := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hV : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => r.2.1.2)
      encE encNat := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hEu : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => r.2.2)
      encE encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hEb := ComputableInPolyTime.unary_to_binary.comp hEu
  have hBI := ComputableInPolyTime.binary_add' (hBase.comp (hP.comp hQ)) (hI.comp hQ)
  have hBJ := ComputableInPolyTime.binary_add' (hBase.comp (hP.comp hQ)) (hJ.comp hQ)
  have hOb := ComputableInPolyTime.listGetDWithInput (hOr.comp (hP.comp hQ)) hEu false
  have hLt := ComputableInPolyTime.binary_lt' hEb (hMb.comp (hP.comp hQ))
  have hC1 : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => (1 : ℕ))
      encE encNat := ComputableInPolyTime.const 1
  have hC4 : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => (4 : ℕ))
      encE encNat := ComputableInPolyTime.const 4
  have hC5 : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => (5 : ℕ))
      encE encNat := ComputableInPolyTime.const 5
  have hC6 : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => (6 : ℕ))
      encE encNat := ComputableInPolyTime.const 6
  have hReg0 := ComputableInPolyTime.ite' hLt
    (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hOb) hC4 hC5)
    (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hOb) hC1 hC6)
  have hReg1 := ComputableInPolyTime.ite' hLt
    (ComputableInPolyTime.ite' hOb hC4 hC5)
    (ComputableInPolyTime.ite' hOb hC1 hC6)
  have hCond0 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.decide_eq' hU hBI).prod (ComputableInPolyTime.decide_eq' hV hBJ))
  have hCond1 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.decide_eq' hV hBI).prod (ComputableInPolyTime.decide_eq' hU hBJ))
  have hR0 := ComputableInPolyTime.ite' hCond0
    (ComputableInPolyTime.cons' hReg0 (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])
  have hR1 := ComputableInPolyTime.ite' hCond1
    (ComputableInPolyTime.cons' hReg1 (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])
  convert ComputableInPolyTime.listAppend' hR0 hR1 using 1
  funext r
  by_cases h0 : r.2.1.1 = r.1.1.1.2 + r.1.2.1 ∧ r.2.1.2 = r.1.1.1.2 + r.1.2.2 <;>
    by_cases h1 : r.2.1.2 = r.1.1.1.2 + r.1.2.1 ∧ r.2.1.1 = r.1.1.1.2 + r.1.2.2 <;>
    simp [h0, h1]

private theorem computableInPolyTime_fktData :
    ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        ((p.1.edges.length, p.1.vertices.sum + 1),
          ((fisherExpandGraph p.1 p.2).edges,
            kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2))))
      encGraphRotationCertificate
      (encPair (encPair encUnary encNat)
        (encPair (encList (encPair encNat encNat)) (encList encBool))) := by
  let encIn := encGraphRotationCertificate
  have hG : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1) encIn encGraph :=
    ComputableInPolyTime.fst _ _
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hBase := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sum.comp hVs)
    (ComputableInPolyTime.const 1)
  have hExp := computableInPolyTime_fisherExpand
  have hG' : ComputableInPolyTime
      (fun p : Graph × RotationCertificate => fisherExpandGraph p.1 p.2) encIn encGraph := by
    have h := (ComputableInPolyTime.fst encGraph encRotationCertificate).comp hExp
    have heq : (Prod.fst ∘ fun p : Graph × RotationCertificate =>
        (fisherExpandGraph p.1 p.2, fisherExpandCert p.1 p.2)) =
        fun p : Graph × RotationCertificate => fisherExpandGraph p.1 p.2 := by
      funext p; simp only [Function.comp_apply]
    exact heq ▸ h
  have hEs' : ComputableInPolyTime
      (fun p : Graph × RotationCertificate => (fisherExpandGraph p.1 p.2).edges)
      encIn (encList (encPair encNat encNat)) := encGraph_edges_polyTime hG'
  have hOr : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2))
      encIn (encList encBool) := by
    have h := computableInPolyTime_kasteleynOrient.comp hExp
    have heq : ((fun p : Graph × RotationCertificate => kasteleynOrient p.1 p.2) ∘
        fun p : Graph × RotationCertificate =>
          (fisherExpandGraph p.1 p.2, fisherExpandCert p.1 p.2)) =
        fun p : Graph × RotationCertificate =>
          kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2) := by
      funext p; simp only [Function.comp_apply]
    exact heq ▸ h
  exact (hMu.prod hBase).prod (hEs'.prod hOr)

private theorem computableInPolyTime_fktGroups :
    ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        let G' := fisherExpandGraph p.1 p.2
        let orient := kasteleynOrient G' (fisherExpandCert p.1 p.2)
        ((List.range (2 * p.1.edges.length)).flatMap fun i =>
          (List.range (2 * p.1.edges.length)).map fun j => (i, j)).map fun q =>
            dartRegsBetween p.1.edges.length (p.1.vertices.sum + 1) G'.edges orient q.1 q.2)
      encGraphRotationCertificate (encList (encList encNat)) := by
  have h := computableInPolyTime_fktGroups_aux.comp computableInPolyTime_fktData
  have heq :
      ((fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
          ((List.range (2 * p.1.1)).flatMap fun i =>
            (List.range (2 * p.1.1)).map fun j => (i, j)).map fun q =>
              dartRegsBetween p.1.1 p.1.2 p.2.1 p.2.2 q.1 q.2) ∘
        fun p : Graph × RotationCertificate =>
          ((p.1.edges.length, p.1.vertices.sum + 1),
            ((fisherExpandGraph p.1 p.2).edges,
              kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2)))) =
      fun p : Graph × RotationCertificate =>
        let G' := fisherExpandGraph p.1 p.2
        let orient := kasteleynOrient G' (fisherExpandCert p.1 p.2)
        ((List.range (2 * p.1.edges.length)).flatMap fun i =>
          (List.range (2 * p.1.edges.length)).map fun j => (i, j)).map fun q =>
            dartRegsBetween p.1.edges.length (p.1.vertices.sum + 1) G'.edges orient q.1 q.2 := by
    funext p; simp only [Function.comp_apply]
  exact heq ▸ h

private theorem computableInPolyTime_fisherRefSignBool_aux :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        let permL := (List.range p.1.1).flatMap fun e =>
          let eg := p.2.1.getD e (0, 0)
          [eg.1 - p.1.2, eg.2 - p.1.2]
        let orBit := (List.range p.1.1).foldl (fun acc e => acc ^^ p.2.2.getD e false) false
        invParityList permL ^^ orBit)
      (encPair (encPair encUnary encNat)
        (encPair (encList (encPair encNat encNat)) (encList encBool))) encBool := by
  let encIn := encPair (encPair encUnary encNat)
    (encPair (encList (encPair encNat encNat)) (encList encBool))
  have hMu : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hBase : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hEs' : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.2.1) encIn
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hOr : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.2.2) encIn (encList encBool) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hPermList : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        (List.range p.1.1).flatMap fun e =>
          let eg := p.2.1.getD e (0, 0)
          [eg.1 - p.1.2, eg.2 - p.1.2])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hMu) ?_
    let encE := encPair encIn encUnary
    have hP : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × ℕ => q.1) encE encIn :=
      ComputableInPolyTime.fst _ _
    have hEu : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × ℕ => q.2) encE encUnary :=
      ComputableInPolyTime.snd _ _
    have hEg := ComputableInPolyTime.listGetDWithInput (hEs'.comp hP) hEu (0, 0)
    have ha := ComputableInPolyTime.binary_sub'
      ((ComputableInPolyTime.fst _ _).comp hEg) (hBase.comp hP)
    have hb := ComputableInPolyTime.binary_sub'
      ((ComputableInPolyTime.snd _ _).comp hEg) (hBase.comp hP)
    exact ComputableInPolyTime.cons' ha
      (ComputableInPolyTime.cons' hb (ComputableInPolyTime.const []))
  have hInvBit := computableInPolyTime_invParityList.comp hPermList
  have hOrBit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        (List.range p.1.1).foldl (fun acc e => acc ^^ p.2.2.getD e false) false)
      encIn encBool := by
    let encS := encPair (encPair (encList encBool) encBool) encUnary
    have hStep : ComputableInPolyTime
        (fun r : (List Bool × Bool) × ℕ => r.1.2 ^^ r.1.1.getD r.2 false) encS encBool := by
      have hO : ComputableInPolyTime (fun r : (List Bool × Bool) × ℕ => r.1.1) encS
          (encList encBool) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hAcc : ComputableInPolyTime (fun r : (List Bool × Bool) × ℕ => r.1.2) encS encBool :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hEu : ComputableInPolyTime (fun r : (List Bool × Bool) × ℕ => r.2) encS encUnary :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_xor.comp
        (hAcc.prod (ComputableInPolyTime.listGetDWithInput hO hEu false))
    exact ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encB := encBool) (encP := encList encBool)
      (step := fun (or : List Bool) (acc : Bool) (e : ℕ) => acc ^^ or.getD e false) hOr
      (ComputableInPolyTime.unary_range' hMu) (ComputableInPolyTime.const false) hStep (.const 0)
      (fun _ s _ _ => by cases s <;> cases Bool.xor _ _ <;> decide)
  exact ComputableInPolyTime.bool_xor.comp (hInvBit.prod hOrBit)

private theorem computableInPolyTime_fisherRefSignBool :
    ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        fisherRefSignBool p.1 p.2
          (kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2)))
      encGraphRotationCertificate encBool := by
  have h := computableInPolyTime_fisherRefSignBool_aux.comp computableInPolyTime_fktData
  have heq :
      ((fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
          let permL := (List.range p.1.1).flatMap fun e =>
            let eg := p.2.1.getD e (0, 0)
            [eg.1 - p.1.2, eg.2 - p.1.2]
          let orBit := (List.range p.1.1).foldl (fun acc e => acc ^^ p.2.2.getD e false) false
          invParityList permL ^^ orBit) ∘
        fun p : Graph × RotationCertificate =>
          ((p.1.edges.length, p.1.vertices.sum + 1),
            ((fisherExpandGraph p.1 p.2).edges,
              kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2)))) =
      fun p : Graph × RotationCertificate =>
        fisherRefSignBool p.1 p.2
          (kasteleynOrient (fisherExpandGraph p.1 p.2) (fisherExpandCert p.1 p.2)) := by
    funext p; simp only [Function.comp_apply, fisherRefSignBool, fisherSpokePermList]
  exact heq ▸ h

private theorem computableInPolyTime_compileFKT :
    ComputableInPolyTime compileFKT encGraphRotationCertificate
      (encPair (encList (encSLPOp encEmpty))
        (encPair (encPair encNat (encList encNat)) (encPair encNat encBool))) := by
  let encIn := encGraphRotationCertificate
  let encOut := encPair (encList (encSLPOp encEmpty))
    (encPair (encPair encNat (encList encNat)) (encPair encNat encBool))
  have hG : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1) encIn encGraph :=
    ComputableInPolyTime.fst _ _
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hNu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.vertices.length)
      encIn encUnary := (ComputableInPolyTime.length encNat).comp hVs
  have hMu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hMb := ComputableInPolyTime.unary_to_binary.comp hMu
  have hRepN : ComputableInPolyTime
      (fun p : Graph × RotationCertificate => List.replicate p.1.vertices.length 2)
      encIn (encList encNat) := by
    have hm : ComputableInPolyTime
        (fun p : Graph × RotationCertificate => (List.range p.1.vertices.length).map (fun _ => 2))
        encIn (encList encNat) :=
      (ComputableInPolyTime.map (ComputableInPolyTime.const (encOut := encNat) 2)).comp
        (ComputableInPolyTime.unary_range' hNu)
    convert hm using 1; funext p; simp [List.map_const']
  have hRepM : ComputableInPolyTime
      (fun p : Graph × RotationCertificate => List.replicate p.1.edges.length 3)
      encIn (encList encNat) := by
    have hm : ComputableInPolyTime
        (fun p : Graph × RotationCertificate => (List.range p.1.edges.length).map (fun _ => 3))
        encIn (encList encNat) :=
      (ComputableInPolyTime.map (ComputableInPolyTime.const (encOut := encNat) 3)).comp
        (ComputableInPolyTime.unary_range' hMu)
    convert hm using 1; funext p; simp [List.map_const']
  have hScalIdxs := ComputableInPolyTime.listAppend' hRepN hRepM
  have hScalOps : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        (constProdProg (β := Empty) 7
          (List.replicate p.1.vertices.length 2 ++ List.replicate p.1.edges.length 3)).1)
      encIn (encList (encSLPOp encEmpty)) := by
    refine ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.zipIdx encNat).comp hScalIdxs) ?_
    let encQ := encPair encIn (encPair encNat encUnary)
    have hIdx : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.2.1)
        encQ encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hSt : ComputableInPolyTime
        (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.2.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hReg := ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hSt (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 7) hSt)
        (ComputableInPolyTime.const 1))
    convert computableInPolyTime_slpFop (encB := encEmpty) (ComputableInPolyTime.const FieldOp.mul)
      hReg hIdx using 1
    funext q; by_cases h : q.2.2 = 0 <;> simp [h]
  have hScalLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length encNat).comp hScalIdxs)
  have hScalReg : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        (constProdProg (β := Empty) 7
          (List.replicate p.1.vertices.length 2 ++ List.replicate p.1.edges.length 3)).2)
      encIn encNat := by
    convert ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hScalLen (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 7) hScalLen)
        (ComputableInPolyTime.const 1)) using 1
    funext p; by_cases h : (List.replicate p.1.vertices.length 2 ++
      List.replicate p.1.edges.length 3).length = 0 <;> simp [constProdProg_snd, h]
  have hBaseOff := ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 7)
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (encSLPOp encEmpty)).comp hScalOps))
  have hMatRes := computableInPolyTime_compileGroupsSum.comp
    (hBaseOff.prod computableInPolyTime_fktGroups)
  have hBranchT : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        let G := p.1; let c := p.2
        let G' := fisherExpandGraph G c; let c' := fisherExpandCert G c
        let orient := kasteleynOrient G' c'
        let m := G.edges.length; let n := G.vertices.length; let base := G.vertices.sum + 1
        let scal := constProdProg (β := Empty) 7 (List.replicate n 2 ++ List.replicate m 3)
        let pairs := (List.range (2 * m)).flatMap fun i =>
          (List.range (2 * m)).map fun j => (i, j)
        let groups := pairs.map fun q => dartRegsBetween m base G'.edges orient q.1 q.2
        let matRes := compileGroupsSum (7 + scal.1.length) groups
        let neg := fisherRefSignBool G c orient
        (scal.1 ++ matRes.1, ((m, matRes.2), (scal.2, neg))))
      encIn encOut :=
    (ComputableInPolyTime.listAppend' hScalOps
      ((ComputableInPolyTime.fst _ _).comp hMatRes)).prod
      ((hMb.prod ((ComputableInPolyTime.snd _ _).comp hMatRes)).prod
        (hScalReg.prod computableInPolyTime_fisherRefSignBool))
  exact ComputableInPolyTime.ite' computableInPolyTime_isPlaneReg3Bool hBranchT
    (ComputableInPolyTime.const ([], ((0, []), (0, false))))

/-- **FKT Theorem for Diagonal Planar 3-Regular Holant**: for every `x ∈ ℂ` with `x ≠ 1`,
`hol3Plane x x` is computable in deterministic polynomial time in the complex BSS model. -/
theorem hol3Plane_diag_polyTime (x : ℂ) (hx1 : x ≠ 1) :
    BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane x x) := by
  classical
  let wSpoke : ℂ := (x + 1) / (x - 1)
  let consts : List ℂ := [0, 1, (1 / 4 : ℂ), 2 * (x - 1), wSpoke, -wSpoke, -1]
  have hconsts0 : consts.getD 0 0 = 0 := rfl
  have hconsts_pos : 0 < consts.length := by simp [consts]
  have hconsts_len : consts.length = 7 := rfl
  -- Helper evaluating `dartRegsBetween` sums against `kasteleynMat`
  have hdartSum : ∀ (G : Graph) (c : RotationCertificate) (hP : IsPlaneReg3 (G, c))
      (orient : List Bool) (i j : Fin (2 * G.edges.length)),
      ((dartRegsBetween G.edges.length (G.vertices.sum + 1)
          (fisherExpandGraph G c).edges orient i.val j.val).map fun r => consts.getD r 0).sum =
        kasteleynMat (fisherExpandGraph G c) (fisherExpandGraph_vertices_len hP.1 c)
          (fun e => orient.getD e.val false)
          (fun e => if e.val < G.edges.length then wSpoke else 1) i j := by
    intro G c hP orient i j
    let G' := fisherExpandGraph G c
    let m := G.edges.length
    let base := G.vertices.sum + 1
    have hEven : G'.vertices.length = 2 * m := fisherExpandGraph_vertices_len hP.1 c
    have hVi : G'.vertices[i.val]'(by omega) = base + i.val := by
      have hvs := fisherExpandGraph_vertices G c
      have hlt : i.val < 3 * G.vertices.length := by
        have hhand : 2 * m = 3 * G.vertices.length := handshaking_reg3 hP.1
        have := i.isLt
        omega
      simp only [G', hvs, List.getElem_map, List.getElem_range, base]
    have hVj : G'.vertices[j.val]'(by omega) = base + j.val := by
      have hvs := fisherExpandGraph_vertices G c
      have hlt : j.val < 3 * G.vertices.length := by
        have hhand : 2 * m = 3 * G.vertices.length := handshaking_reg3 hP.1
        have := j.isLt
        omega
      simp only [G', hvs, List.getElem_map, List.getElem_range, base]
    rw [kasteleynMat_entry]
    rw [Fintype.sum_prod_type]
    have hsum_zip : ∀ (es : List (ℕ × ℕ)) (off : ℕ),
        (((es.zipIdx off).flatMap fun q =>
          let u := q.1.1; let v := q.1.2; let e := q.2
          let ob := orient.getD e false
          let r0 := if u = base + i.val ∧ v = base + j.val then
              [if e < m then (if !ob then 4 else 5) else (if !ob then 1 else 6)]
            else []
          let r1 := if v = base + i.val ∧ u = base + j.val then
              [if e < m then (if ob then 4 else 5) else (if ob then 1 else 6)]
            else []
          r0 ++ r1).map fun r => consts.getD r 0).sum =
        ∑ k : Fin es.length,
          let u := es[k.val].1; let v := es[k.val].2; let e := off + k.val
          let ob := orient.getD e false
          (if u = base + i.val ∧ v = base + j.val then
            (if !ob then (1 : ℂ) else -1) * (if e < m then wSpoke else 1) else 0) +
          (if v = base + i.val ∧ u = base + j.val then
            (if ob then (1 : ℂ) else -1) * (if e < m then wSpoke else 1) else 0) := by
      intro es
      induction es with
      | nil => intro _; simp
      | cons eg rest ih =>
          intro off
          simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append,
            List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, add_zero,
            List.getElem_cons_zero, List.getElem_cons_succ]
          rw [ih (off + 1)]
          congr 1
          · have h0 : ((if eg.1 = base + i.val ∧ eg.2 = base + j.val then
                [if off < m then (if !(orient.getD off false) then 4 else 5)
                 else (if !(orient.getD off false) then 1 else 6)] else []).map
                fun r => consts.getD r 0).sum =
                if eg.1 = base + i.val ∧ eg.2 = base + j.val then
                  (if !(orient.getD off false) then (1 : ℂ) else -1) *
                    (if off < m then wSpoke else 1)
                else 0 := by
              split_ifs <;> simp [consts]
            have h1 : ((if eg.2 = base + i.val ∧ eg.1 = base + j.val then
                [if off < m then (if orient.getD off false then 4 else 5)
                 else (if orient.getD off false then 1 else 6)] else []).map
                fun r => consts.getD r 0).sum =
                if eg.2 = base + i.val ∧ eg.1 = base + j.val then
                  (if orient.getD off false then (1 : ℂ) else -1) *
                    (if off < m then wSpoke else 1)
                else 0 := by
              split_ifs <;> simp [consts]
            rw [h0, h1]
          · refine Finset.sum_congr rfl fun k _ => ?_
            have : off + 1 + k.val = off + (k.val + 1) := by omega
            simp only [this]
    unfold dartRegsBetween
    rw [hsum_zip G'.edges 0]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool, add_comm, hVi, hVj]
    have hvF : Dart.vertex (G := G') (e, false) = G'.edges[e.val].1 := dart_vertex_eq_edges_fst e
    have hvT : Dart.vertex (G := G') (e, true) = G'.edges[e.val].2 := dart_vertex_eq_edges_snd e
    have hrevF : Dart.vertex (G := G') (Dart.reverse ((e, false) : Dart G')) =
        G'.edges[e.val].2 := hvT
    have hrevT : Dart.vertex (G := G') (Dart.reverse ((e, true) : Dart G')) =
        G'.edges[e.val].1 := hvF
    rw [hvF, hvT, hrevF, hrevT]
    simp only [Nat.zero_add, dartSign_eq, agrees_eq]
    congr 1 <;>
      rcases Bool.eq_false_or_eq_true (orient.getD e.val false) with h | h <;>
      simp [m]
  -- Helper proving `compileFKT` valid + exact on every `p`
  have hMain : ∀ p : Graph × RotationCertificate,
      let res := compileFKT p
      let regs := evalSLPRegs Empty.elim consts res.1
      (res.2.1.2.length = (2 * res.2.1.1) * (2 * res.2.1.1) ∧
       (∀ r ∈ res.2.1.2, r < regs.length) ∧
       res.2.2.1 < regs.length ∧
       IsSkewSym (matOfRegs regs res.2.1.2 res.2.1.1)) ∧
      hol3Plane x x p =
        (if res.2.2.2 then (-1 : ℂ) else 1) * regs.getD res.2.2.1 0 *
          pfaffian (matOfRegs regs res.2.1.2 res.2.1.1) := by
    intro p
    by_cases hp : isPlaneReg3Bool p = true
    · have hP : IsPlaneReg3 p := (isPlaneReg3Bool_eq_true_iff p).mp hp
      rcases p with ⟨G, c⟩
      let G' := fisherExpandGraph G c
      let c' := fisherExpandCert G c
      let orient := kasteleynOrient G' c'
      let m := G.edges.length
      let n := G.vertices.length
      let base := G.vertices.sum + 1
      let scalIdxs := List.replicate n 2 ++ List.replicate m 3
      let scal := constProdProg (β := Empty) 7 scalIdxs
      let pairs := (List.range (2 * m)).flatMap fun i =>
        (List.range (2 * m)).map fun j => (i, j)
      let groups := pairs.map fun q => dartRegsBetween m base G'.edges orient q.1 q.2
      let matRes := compileGroupsSum (7 + scal.1.length) groups
      have hScal_len : scal.1.length = scalIdxs.length := by simp [scal, constProdProg_fst]
      set regs1 := evalSLPRegs Empty.elim consts scal.1
      have hregs1_len : regs1.length = 7 + scal.1.length := by
        rw [evalSLPRegs_length, hconsts_len]
      have hregs1_pres : ∀ r < 7, regs1.getD r 0 = consts.getD r 0 := fun r hr =>
        evalSLPRegs_getD_prefix Empty.elim consts scal.1 (by omega)
      have hScal_acc_lt : scal.2 < regs1.length := by
        rw [hregs1_len, hScal_len]; simp only [scal, constProdProg_snd]; split_ifs <;> omega
      have hScal_val : regs1.getD scal.2 0 =
          (1 / 4 : ℂ) ^ n * (2 * (x - 1)) ^ m := by
        have hfold_prod : ∀ (l : List ℕ) (acc : ℂ),
            l.foldl (fun a idx => a * consts.getD idx 0) acc =
              acc * (l.map fun idx => consts.getD idx 0).prod := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons a t ih =>
              intro acc
              simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
              ring
        have hcp : regs1.getD scal.2 0 =
            scalIdxs.foldl (fun a idx => a * consts.getD idx 0) 1 := by
          have h1 : ∀ (k : ℕ) (rg : List ℂ) (l : List ℕ),
              rg.length = 7 + k →
              (∀ idx ∈ l, idx < 7) →
              (∀ r < 7, rg.getD r 0 = consts.getD r 0) →
              let accReg := if k = 0 then 1 else 7 + k - 1
              let ops := (l.zipIdx k).map fun q =>
                SLPOp.fop (β := Empty) .mul (if q.2 = 0 then 1 else 7 + q.2 - 1) q.1
              (evalSLPRegs Empty.elim rg ops).getD
                (if l.length = 0 then accReg else 7 + (k + l.length) - 1) 0 =
              l.foldl (fun a idx => a * consts.getD idx 0) (rg.getD accReg 0) := by
            intro k rg l
            induction l generalizing k rg with
            | nil => intro _ _ _; simp
            | cons idx rest ih =>
                intro hl hlb hpr
                have hlt : idx < 7 := hlb idx List.mem_cons_self
                let accReg := if k = 0 then 1 else 7 + k - 1
                let v := rg.getD accReg 0 * rg.getD idx 0
                have hv : v = rg.getD accReg 0 * consts.getD idx 0 := by
                  dsimp only [v]; rw [hpr idx hlt]
                have hl1 : (rg ++ [v]).length = 7 + (k + 1) := by simp [hl]; omega
                have hpr1 : ∀ r < 7, (rg ++ [v]).getD r 0 = consts.getD r 0 := fun r hr => by
                  rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
                    ← List.getD_eq_getElem _ _ (by omega)]
                  exact hpr r hr
                have hnew : (rg ++ [v]).getD (7 + (k + 1) - 1) 0 = v := by
                  have heq : 7 + (k + 1) - 1 = rg.length := by omega
                  rw [heq, List.getD_eq_getElem _ _ (by simp),
                    List.getElem_append_right le_rfl]; simp
                have hih := ih (k + 1) (rg ++ [v]) hl1
                  (fun y hy => hlb y (List.mem_cons_of_mem idx hy)) hpr1
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnew] at hih
                simp only [List.zipIdx_cons, List.map_cons, evalSLPRegs_cons_fop, FieldOp.eval_mul,
                  List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  List.foldl_cons]
                have hidx_eq : 7 + (k + (rest.length + 1)) - 1 =
                    if rest.length = 0 then 7 + (k + 1) - 1 else 7 + (k + 1 + rest.length) - 1 := by
                  split_ifs <;> omega
                rw [hidx_eq]
                simpa only [hv, accReg, v] using hih
          have h0 := h1 0 consts scalIdxs hconsts_len (fun idx hidx => by
            rcases List.mem_append.mp hidx with h | h <;>
              simp [List.mem_replicate] at h <;> omega) (fun _ _ => rfl)
          simpa [scal, constProdProg_fst, constProdProg_snd, consts, regs1] using h0
        rw [hcp, hfold_prod, one_mul]
        simp [scalIdxs, consts]
      have hgroups_lt : ∀ g ∈ groups, ∀ r ∈ g, r < 7 := by
        intro g hg r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
        simp only [dartRegsBetween, List.mem_flatMap, List.mem_append] at hr
        obtain ⟨_, _, h | h⟩ := hr <;> split_ifs at h <;> simp at h <;> omega
      obtain ⟨hMatLen, hMatLt, hMatVal⟩ :=
        evalSLPRegs_compileGroupsSum consts hconsts0 7 (by decide) regs1
          (by omega) hregs1_pres groups hgroups_lt
      have hPairsLen : pairs.length = (2 * m) * (2 * m) := by
        simp [pairs, List.length_flatMap, List.sum_replicate, smul_eq_mul]
      have hPairsGet : ∀ (i j : Fin (2 * m)),
          pairs[i.val * (2 * m) + j.val]'(by rw [hPairsLen]; nlinarith [i.isLt, j.isLt]) =
            (i.val, j.val) := by
        intro i j
        have haux : ∀ (R : ℕ) (hi : i.val < R),
            (((List.range R).flatMap fun a =>
              (List.range (2 * m)).map fun b => (a, b))[i.val * (2 * m) + j.val]'(by
                simp [List.length_flatMap, List.sum_replicate, smul_eq_mul];
                nlinarith [hi, j.isLt])) = (i.val, j.val) := by
          intro R
          induction R with
          | zero => intro h; omega
          | succ R ihR =>
              intro hi
              have hlenR : ((List.range R).flatMap fun a =>
                  (List.range (2 * m)).map fun b => (a, b)).length = R * (2 * m) := by
                simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]
              simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
              by_cases hlt : i.val < R
              · rw [List.getElem_append_left (by rw [hlenR]; nlinarith [hlt, j.isLt])]
                exact ihR hlt
              · have heq : i.val = R := by omega
                rw [List.getElem_append_right (by rw [hlenR, heq]; omega)]
                simp only [hlenR, heq, Nat.add_sub_cancel_left, List.getElem_map,
                  List.getElem_range]
        exact haux (2 * m) i.isLt
      have hMatEq : matOfRegs (evalSLPRegs Empty.elim consts (scal.1 ++ matRes.1)) matRes.2 m =
          kasteleynMat G' (fisherExpandGraph_vertices_len hP.1 c)
            (fun e => orient.getD e.val false)
            (fun e => if e.val < m then wSpoke else 1) := by
        ext i j
        rw [matOfRegs_entry, evalSLPRegs_append]
        have hidx : i.val * (2 * m) + j.val < groups.length := by
          simp [groups, hPairsLen]; nlinarith [i.isLt, j.isLt]
        have hv := hMatVal (i.val * (2 * m) + j.val) hidx
        rw [hregs1_len] at hv
        change (evalSLPRegs Empty.elim regs1 matRes.1).getD
            (matRes.2.getD (i.val * (2 * m) + j.val) 0) 0 = _
        rw [hv]
        simp only [groups, List.getElem_map, hPairsGet i j]
        exact hdartSum G c hP orient i j
      have hregs_len_le : regs1.length ≤
          (evalSLPRegs Empty.elim consts (scal.1 ++ matRes.1)).length := by
        rw [evalSLPRegs_append, evalSLPRegs_length Empty.elim regs1 matRes.1]; omega
      have hMatLen' : matRes.2.length = groups.length := by
        dsimp only [matRes]; rw [← hregs1_len]; exact hMatLen
      have hMatLt' : ∀ r ∈ matRes.2, r < (evalSLPRegs Empty.elim regs1 matRes.1).length := by
        dsimp only [matRes]; rw [← hregs1_len]; exact hMatLt
      have hacc_val : (evalSLPRegs Empty.elim consts (scal.1 ++ matRes.1)).getD scal.2 0 =
          (1 / 4 : ℂ) ^ n * (2 * (x - 1)) ^ m := by
        rw [evalSLPRegs_append, evalSLPRegs_getD_prefix Empty.elim regs1 matRes.1 hScal_acc_lt]
        exact hScal_val
      have hGen' : verifyGenusZero G' c' = true := verifyGenusZero_fisherExpand hP
      obtain ⟨hrot', hnum'⟩ := (verifyGenusZero_eq_true_iff G' c').mp hGen'
      have hkast : IsKasteleynOrientation (decode G' c' hrot')
          (fun e => orient.getD e.val false) :=
        isKasteleynOrientation_kasteleynOrient hrot'
      have hpf := pfaffian_kasteleyn_eq (K := ℂ) (decode G' c' hrot')
        (fisherExpandGraph_nodup G c) (fisherExpandGraph_decl hP)
        (fisherExpandGraph_noLoop hP) hnum' (fisherExpandGraph_vertices_len hP.1 c)
        hkast (fun e => if e.val < m then wSpoke else 1) (fisherAllSpokes hP)
      have href := fisherRefSignBool_eq hP orient
      have href_c : (if fisherRefSignBool G c orient then (-1 : ℂ) else 1) =
          (edgeMatchSign (fisherExpandGraph_nodup G c) (fisherExpandGraph_decl hP)
            (fisherExpandGraph_noLoop hP) (fisherExpandGraph_vertices_len hP.1 c)
            (fun e => orient.getD e.val false) (fisherAllSpokes hP) : ℂ) := by
        rw [← href]; split_ifs <;> simp
      have hsign_sq : (if fisherRefSignBool G c orient then (-1 : ℂ) else 1) *
          (if fisherRefSignBool G c orient then (-1 : ℂ) else 1) = 1 := by
        split_ifs <;> ring
      dsimp only [compileFKT]
      rw [ite_eq_left hp]
      refine ⟨⟨by rw [hMatLen']; simp [groups, hPairsLen, m],
          fun r hr => by rw [evalSLPRegs_append]; exact hMatLt' r hr,
          lt_of_lt_of_le hScal_acc_lt hregs_len_le,
          by rw [hMatEq]; exact isSkewSym_kasteleynMat _ (fisherExpandGraph_noLoop hP) _ _⟩, ?_⟩
      rw [hol3Plane_of_isPlaneReg3 hP, hol3Raw_diag_eq_matchSum x hx1 hP, hacc_val, hMatEq, hpf,
        ← href_c]
      calc (1 / 4 : ℂ) ^ n * (2 * (x - 1)) ^ m *
            ∑ M : EdgePerfMatch G', ∏ e ∈ M.val, (if e.val < m then wSpoke else 1)
          = ((if fisherRefSignBool G c orient then (-1 : ℂ) else 1) *
              (if fisherRefSignBool G c orient then (-1 : ℂ) else 1)) *
            ((1 / 4 : ℂ) ^ n * (2 * (x - 1)) ^ m) *
            ∑ M : EdgePerfMatch G', ∏ e ∈ M.val, (if e.val < m then wSpoke else 1) := by
              rw [hsign_sq, one_mul]
        _ = (if fisherRefSignBool G c orient then (-1 : ℂ) else 1) *
            ((1 / 4 : ℂ) ^ n * (2 * (x - 1)) ^ m) *
            ((if fisherRefSignBool G c orient then (-1 : ℂ) else 1) *
              ∑ M : EdgePerfMatch G', ∏ e ∈ M.val, (if e.val < m then wSpoke else 1)) := by ring
    · have hnotP : ¬ IsPlaneReg3 p := fun h =>
        hp ((isPlaneReg3Bool_eq_true_iff p).mpr h)
      dsimp only [compileFKT]
      rw [ite_eq_right hp]
      refine ⟨⟨rfl, by simp, by simp [consts],
        ⟨(fun i => nomatch i), (fun i _ => nomatch i)⟩⟩, ?_⟩
      simp [hol3Plane_of_not_isPlaneReg3 hnotP, consts]
  exact BSSPolyTime.of_slp_pfaffian consts hconsts0 hconsts_pos compileFKT
    computableInPolyTime_compileFKT (fun p => (hMain p).1) (fun p => (hMain p).2)

end Papers.arxiv_1001_0464
