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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Holant Problems on 3-Regular Multigraphs, Planar Grids, and Coordinate Transformation

Formalizes the core Holant definitions of Kowalczyk and Cai (`arXiv:1001.0464`, Sections 2–4):

* Symmetric complex signatures `SymSig k`, including binary edge signatures `[a, 1, b]`,
  general symmetric binary `[x, y, z]`, unary `[x, y]`, and ternary equality `=_3 = [1, 0, 0, 1]`.
* 3-regular multigraphs (`IsReg3Graph`) and planar embedded 3-regular multigraphs
  (`IsPlaneReg3` via `Cslib.Complexity.Graph.RotationCertificate.verifyGenusZero`), with loops
  and parallel edges fully supported.
* `hol3 a b G` (`Hol(a, b) = #[a, 1, b] | [1, 0, 0, 1]`) and `hol3Plane a b`, proved equal to the
  bipartite Holant partition function on the edge-vertex incidence subdivision grid
  (`hol3Raw_eq_bipHolant`).
* Labeled 3-regular Holant grids (`LabeledReg3Grid`) supporting mixed binary and unary signatures
  for interpolation reductions, together with planar pin-graph embeddings (`pinGraph`).
* **Lemma `transform`** (`Kowalczyk.tex:935-943`): for every 3-regular multigraph `G`,
  `hol3 a b G` is a fixed bivariate integer polynomial in `X = a * b` and `Y = a³ + b³`.
* **Holographic transformation** (`hol3_holographic_transform`): exact invariance of the 3-regular
  bipartite Holant under invertible `2 × 2` basis changes `T`.

## Main definitions

* `Papers.«arxiv-1001.0464».SymSig`, `edgeSig`, `binSig`, `unarySig`, `eqSig`, `eq3Sig`.
* `Papers.«arxiv-1001.0464».IsReg3Graph`, `IsPlaneReg3`, `hol3`, `hol3Plane`.
* `Papers.«arxiv-1001.0464».LabeledReg3Grid`, `encLabeledReg3Grid`, `hol3Labeled`,
  `hol3LabeledPlane`.

## Main results

* `Papers.«arxiv-1001.0464».handshaking_reg3`: `2 * |E| = 3 * |V|` for 3-regular multigraphs.
* `Papers.«arxiv-1001.0464».hol3Raw_eq_bipHolant`: equivalence between vertex-assignment sum and
  edge-assignment bipartite Holant on the subdivision grid.
* `Papers.«arxiv-1001.0464».lemma_transform`: `hol3 a b G = P(a * b, a³ + b³)` for an explicit
  integer polynomial `P`.
* `Papers.«arxiv-1001.0464».hol3_eq_of_XY_eq`: `Hol(a₁, b₁) = Hol(a₂, b₂)` whenever
  `a₁ b₁ = a₂ b₂` and `a₁³ + b₁³ = a₂³ + b₂³`.
* `Papers.«arxiv-1001.0464».hol3_holographic_transform`: `2 × 2` holographic invariance.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM

/-! ### Symmetric Signatures -/

/-- A symmetric Boolean signature of arity `k`, indexed by Hamming weight `0, …, k`. -/
abbrev SymSig (k : ℕ) : Type := Fin (k + 1) → ℂ

/-- Evaluate a symmetric signature `f` on a tuple `xs : Fin k → Bool` by Hamming weight. -/
@[expose] def SymSig.eval {k : ℕ} (f : SymSig k) (xs : Fin k → Bool) : ℂ :=
  f ⟨(Finset.univ.filter fun i : Fin k => xs i = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Symmetric binary edge signature `[a, 1, b]`. -/
@[expose] def edgeSig (a b : ℂ) : SymSig 2 := ![a, 1, b]

@[simp] theorem edgeSig_zero (a b : ℂ) : edgeSig a b 0 = a := rfl
@[simp] theorem edgeSig_one (a b : ℂ) : edgeSig a b 1 = 1 := rfl
@[simp] theorem edgeSig_two (a b : ℂ) : edgeSig a b 2 = b := rfl

/-- General symmetric binary signature `[x, y, z]`. -/
@[expose] def binSig (x y z : ℂ) : SymSig 2 := ![x, y, z]

/-- Unary signature `[x, y]`. -/
@[expose] def unarySig (x y : ℂ) : SymSig 1 := ![x, y]

/-- `k`-ary equality signature `=_k = [1, 0, …, 0, 1]`. -/
@[expose] def eqSig (k : ℕ) : SymSig k :=
  fun w => if w.val = 0 ∨ w.val = k then 1 else 0

/-- Ternary equality recognizer `=_3 = [1, 0, 0, 1]`. -/
abbrev eq3Sig : SymSig 3 := eqSig 3

/-- Direct evaluation of a symmetric binary signature `[x, y, z]` on two Booleans. -/
@[expose] def edgeWeight (x y z : ℂ) (b₁ b₂ : Bool) : ℂ :=
  match b₁, b₂ with
  | false, false => x
  | false, true => y
  | true, false => y
  | true, true => z

@[simp] theorem edgeWeight_false_false (x y z : ℂ) : edgeWeight x y z false false = x := rfl
@[simp] theorem edgeWeight_false_true (x y z : ℂ) : edgeWeight x y z false true = y := rfl
@[simp] theorem edgeWeight_true_false (x y z : ℂ) : edgeWeight x y z true false = y := rfl
@[simp] theorem edgeWeight_true_true (x y z : ℂ) : edgeWeight x y z true true = z := rfl

/-- Direct evaluation of a unary signature `[x, y]` on one Boolean. -/
@[expose] def unaryWeight (x y : ℂ) (b : Bool) : ℂ :=
  if b then y else x

@[simp] theorem unaryWeight_false (x y : ℂ) : unaryWeight x y false = x := rfl
@[simp] theorem unaryWeight_true (x y : ℂ) : unaryWeight x y true = y := rfl

theorem unaryWeight_one_one (b : Bool) : unaryWeight 1 1 b = 1 := by
  cases b <;> rfl

theorem binSig_eval_eq_edgeWeight (x y z : ℂ) (b₁ b₂ : Bool) :
    (binSig x y z).eval ![b₁, b₂] = edgeWeight x y z b₁ b₂ := by
  cases b₁ <;> cases b₂ <;>
    simp only [SymSig.eval, binSig, edgeWeight, Finset.card_filter, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    simp

theorem unarySig_eval_eq_unaryWeight (x y : ℂ) (b : Bool) :
    (unarySig x y).eval ![b] = unaryWeight x y b := by
  cases b <;> simp [SymSig.eval, unarySig, unaryWeight]

theorem edgeWeight_comm (x y z : ℂ) (b₁ b₂ : Bool) :
    edgeWeight x y z b₁ b₂ = edgeWeight x y z b₂ b₁ := by
  cases b₁ <;> cases b₂ <;> rfl

theorem edgeWeight_not (x y z : ℂ) (b₁ b₂ : Bool) :
    edgeWeight x y z (!b₁) (!b₂) = edgeWeight z y x b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

theorem eqSig_eval_eq_ite {k : ℕ} (xs : Fin k → Bool) :
    (eqSig k).eval xs = if ∃ c : Bool, ∀ i, xs i = c then 1 else 0 := by
  unfold SymSig.eval eqSig
  by_cases hallF : ∀ i, xs i = false
  · have hcard : (Finset.univ.filter fun i : Fin k => xs i = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp [hallF i]
    have hex : ∃ c : Bool, ∀ i, xs i = c := ⟨false, hallF⟩
    simp [hcard, hex]
  · by_cases hallT : ∀ i, xs i = true
    · have hcard : (Finset.univ.filter fun i : Fin k => xs i = true).card = k := by
        simp [hallT]
      have hex : ∃ c : Bool, ∀ i, xs i = c := ⟨true, hallT⟩
      simp [hcard, hex]
    · have hne0 : (Finset.univ.filter fun i : Fin k => xs i = true).card ≠ 0 := by
        intro hc
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
        apply hallF
        intro i
        have hi := hc (Finset.mem_univ i)
        cases h : xs i
        · rfl
        · exact absurd h hi
      have hnek : (Finset.univ.filter fun i : Fin k => xs i = true).card ≠ k := by
        intro hc
        apply hallT
        intro i
        have hsub : Finset.univ.filter (fun i : Fin k => xs i = true) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hc])
        have hmem : i ∈ Finset.univ.filter (fun i : Fin k => xs i = true) :=
          hsub.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      have hno : ¬ ∃ c : Bool, ∀ i, xs i = c := by
        rintro ⟨c, hc⟩
        cases c
        · exact hallF hc
        · exact hallT hc
      simp [hne0, hnek, hno]

/-! ### 3-Regular Multigraphs and Planar 3-Regular Multigraphs -/

/-- Dart-incidence degree of vertex `v` in multigraph `G` (a self-loop `(v, v)` contributes `2`). -/
@[expose] def vertDeg (G : Graph) (v : ℕ) : ℕ :=
  (G.edges.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum

@[simp]
theorem vertDeg_nil (vs : List ℕ) (v : ℕ) : vertDeg ⟨vs, []⟩ v = 0 := rfl

theorem vertDeg_cons (vs : List ℕ) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    vertDeg ⟨vs, e :: es⟩ v =
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) + vertDeg ⟨vs, es⟩ v := rfl

theorem vertDeg_append (vs : List ℕ) (es₁ es₂ : List (ℕ × ℕ)) (v : ℕ) :
    vertDeg ⟨vs, es₁ ++ es₂⟩ v = vertDeg ⟨vs, es₁⟩ v + vertDeg ⟨vs, es₂⟩ v := by
  simp [vertDeg]

theorem vertDeg_congr_edges {G₁ G₂ : Graph} (h : G₁.edges = G₂.edges) (v : ℕ) :
    vertDeg G₁ v = vertDeg G₂ v := by
  simp [vertDeg, h]

theorem vertDeg_eq_sum_edges (G : Graph) (v : ℕ) :
    vertDeg G v =
      (G.edges.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum := rfl

theorem vertDeg_eq_zero_of_forall {G : Graph} {v : ℕ} (h : ∀ e ∈ G.edges, e.1 ≠ v ∧ e.2 ≠ v) :
    vertDeg G v = 0 := by
  rw [vertDeg_eq_sum_edges, List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2⟩ := h e he
  simp [h1, h2]

/-- `G` is a valid 3-regular multigraph: distinct declared vertices, all edge endpoints declared,
and every declared vertex has dart-incidence degree `3`. -/
@[expose] def IsReg3Graph (G : Graph) : Prop :=
  G.vertices.Nodup ∧
    (∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
    (∀ v ∈ G.vertices, vertDeg G v = 3)

/-- Executable Boolean decision procedure for `IsReg3Graph G`. -/
@[expose] def isReg3GraphBool (G : Graph) : Bool :=
  (G.vertices.all fun v => decide (G.vertices.count v = 1)) &&
    (G.edges.all fun e =>
      (G.vertices.any fun u => decide (u = e.1)) &&
        (G.vertices.any fun u => decide (u = e.2))) &&
    (G.vertices.all fun v => decide (vertDeg G v = 3))

theorem isReg3GraphBool_eq_true_iff (G : Graph) :
    isReg3GraphBool G = true ↔ IsReg3Graph G := by
  simp only [isReg3GraphBool, IsReg3Graph, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, exists_eq_right, and_assoc]
  constructor
  · rintro ⟨hnod, hend, hdeg⟩
    refine ⟨List.nodup_iff_count_le_one.mpr fun a => ?_, hend, hdeg⟩
    by_cases ha : a ∈ G.vertices
    · exact le_of_eq (hnod a ha)
    · simp [List.count_eq_zero.mpr ha]
  · rintro ⟨hnod, hend, hdeg⟩
    refine ⟨fun v hv => ?_, hend, hdeg⟩
    have h1 := List.nodup_iff_count_le_one.mp hnod v
    have h2 := List.count_pos_iff.mpr hv
    omega

/-- Counting occurrences of `v` in `G.vertices` is polynomial-time. -/
theorem computableInPolyTime_vertDeg :
    ComputableInPolyTime (fun p : Graph × ℕ => vertDeg p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  unfold vertDeg
  have h1 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.edges.countP (fun e => decide (e.1 = p.2)))
      (encPair encGraph encNat) encUnary := by
    have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1.edges)
        (encPair encGraph encNat) (encList (encPair encNat encNat)) := by fun_prop
    refine ComputableInPolyTime.countPWithInput hG ?_
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.edges.countP (fun e => decide (e.2 = p.2)))
      (encPair encGraph encNat) encUnary := by
    have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1.edges)
        (encPair encGraph encNat) (encList (encPair encNat encNat)) := by fun_prop
    refine ComputableInPolyTime.countPWithInput hG ?_
    fun_prop
  have hsum := ComputableInPolyTime.unary_add.comp (h1.prod h2)
  convert hsum using 1
  funext ⟨G, v⟩
  dsimp only [Function.comp_apply]
  induction G.edges with
  | nil => simp
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      have ha : (if e.1 = v then 1 else 0) = (if decide (e.1 = v) then 1 else 0) := by
        by_cases h : e.1 = v <;> simp [h]
      have hb : (if e.2 = v then 1 else 0) = (if decide (e.2 = v) then 1 else 0) := by
        by_cases h : e.2 = v <;> simp [h]
      omega

/-- Testing whether a multigraph is 3-regular is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isReg3GraphBool :
    ComputableInPolyTime isReg3GraphBool encGraph encBool := by
  unfold isReg3GraphBool
  have hCount : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.count p.2)
      (encPair encGraph encNat) encUnary :=
    ComputableInPolyTime.countWithInput
      (encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd encGraph encNat)
  have hNodup : ComputableInPolyTime
      (fun G : Graph => G.vertices.all fun v => decide (G.vertices.count v = 1))
      encGraph encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_eq' hCount (ComputableInPolyTime.const 1)
  have hEnd : ComputableInPolyTime
      (fun G : Graph => G.edges.all fun e =>
        (G.vertices.any fun u => decide (u = e.1)) &&
          (G.vertices.any fun u => decide (u = e.2)))
      encGraph encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hV : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.vertices)
        (encPair encGraph (encPair encNat encNat)) (encList encNat) := by fun_prop
    have ha : ComputableInPolyTime
        (fun p : Graph × (ℕ × ℕ) => p.1.vertices.any fun u => decide (u = p.2.1))
        (encPair encGraph (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput hV ?_
      fun_prop
    have hb : ComputableInPolyTime
        (fun p : Graph × (ℕ × ℕ) => p.1.vertices.any fun u => decide (u = p.2.2))
        (encPair encGraph (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput hV ?_
      fun_prop
    exact ComputableInPolyTime.bool_and.comp (ha.prod hb)
  have hDeg : ComputableInPolyTime
      (fun G : Graph => G.vertices.all fun v => decide (vertDeg G v = 3))
      encGraph encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_eq' computableInPolyTime_vertDeg
      (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hNodup.prod hEnd)).prod hDeg)

/-- Handshaking identity on any multigraph with distinct declared vertices and declared
endpoints. -/
theorem sum_vertDeg_eq_two_mul_edges (G : Graph) (hnod : G.vertices.Nodup)
    (hend : ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) :
    (G.vertices.map (vertDeg G)).sum = 2 * G.edges.length := by
  have hsum : ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) →
      (G.vertices.map fun v =>
        (es.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum).sum =
        2 * es.length := by
    intro es hes
    induction es with
    | nil => simp
    | cons e es ih =>
        have h1 : ∀ v, (List.map (fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))
            (e :: es)).sum =
            ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) +
            (es.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum := by
          intro v; simp
        have hsplit : ∀ (vs : List ℕ) (f g : ℕ → ℕ),
            (vs.map fun v => f v + g v).sum = (vs.map f).sum + (vs.map g).sum := by
          intro vs f g
          induction vs with
          | nil => simp
          | cons x xs ihx => simp [ihx]; omega
        have hind : ∀ (u : ℕ), u ∈ G.vertices →
            (G.vertices.map fun v => if u = v then 1 else 0).sum = 1 := by
          intro u hu
          have hgen : ∀ (vs : List ℕ), vs.Nodup →
              (vs.map fun v => if u = v then 1 else 0).sum = if u ∈ vs then 1 else 0 := by
            intro vs hvs
            induction vs with
            | nil => simp
            | cons x xs ihxs =>
                rw [List.nodup_cons] at hvs
                simp only [List.map_cons, List.sum_cons, ihxs hvs.2, List.mem_cons]
                by_cases hux : u = x
                · subst hux; simp [hvs.1]
                · simp [hux]
          rw [hgen G.vertices hnod, ite_eq_left hu]
        simp_rw [h1]
        rw [hsplit, hsplit,
          hind e.1 (hes e (List.mem_cons_self ..)).1,
          hind e.2 (hes e (List.mem_cons_self ..)).2,
          ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))]
        simp only [List.length_cons]
        omega
  exact hsum G.edges hend

/-- **Handshaking lemma for 3-regular multigraphs**: `2 * |E| = 3 * |V|`, so `|V|` is even. -/
theorem handshaking_reg3 {G : Graph} (hG : IsReg3Graph G) :
    2 * G.edges.length = 3 * G.vertices.length := by
  have h1 := sum_vertDeg_eq_two_mul_edges G hG.1 hG.2.1
  have h2 : (G.vertices.map (vertDeg G)).sum = 3 * G.vertices.length := by
    have hmap : G.vertices.map (vertDeg G) = List.replicate G.vertices.length 3 := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < G.vertices.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_replicate]
        exact hG.2.2 G.vertices[i] (List.getElem_mem hi')
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  omega

/-- Planar embedded 3-regular multigraph: 3-regular plus an accepted genus-zero rotation
certificate (`Cslib.Complexity.Graph.RotationCertificate.verifyGenusZero`). -/
@[expose] def IsPlaneReg3 (p : Graph × RotationCertificate) : Prop :=
  IsReg3Graph p.1 ∧ RotationCertificate.verifyGenusZero p.1 p.2 = true

/-- Executable Boolean decision procedure for `IsPlaneReg3`. -/
@[expose] def isPlaneReg3Bool (p : Graph × RotationCertificate) : Bool :=
  isReg3GraphBool p.1 && RotationCertificate.verifyGenusZero p.1 p.2

theorem isPlaneReg3Bool_eq_true_iff (p : Graph × RotationCertificate) :
    isPlaneReg3Bool p = true ↔ IsPlaneReg3 p := by
  simp [isPlaneReg3Bool, IsPlaneReg3, isReg3GraphBool_eq_true_iff]

/-- Testing `IsPlaneReg3` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isPlaneReg3Bool :
    ComputableInPolyTime isPlaneReg3Bool encGraphRotationCertificate encBool := by
  unfold isPlaneReg3Bool
  have h1 : ComputableInPolyTime (fun p : Graph × RotationCertificate => isReg3GraphBool p.1)
      encGraphRotationCertificate encBool :=
    computableInPolyTime_isReg3GraphBool.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime
      (fun p : Graph × RotationCertificate => RotationCertificate.verifyGenusZero p.1 p.2)
      encGraphRotationCertificate encBool :=
    RotationCertificate.computableInPolyTime_verifyGenusZero
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-! ### `Hol(a, b)` Partition Function and Equivalence to Bipartite Holant -/

/-- Look up the Boolean assignment of vertex label `v` in a vertex-indexed assignment `σ`. -/
@[expose] def assignAt (G : Graph) (σ : Fin G.vertices.length → Bool) (v : ℕ) : Bool :=
  let idx := G.vertices.idxOf v
  if h : idx < G.vertices.length then σ ⟨idx, h⟩ else false

theorem assignAt_getElem (G : Graph) (hnod : G.vertices.Nodup) (σ : Fin G.vertices.length → Bool)
    (i : Fin G.vertices.length) : assignAt G σ G.vertices[i.val] = σ i := by
  unfold assignAt
  have hidx : G.vertices.idxOf G.vertices[i.val] = i.val :=
    List.Nodup.idxOf_getElem hnod i.val i.isLt
  simp [hidx]

theorem assignAt_eq_of_lt (G : Graph) (σ : Fin G.vertices.length → Bool) (v : ℕ)
    (h : G.vertices.idxOf v < G.vertices.length) :
    assignAt G σ v = σ ⟨G.vertices.idxOf v, h⟩ := by
  simp [assignAt, h]

theorem assignAt_of_not_mem (G : Graph) (σ : Fin G.vertices.length → Bool) (v : ℕ)
    (hv : v ∉ G.vertices) : assignAt G σ v = false := by
  have hge : ¬ G.vertices.idxOf v < G.vertices.length := by
    rw [List.idxOf_lt_length_iff]; exact hv
  simp [assignAt, hge]

/-- Raw partition function of a symmetric binary signature `[x, y, z]` on a multigraph `G` with
equality constraints at every vertex. -/
@[expose] def hol3Raw (x y z : ℂ) (G : Graph) : ℂ :=
  ∑ σ : Fin G.vertices.length → Bool,
    ∏ e : Fin G.edges.length,
      edgeWeight x y z (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2)

theorem hol3Raw_eq_sum (x y z : ℂ) (G : Graph) :
    hol3Raw x y z G =
      ∑ σ : Fin G.vertices.length → Bool,
        ∏ e : Fin G.edges.length,
          edgeWeight x y z (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2) := rfl

/-- **`Hol(a, b) = #[a, 1, b] | [1, 0, 0, 1]`** on general 3-regular multigraphs (0 outside
`IsReg3Graph`). -/
@[expose] noncomputable def hol3 (a b : ℂ) (G : Graph) : ℂ :=
  let _ := Classical.propDecidable
  if IsReg3Graph G then hol3Raw a 1 b G else 0

theorem hol3_of_isReg3Graph {a b : ℂ} {G : Graph} (h : IsReg3Graph G) :
    hol3 a b G = hol3Raw a 1 b G := by
  simp [hol3, h]

theorem hol3_of_not_isReg3Graph {a b : ℂ} {G : Graph} (h : ¬ IsReg3Graph G) :
    hol3 a b G = 0 := by
  simp [hol3, h]

/-- **Planar `Hol(a, b)`** on planar embedded 3-regular multigraphs (`IsPlaneReg3`). -/
@[expose] noncomputable def hol3Plane (a b : ℂ) (p : Graph × RotationCertificate) : ℂ :=
  let _ := Classical.propDecidable
  if IsPlaneReg3 p then hol3Raw a 1 b p.1 else 0

theorem hol3Plane_of_isPlaneReg3 {a b : ℂ} {p : Graph × RotationCertificate} (h : IsPlaneReg3 p) :
    hol3Plane a b p = hol3Raw a 1 b p.1 := by
  simp [hol3Plane, h]

theorem hol3Plane_of_not_isPlaneReg3 {a b : ℂ} {p : Graph × RotationCertificate}
    (h : ¬ IsPlaneReg3 p) : hol3Plane a b p = 0 := by
  simp [hol3Plane, h]

private theorem dart_vertex_false (G : Graph) (i : Fin G.edges.length) :
    Dart.vertex (G := G) (i, false) = G.edges[i.val].1 := by
  simp [Dart.vertex, Graph.edgeEndpoint]

private theorem dart_vertex_true (G : Graph) (i : Fin G.edges.length) :
    Dart.vertex (G := G) (i, true) = G.edges[i.val].2 := by
  simp [Dart.vertex, Graph.edgeEndpoint]

/-- Bipartite Holant on the edge-vertex incidence subdivision of `G`: summing over ALL dart
assignments `τ : Dart G → Bool`, each edge contributes
`edgeWeight x y z (τ (e, false)) (τ (e, true))` and each vertex `v` contributes `1` if all darts
incident to `v` agree (and `0` otherwise). -/
@[expose] noncomputable def bipHolantSubdiv (x y z : ℂ) (G : Graph) : ℂ :=
  ∑ τ : Dart G → Bool,
    (∏ e : Fin G.edges.length, edgeWeight x y z (τ (e, false)) (τ (e, true))) *
      (∏ v : Fin G.vertices.length,
        if ∃ c : Bool, ∀ d : Dart G, d.vertex = G.vertices[v.val] → τ d = c then 1 else 0)

/-- Exact equivalence between the vertex-assignment sum `hol3Raw x y z G` and the full
edge-assignment bipartite Holant `bipHolantSubdiv x y z G` on any 3-regular multigraph. -/
theorem hol3Raw_eq_bipHolantSubdiv (x y z : ℂ) {G : Graph} (hG : IsReg3Graph G) :
    hol3Raw x y z G = bipHolantSubdiv x y z G := by
  classical
  unfold hol3Raw bipHolantSubdiv
  let φ : (Fin G.vertices.length → Bool) → (Dart G → Bool) :=
    fun σ d => assignAt G σ d.vertex
  have hexDart : ∀ v : Fin G.vertices.length, ∃ d : Dart G, d.vertex = G.vertices[v.val] := by
    intro v
    have hdeg := hG.2.2 G.vertices[v.val] (List.getElem_mem v.isLt)
    by_contra hnone
    push Not at hnone
    have hzero : vertDeg G G.vertices[v.val] = 0 := by
      unfold vertDeg
      apply List.sum_eq_zero
      intro k hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have h1 : G.edges[i].1 ≠ G.vertices[v.val] := by
        simpa [dart_vertex_false G ⟨i, hi⟩] using hnone (⟨i, hi⟩, false)
      have h2 : G.edges[i].2 ≠ G.vertices[v.val] := by
        simpa [dart_vertex_true G ⟨i, hi⟩] using hnone (⟨i, hi⟩, true)
      simp [h1, h2]
    omega
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ h
    funext v
    obtain ⟨d, hd⟩ := hexDart v
    have hd_eq := congrFun h d
    simp only [φ, hd, assignAt_getElem G hG.1] at hd_eq
    exact hd_eq
  have hvalid : ∀ τ : Dart G → Bool,
      (∏ v : Fin G.vertices.length,
        if ∃ c : Bool, ∀ d : Dart G, d.vertex = G.vertices[v.val] → τ d = c then 1 else 0) =
      if ∃ σ, φ σ = τ then (1 : ℂ) else 0 := by
    intro τ
    by_cases hall : ∀ v : Fin G.vertices.length,
        ∃ c : Bool, ∀ d : Dart G, d.vertex = G.vertices[v.val] → τ d = c
    · have hprod : (∏ v : Fin G.vertices.length,
          if ∃ c : Bool, ∀ d : Dart G, d.vertex = G.vertices[v.val] → τ d = c then (1 : ℂ)
          else 0) = 1 :=
        Finset.prod_eq_one fun v _ => by rw [ite_eq_left (hall v)]
      have hmem : ∃ σ, φ σ = τ := by
        choose σ hσ using hall
        refine ⟨σ, funext fun d => ?_⟩
        have hdv : d.vertex ∈ G.vertices := by
          rcases d with ⟨⟨i, hi⟩, b⟩
          have he := hG.2.1 G.edges[i] (List.getElem_mem hi)
          cases b
          · simpa [dart_vertex_false G ⟨i, hi⟩] using he.1
          · simpa [dart_vertex_true G ⟨i, hi⟩] using he.2
        obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hdv
        dsimp only [φ]
        rw [← hvk, assignAt_getElem G hG.1 σ ⟨k, hk⟩]
        exact (hσ ⟨k, hk⟩ d hvk.symm).symm
      rw [hprod, ite_eq_left hmem]
    · rw [not_forall] at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hprod : (∏ v : Fin G.vertices.length,
          if ∃ c : Bool, ∀ d : Dart G, d.vertex = G.vertices[v.val] → τ d = c then (1 : ℂ)
          else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by rw [ite_eq_right hv₀])
      have hnotmem : ¬ ∃ σ, φ σ = τ := by
        rintro ⟨σ, rfl⟩
        apply hv₀
        exact ⟨σ v₀, fun d hd => by simp [φ, hd, assignAt_getElem G hG.1]⟩
      rw [hprod, ite_eq_right hnotmem]
  simp_rw [hvalid]
  calc ∑ σ : Fin G.vertices.length → Bool,
        ∏ e : Fin G.edges.length,
          edgeWeight x y z (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2)
      = ∑ σ : Fin G.vertices.length → Bool,
          (∏ e : Fin G.edges.length, edgeWeight x y z (φ σ (e, false)) (φ σ (e, true))) * 1 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_one]
        refine Finset.prod_congr rfl fun e _ => ?_
        simp only [φ, dart_vertex_false, dart_vertex_true]
    _ = ∑ τ ∈ Finset.univ.image φ,
          (∏ e : Fin G.edges.length, edgeWeight x y z (τ (e, false)) (τ (e, true))) * 1 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    _ = ∑ τ : Dart G → Bool,
          (∏ e : Fin G.edges.length, edgeWeight x y z (τ (e, false)) (τ (e, true))) *
            (if ∃ σ, φ σ = τ then 1 else 0) := by
        symm
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter (p := fun τ => ∃ σ, φ σ = τ)]
        have hflt : Finset.univ.filter (fun τ => ∃ σ, φ σ = τ) = Finset.univ.image φ := by
          ext τ; simp
        rw [hflt]

/-! ### Labeled 3-Regular Holant Grids (Mixed Binary and Unary Signatures) -/

/-- A 3-regular multigraph grid where edges carry binary signature tags (`edgeLabels`) and
vertices carry attached unary signature pins (`unaryPins`). -/
@[ext]
structure LabeledReg3Grid where
  /-- Underlying multigraph. -/
  graph : Graph
  /-- Binary signature index for each listed edge (`0` denotes the base signature `[a, 1, b]`). -/
  edgeLabels : List ℕ
  /-- Attached unary pins `(vertex, unaryTag)`. -/
  unaryPins : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `LabeledReg3Grid`. -/
enc_structure encLabeledReg3Grid : LabeledReg3Grid where
  graph : encGraph,
  edgeLabels : (encList encNat),
  unaryPins : (encList (encPair encNat encNat))

@[fun_prop]
theorem LabeledReg3Grid.graph_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → LabeledReg3Grid} (hf : ComputableInPolyTime f encA encLabeledReg3Grid) :
    ComputableInPolyTime (fun x => (f x).graph) encA encGraph :=
  encLabeledReg3Grid_graph_polyTime hf

@[fun_prop]
theorem LabeledReg3Grid.edgeLabels_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → LabeledReg3Grid} (hf : ComputableInPolyTime f encA encLabeledReg3Grid) :
    ComputableInPolyTime (fun x => (f x).edgeLabels) encA (encList encNat) :=
  encLabeledReg3Grid_edgeLabels_polyTime hf

@[fun_prop]
theorem LabeledReg3Grid.unaryPins_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → LabeledReg3Grid} (hf : ComputableInPolyTime f encA encLabeledReg3Grid) :
    ComputableInPolyTime (fun x => (f x).unaryPins) encA (encList (encPair encNat encNat)) :=
  encLabeledReg3Grid_unaryPins_polyTime hf

@[fun_prop]
theorem LabeledReg3Grid.mk_polyTime {α : Type} {encA : α ↪ List Bool}
    {f₁ : α → Graph} {f₂ : α → List ℕ} {f₃ : α → List (ℕ × ℕ)}
    (h₁ : ComputableInPolyTime f₁ encA encGraph)
    (h₂ : ComputableInPolyTime f₂ encA (encList encNat))
    (h₃ : ComputableInPolyTime f₃ encA (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => LabeledReg3Grid.mk (f₁ x) (f₂ x) (f₃ x)) encA
      encLabeledReg3Grid :=
  encLabeledReg3Grid_mk_polyTime h₁ h₂ h₃

/-- Number of unary pins attached to vertex `v`. -/
@[expose] def pinDeg (G : LabeledReg3Grid) (v : ℕ) : ℕ :=
  G.unaryPins.countP fun p => decide (p.1 = v)

@[simp]
theorem pinDeg_nil (g : Graph) (els : List ℕ) (v : ℕ) : pinDeg ⟨g, els, []⟩ v = 0 := rfl

theorem pinDeg_cons (g : Graph) (els : List ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (v : ℕ) :
    pinDeg ⟨g, els, p :: ps⟩ v = (if p.1 = v then 1 else 0) + pinDeg ⟨g, els, ps⟩ v := by
  by_cases h : p.1 = v <;> simp [pinDeg, h, Nat.add_comm]

theorem pinDeg_append (g : Graph) (els : List ℕ) (ps₁ ps₂ : List (ℕ × ℕ)) (v : ℕ) :
    pinDeg ⟨g, els, ps₁ ++ ps₂⟩ v = pinDeg ⟨g, els, ps₁⟩ v + pinDeg ⟨g, els, ps₂⟩ v := by
  simp [pinDeg, List.countP_append]

theorem pinDeg_congr_unaryPins {G₁ G₂ : LabeledReg3Grid} (h : G₁.unaryPins = G₂.unaryPins)
    (v : ℕ) : pinDeg G₁ v = pinDeg G₂ v := by
  simp [pinDeg, h]

theorem pinDeg_eq_countP (G : LabeledReg3Grid) (v : ℕ) :
    pinDeg G v = G.unaryPins.countP (fun p => decide (p.1 = v)) := rfl

theorem pinDeg_eq_zero_of_forall {G : LabeledReg3Grid} {v : ℕ}
    (h : ∀ p ∈ G.unaryPins, p.1 ≠ v) : pinDeg G v = 0 := by
  simp only [pinDeg, List.countP_eq_zero]
  intro p hp; simp [h p hp]

/-- Validity predicate for a labeled 3-regular Holant grid. -/
@[expose] def IsValidLabeledReg3Grid (G : LabeledReg3Grid) : Prop :=
  G.graph.vertices.Nodup ∧
    G.edgeLabels.length = G.graph.edges.length ∧
    (∀ e ∈ G.graph.edges, e.1 ∈ G.graph.vertices ∧ e.2 ∈ G.graph.vertices) ∧
    (∀ p ∈ G.unaryPins, p.1 ∈ G.graph.vertices) ∧
    (∀ v ∈ G.graph.vertices, vertDeg G.graph v + pinDeg G v = 3)

theorem IsValidLabeledReg3Grid.intro {G : LabeledReg3Grid}
    (h1 : G.graph.vertices.Nodup)
    (h2 : G.edgeLabels.length = G.graph.edges.length)
    (h3 : ∀ e ∈ G.graph.edges, e.1 ∈ G.graph.vertices ∧ e.2 ∈ G.graph.vertices)
    (h4 : ∀ p ∈ G.unaryPins, p.1 ∈ G.graph.vertices)
    (h5 : ∀ v ∈ G.graph.vertices, vertDeg G.graph v + pinDeg G v = 3) :
    IsValidLabeledReg3Grid G :=
  ⟨h1, h2, h3, h4, h5⟩

/-- Raw Holant evaluation of a labeled 3-regular grid against binary signature family `binSigs`
and unary signature family `unarySigs`. -/
@[expose] def hol3LabeledRaw (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (G : LabeledReg3Grid) : ℂ :=
  ∑ σ : Fin G.graph.vertices.length → Bool,
    (∏ e : Fin G.graph.edges.length,
      let f := binSigs (G.edgeLabels.getD e.val 0)
      edgeWeight (f 0) (f 1) (f 2)
        (assignAt G.graph σ G.graph.edges[e.val].1)
        (assignAt G.graph σ G.graph.edges[e.val].2)) *
    (∏ k : Fin G.unaryPins.length,
      let u := unarySigs G.unaryPins[k.val].2
      unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1))

theorem hol3LabeledRaw_eq_sum (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (G : LabeledReg3Grid) :
    hol3LabeledRaw binSigs unarySigs G =
      ∑ σ : Fin G.graph.vertices.length → Bool,
        (∏ e : Fin G.graph.edges.length,
          let f := binSigs (G.edgeLabels.getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt G.graph σ G.graph.edges[e.val].1)
            (assignAt G.graph σ G.graph.edges[e.val].2)) *
        (∏ k : Fin G.unaryPins.length,
          let u := unarySigs G.unaryPins[k.val].2
          unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1)) := rfl

/-- Guarded Holant value of a labeled 3-regular grid (`0` if invalid). -/
@[expose] noncomputable def hol3Labeled (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (G : LabeledReg3Grid) : ℂ :=
  let _ := Classical.propDecidable
  if IsValidLabeledReg3Grid G then hol3LabeledRaw binSigs unarySigs G else 0

theorem hol3Labeled_of_valid {binSigs : ℕ → SymSig 2} {unarySigs : ℕ → SymSig 1}
    {G : LabeledReg3Grid} (h : IsValidLabeledReg3Grid G) :
    hol3Labeled binSigs unarySigs G = hol3LabeledRaw binSigs unarySigs G := by
  simp [hol3Labeled, h]

theorem hol3Labeled_of_not_valid {binSigs : ℕ → SymSig 2} {unarySigs : ℕ → SymSig 1}
    {G : LabeledReg3Grid} (h : ¬ IsValidLabeledReg3Grid G) :
    hol3Labeled binSigs unarySigs G = 0 := by
  simp [hol3Labeled, h]

/-- Fresh vertex identifier allocated for the `k`-th unary pin of `G` in `pinGraph G`. -/
@[expose] def pinVert (G : LabeledReg3Grid) (k : ℕ) : ℕ :=
  G.graph.vertices.foldl max 0 + 1 + k

theorem pinVert_zero (G : LabeledReg3Grid) :
    pinVert G 0 = G.graph.vertices.foldl max 0 + 1 := rfl

theorem pinVert_eq_add (G : LabeledReg3Grid) (k : ℕ) :
    pinVert G k = G.graph.vertices.foldl max 0 + 1 + k := rfl

theorem pinVert_injective (G : LabeledReg3Grid) : Function.Injective (pinVert G) := by
  intro a b h; simp only [pinVert] at h; omega

theorem pinVert_congr_vertices {G₁ G₂ : LabeledReg3Grid}
    (h : G₁.graph.vertices = G₂.graph.vertices) (k : ℕ) :
    pinVert G₁ k = pinVert G₂ k := by
  simp [pinVert, h]

/-- Multigraph obtained from `G` by turning each unary pin `(v, tag)` into a pendant edge
`(v, pinVert G k)` of degree 1, enabling planar rotation-certificate verification. -/
@[expose] def pinGraph (G : LabeledReg3Grid) : Graph :=
  { vertices := G.graph.vertices ++ (List.range G.unaryPins.length).map (pinVert G)
    edges := G.graph.edges ++ (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) }

@[simp]
theorem pinGraph_vertices (G : LabeledReg3Grid) :
    (pinGraph G).vertices = G.graph.vertices ++ (List.range G.unaryPins.length).map (pinVert G) :=
  rfl

@[simp]
theorem pinGraph_edges (G : LabeledReg3Grid) :
    (pinGraph G).edges =
      G.graph.edges ++ (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) := rfl

/-- Planar embedded labeled 3-regular grid: valid labeled 3-regular grid paired with an accepted
genus-zero rotation certificate on `pinGraph G`. -/
@[expose] def IsPlaneLabeledReg3Grid (p : LabeledReg3Grid × RotationCertificate) : Prop :=
  IsValidLabeledReg3Grid p.1 ∧ RotationCertificate.verifyGenusZero (pinGraph p.1) p.2 = true

theorem IsPlaneLabeledReg3Grid.intro {p : LabeledReg3Grid × RotationCertificate}
    (h1 : IsValidLabeledReg3Grid p.1)
    (h2 : RotationCertificate.verifyGenusZero (pinGraph p.1) p.2 = true) :
    IsPlaneLabeledReg3Grid p :=
  ⟨h1, h2⟩

/-- Binary encoding of a planar embedded labeled 3-regular grid. -/
abbrev encPlaneLabeledReg3Grid : LabeledReg3Grid × RotationCertificate ↪ List Bool :=
  encPair encLabeledReg3Grid encRotationCertificate

theorem length_encPlaneLabeledReg3Grid (p : LabeledReg3Grid × RotationCertificate) :
    (encPlaneLabeledReg3Grid p).length =
      2 * (encLabeledReg3Grid p.1).length + 1 + (encRotationCertificate p.2).length :=
  length_encPair p

/-- Guarded planar Holant value of a labeled 3-regular grid (`0` if invalid or non-planar). -/
@[expose] noncomputable def hol3LabeledPlane (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (p : LabeledReg3Grid × RotationCertificate) : ℂ :=
  let _ := Classical.propDecidable
  if IsPlaneLabeledReg3Grid p then hol3LabeledRaw binSigs unarySigs p.1 else 0

theorem hol3LabeledPlane_of_plane {binSigs : ℕ → SymSig 2} {unarySigs : ℕ → SymSig 1}
    {p : LabeledReg3Grid × RotationCertificate} (h : IsPlaneLabeledReg3Grid p) :
    hol3LabeledPlane binSigs unarySigs p = hol3LabeledRaw binSigs unarySigs p.1 := by
  simp [hol3LabeledPlane, h]

theorem hol3LabeledPlane_of_not_plane {binSigs : ℕ → SymSig 2} {unarySigs : ℕ → SymSig 1}
    {p : LabeledReg3Grid × RotationCertificate} (h : ¬ IsPlaneLabeledReg3Grid p) :
    hol3LabeledPlane binSigs unarySigs p = 0 := by
  simp [hol3LabeledPlane, h]

/-- A plain 3-regular multigraph embeds into `LabeledReg3Grid` with all edge labels `0` and no
unary pins, preserving `hol3` identically. -/
@[expose] def ofReg3Graph (G : Graph) : LabeledReg3Grid :=
  { graph := G, edgeLabels := List.replicate G.edges.length 0, unaryPins := [] }

theorem pinGraph_ofReg3Graph (G : Graph) : pinGraph (ofReg3Graph G) = G := by
  simp [pinGraph, ofReg3Graph]

theorem isValidLabeledReg3Grid_ofReg3Graph_iff (G : Graph) :
    IsValidLabeledReg3Grid (ofReg3Graph G) ↔ IsReg3Graph G := by
  simp [IsValidLabeledReg3Grid, IsReg3Graph, ofReg3Graph, pinDeg]

theorem hol3LabeledRaw_ofReg3Graph (a b : ℂ) (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (h0 : binSigs 0 = edgeSig a b) (G : Graph) :
    hol3LabeledRaw binSigs unarySigs (ofReg3Graph G) = hol3Raw a 1 b G := by
  unfold hol3LabeledRaw hol3Raw ofReg3Graph
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hl : (List.replicate G.edges.length 0).getD e.val 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_replicate]
  rw [hl, h0]
  rfl

/-! ### Lemma `transform` (`Kowalczyk.tex:935-943`): Polynomiality in `(X, Y)` -/

/-- Recursive bivariate integer polynomial `chebSum k` in `X = MvPolynomial.X 0` and
`Y = MvPolynomial.X 1` satisfying `eval ![a*b, a³+b³] (chebSum k) = (a³)^k + (b³)^k`. -/
noncomputable def chebSum : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 2
  | 1 => MvPolynomial.X 1
  | k + 2 => MvPolynomial.X 1 * chebSum (k + 1) - MvPolynomial.X 0 ^ 3 * chebSum k

theorem eval_chebSum (a b : ℂ) (k : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) ![a * b, a ^ 3 + b ^ 3] (chebSum k) =
      (a ^ 3) ^ k + (b ^ 3) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      match k with
      | 0 => simp [chebSum]; ring
      | 1 => simp [chebSum]
      | k + 2 =>
          simp only [chebSum, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [ih (k + 1) (by omega), ih k (by omega)]
          ring

/-- For a vertex assignment `σ` on a 3-regular multigraph, the difference between the number of
`(false, false)` edges and `(true, true)` edges is divisible by `3`. -/
private theorem three_dvd_edge_diff {G : Graph} (hG : IsReg3Graph G)
    (σ : Fin G.vertices.length → Bool) :
    let e00 := (Finset.univ.filter fun e : Fin G.edges.length =>
      assignAt G σ G.edges[e.val].1 = false ∧ assignAt G σ G.edges[e.val].2 = false).card
    let e11 := (Finset.univ.filter fun e : Fin G.edges.length =>
      assignAt G σ G.edges[e.val].1 = true ∧ assignAt G σ G.edges[e.val].2 = true).card
    (e00 : ℤ) - (e11 : ℤ) = 3 *
      (((Finset.univ.filter fun v : Fin G.vertices.length => σ v = false).card : ℤ) -
        ((Finset.univ.filter fun v : Fin G.vertices.length => σ v = true).card : ℤ)) / 2 ∧
      3 ∣ Int.natAbs ((e00 : ℤ) - (e11 : ℤ)) := by
  intro e00 e11
  let e01 := (Finset.univ.filter fun e : Fin G.edges.length =>
    assignAt G σ G.edges[e.val].1 ≠ assignAt G σ G.edges[e.val].2).card
  let n0 := (Finset.univ.filter fun v : Fin G.vertices.length => σ v = false).card
  let n1 := (Finset.univ.filter fun v : Fin G.vertices.length => σ v = true).card
  -- Double-count darts with endpoint assigned `c`
  have hcount : ∀ c : Bool,
      2 * (Finset.univ.filter fun e : Fin G.edges.length =>
        assignAt G σ G.edges[e.val].1 = c ∧ assignAt G σ G.edges[e.val].2 = c).card + e01 =
      3 * (Finset.univ.filter fun v : Fin G.vertices.length => σ v = c).card := by
    intro c
    -- Sum of incidences of `c`-colored endpoints across all edges
    have hLHS : ∑ e : Fin G.edges.length,
        ((if assignAt G σ G.edges[e.val].1 = c then 1 else 0) +
          (if assignAt G σ G.edges[e.val].2 = c then 1 else 0)) =
        2 * (Finset.univ.filter fun e : Fin G.edges.length =>
          assignAt G σ G.edges[e.val].1 = c ∧ assignAt G σ G.edges[e.val].2 = c).card + e01 := by
      have hterm : ∀ e : Fin G.edges.length,
          (if assignAt G σ G.edges[e.val].1 = c then 1 else 0) +
            (if assignAt G σ G.edges[e.val].2 = c then 1 else 0) =
          (if assignAt G σ G.edges[e.val].1 = c ∧ assignAt G σ G.edges[e.val].2 = c then 2 else 0) +
            (if assignAt G σ G.edges[e.val].1 ≠ assignAt G σ G.edges[e.val].2 then 1 else 0) := by
        intro e
        cases assignAt G σ G.edges[e.val].1 <;> cases assignAt G σ G.edges[e.val].2 <;>
          cases c <;> decide
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one, mul_comm _ 2]
      rfl
    have hRHS : ∑ e : Fin G.edges.length,
        ((if assignAt G σ G.edges[e.val].1 = c then 1 else 0) +
          (if assignAt G σ G.edges[e.val].2 = c then 1 else 0)) =
        3 * (Finset.univ.filter fun v : Fin G.vertices.length => σ v = c).card := by
      -- For each vertex v, sum over edges of incidences at G.vertices[v] equals vertDeg = 3
      have hdegV : ∀ v : Fin G.vertices.length,
          ∑ e : Fin G.edges.length,
            ((if G.edges[e.val].1 = G.vertices[v.val] then 1 else 0) +
              (if G.edges[e.val].2 = G.vertices[v.val] then 1 else 0)) = 3 := by
        intro v
        have h1 : (∑ e : Fin G.edges.length,
            ((if G.edges[e.val].1 = G.vertices[v.val] then 1 else 0) +
              (if G.edges[e.val].2 = G.vertices[v.val] then 1 else 0))) =
            vertDeg G G.vertices[v.val] := by
          unfold vertDeg
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem
          · simp
          · intro i hi _; simp
        rw [h1]
        exact hG.2.2 G.vertices[v.val] (List.getElem_mem v.isLt)
      -- Each edge endpoint u ∈ G.vertices equals G.vertices[v] for a unique v : Fin |V|
      have hpt : ∀ u ∈ G.vertices,
          (if assignAt G σ u = c then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin G.vertices.length => σ v = c),
            if u = G.vertices[v.val] then 1 else 0 := by
        intro u hu
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        rw [assignAt_getElem G hG.1 σ ⟨k, hk⟩]
        have huniq : ∀ v : Fin G.vertices.length,
            G.vertices[k] = G.vertices[v.val] ↔ v = ⟨k, hk⟩ := by
          intro v
          rw [List.Nodup.getElem_inj_iff hG.1]
          exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        simp_rw [huniq]
        by_cases hσ : σ ⟨k, hk⟩ = c
        · rw [ite_eq_left hσ, Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro b _ hne; simp [hne]
          · intro hnm
            exact False.elim (hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩))
        · rw [ite_eq_right hσ, Finset.sum_eq_zero]
          intro b hb
          have hbc := (Finset.mem_filter.mp hb).2
          have hne : b ≠ ⟨k, hk⟩ := fun h => hσ (h ▸ hbc)
          simp [hne]
      calc ∑ e : Fin G.edges.length,
            ((if assignAt G σ G.edges[e.val].1 = c then 1 else 0) +
              (if assignAt G σ G.edges[e.val].2 = c then 1 else 0))
          = ∑ e : Fin G.edges.length,
              ∑ v ∈ Finset.univ.filter (fun v : Fin G.vertices.length => σ v = c),
                ((if G.edges[e.val].1 = G.vertices[v.val] then 1 else 0) +
                  (if G.edges[e.val].2 = G.vertices[v.val] then 1 else 0)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have he := hG.2.1 G.edges[e.val] (List.getElem_mem e.isLt)
            rw [hpt _ he.1, hpt _ he.2, Finset.sum_add_distrib]
        _ = ∑ v ∈ Finset.univ.filter (fun v : Fin G.vertices.length => σ v = c),
              ∑ e : Fin G.edges.length,
                ((if G.edges[e.val].1 = G.vertices[v.val] then 1 else 0) +
                  (if G.edges[e.val].2 = G.vertices[v.val] then 1 else 0)) :=
            Finset.sum_comm
        _ = ∑ _v ∈ Finset.univ.filter (fun v : Fin G.vertices.length => σ v = c), 3 :=
            Finset.sum_congr rfl fun v _ => hdegV v
        _ = 3 * (Finset.univ.filter fun v : Fin G.vertices.length => σ v = c).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hc0 := hcount false
  have hc1 := hcount true
  have hdiff : 2 * ((e00 : ℤ) - (e11 : ℤ)) = 3 * ((n0 : ℤ) - (n1 : ℤ)) := by omega
  refine ⟨by omega, ?_⟩
  have hdvd : (3 : ℤ) ∣ ((e00 : ℤ) - (e11 : ℤ)) := by
    have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have h2 : (3 : ℤ) ∣ 2 * ((e00 : ℤ) - (e11 : ℤ)) := ⟨(n0 : ℤ) - (n1 : ℤ), hdiff⟩
    exact hcop.dvd_of_dvd_mul_left h2
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)

/-- **Lemma `transform`** (`Kowalczyk.tex:935-943`):
For every 3-regular multigraph `G`, there exists a bivariate integer polynomial
`P ∈ ℤ[X, Y]` such that for all `a, b ∈ ℂ`,
`hol3 a b G = P(a * b, a³ + b³)`. -/
theorem lemma_transform {G : Graph} (hG : IsReg3Graph G) :
    ∃ P : MvPolynomial (Fin 2) ℤ, ∀ a b : ℂ,
      hol3 a b G = MvPolynomial.eval₂ (Int.castRingHom ℂ) ![a * b, a ^ 3 + b ^ 3] P := by
  classical
  -- First express the contribution of each assignment σ as a^e00(σ) * b^e11(σ)
  let e00 (σ : Fin G.vertices.length → Bool) : ℕ :=
    (Finset.univ.filter fun e : Fin G.edges.length =>
      assignAt G σ G.edges[e.val].1 = false ∧ assignAt G σ G.edges[e.val].2 = false).card
  let e11 (σ : Fin G.vertices.length → Bool) : ℕ :=
    (Finset.univ.filter fun e : Fin G.edges.length =>
      assignAt G σ G.edges[e.val].1 = true ∧ assignAt G σ G.edges[e.val].2 = true).card
  have hterm : ∀ (a b : ℂ) (σ : Fin G.vertices.length → Bool),
      (∏ e : Fin G.edges.length,
        edgeWeight a 1 b (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2)) =
      a ^ (e00 σ) * b ^ (e11 σ) := by
    intro a b σ
    have hsplit : ∀ e : Fin G.edges.length,
        edgeWeight a 1 b (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2) =
        (if assignAt G σ G.edges[e.val].1 = false ∧ assignAt G σ G.edges[e.val].2 = false
          then a else 1) *
        (if assignAt G σ G.edges[e.val].1 = true ∧ assignAt G σ G.edges[e.val].2 = true
          then b else 1) := by
      intro e
      cases assignAt G σ G.edges[e.val].1 <;>
        cases assignAt G σ G.edges[e.val].2 <;> simp [edgeWeight]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    rfl
  -- Handle empty graph (0 vertices) vs nonempty graph (pair σ with !σ using σ 0 = false)
  by_cases hV0 : G.vertices.length = 0
  · refine ⟨1, fun a b => ?_⟩
    rw [hol3, ite_eq_left hG, hol3Raw, MvPolynomial.eval₂_one]
    have hE0 : G.edges.length = 0 := by have := handshaking_reg3 hG; omega
    have hprod : ∀ σ : Fin G.vertices.length → Bool,
        (∏ e : Fin G.edges.length,
          edgeWeight a 1 b (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2)) = 1 :=
      fun _ => Finset.prod_eq_one fun e _ => absurd e.isLt (by omega)
    simp_rw [hprod]
    simp [hV0]
  · have hpos : 0 < G.vertices.length := Nat.pos_of_ne_zero hV0
    let v0 : Fin G.vertices.length := ⟨0, hpos⟩
    let S0 : Finset (Fin G.vertices.length → Bool) := Finset.univ.filter fun σ => σ v0 = false
    let flip : (Fin G.vertices.length → Bool) → (Fin G.vertices.length → Bool) :=
      fun σ v => !(σ v)
    have hassign_flip : ∀ (σ : Fin G.vertices.length → Bool) (u : ℕ), u ∈ G.vertices →
        assignAt G (flip σ) u = !(assignAt G σ u) := by
      intro σ u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [assignAt_getElem G hG.1 (flip σ) ⟨k, hk⟩, assignAt_getElem G hG.1 σ ⟨k, hk⟩]
    have he00_flip : ∀ σ, e00 (flip σ) = e11 σ := by
      intro σ
      dsimp only [e00, e11]
      congr 1; ext e
      have he := hG.2.1 G.edges[e.val] (List.getElem_mem e.isLt)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hassign_flip σ _ he.1,
        hassign_flip σ _ he.2, Bool.not_eq_false']
    have he11_flip : ∀ σ, e11 (flip σ) = e00 σ := by
      intro σ
      dsimp only [e00, e11]
      congr 1; ext e
      have he := hG.2.1 G.edges[e.val] (List.getElem_mem e.isLt)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hassign_flip σ _ he.1,
        hassign_flip σ _ he.2, Bool.not_eq_true']
    let pairPoly (σ : Fin G.vertices.length → Bool) : MvPolynomial (Fin 2) ℤ :=
      MvPolynomial.X 0 ^ (min (e00 σ) (e11 σ)) *
        chebSum (Int.natAbs ((e00 σ : ℤ) - (e11 σ : ℤ)) / 3)
    have hpair_eval : ∀ (a b : ℂ) (σ : Fin G.vertices.length → Bool),
        a ^ e00 σ * b ^ e11 σ + a ^ e11 σ * b ^ e00 σ =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) ![a * b, a ^ 3 + b ^ 3] (pairPoly σ) := by
      intro a b σ
      have hdvd : 3 ∣ Int.natAbs ((e00 σ : ℤ) - (e11 σ : ℤ)) := (three_dvd_edge_diff hG σ).2
      set k := Int.natAbs ((e00 σ : ℤ) - (e11 σ : ℤ)) / 3
      have hk3 : 3 * k = Int.natAbs ((e00 σ : ℤ) - (e11 σ : ℤ)) :=
        Nat.mul_div_cancel' hdvd
      simp only [pairPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        Matrix.cons_val_zero, eval_chebSum, mul_pow, ← pow_mul]
      rcases le_total (e00 σ) (e11 σ) with hle | hle
      · have hmin : min (e00 σ) (e11 σ) = e00 σ := min_eq_left hle
        have hsub : e00 σ + 3 * k = e11 σ := by omega
        rw [hmin, mul_add]
        have h1 : a ^ e00 σ * b ^ e00 σ * a ^ (3 * k) = a ^ e11 σ * b ^ e00 σ := by
          rw [← hsub, pow_add]; ring
        have h2 : a ^ e00 σ * b ^ e00 σ * b ^ (3 * k) = a ^ e00 σ * b ^ e11 σ := by
          rw [← hsub, pow_add]; ring
        rw [h1, h2, add_comm]
      · have hmin : min (e00 σ) (e11 σ) = e11 σ := min_eq_right hle
        have hsub : e11 σ + 3 * k = e00 σ := by omega
        rw [hmin, mul_add]
        have h1 : a ^ e11 σ * b ^ e11 σ * a ^ (3 * k) = a ^ e00 σ * b ^ e11 σ := by
          rw [← hsub, pow_add]; ring
        have h2 : a ^ e11 σ * b ^ e11 σ * b ^ (3 * k) = a ^ e11 σ * b ^ e00 σ := by
          rw [← hsub, pow_add]; ring
        rw [h1, h2]
    refine ⟨∑ σ ∈ S0, pairPoly σ, fun a b => ?_⟩
    rw [hol3, ite_eq_left hG, hol3Raw, MvPolynomial.eval₂_sum]
    simp_rw [hterm a b]
    -- Partition univ into S0 and S0.image flip
    have hdisj : Disjoint S0 (S0.image flip) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h2
      have h1' : (flip τ) v0 = false := (Finset.mem_filter.mp h1).2
      have hτ' : τ v0 = false := (Finset.mem_filter.mp hτ).2
      simp [flip, hτ'] at h1'
    have hunion : S0 ∪ S0.image flip = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true, S0,
        Finset.mem_filter, true_and]
      cases h : σ v0
      · exact Or.inl rfl
      · refine Or.inr ⟨flip σ, ?_, ?_⟩
        · simp [flip, h]
        · funext v; simp [flip]
    have hflip_inj : Function.Injective flip := fun σ₁ σ₂ h => by
      funext v; have := congrFun h v; simpa [flip] using this
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hflip_inj h),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [he00_flip, he11_flip, hpair_eval a b σ]

/-- Direct corollary of `lemma_transform`: `hol3` depends only on `X = a * b` and `Y = a³ + b³`. -/
theorem hol3_eq_of_XY_eq {a₁ b₁ a₂ b₂ : ℂ}
    (hX : a₁ * b₁ = a₂ * b₂) (hY : a₁ ^ 3 + b₁ ^ 3 = a₂ ^ 3 + b₂ ^ 3) (G : Graph) :
    hol3 a₁ b₁ G = hol3 a₂ b₂ G := by
  by_cases hG : IsReg3Graph G
  · obtain ⟨P, hP⟩ := lemma_transform hG
    rw [hP a₁ b₁, hP a₂ b₂, hX, hY]
  · simp [hol3, hG]

/-- Planar corollary of `lemma_transform`: `hol3Plane` depends only on `X = a * b` and
`Y = a³ + b³`. -/
theorem hol3Plane_eq_of_XY_eq {a₁ b₁ a₂ b₂ : ℂ}
    (hX : a₁ * b₁ = a₂ * b₂) (hY : a₁ ^ 3 + b₁ ^ 3 = a₂ ^ 3 + b₂ ^ 3)
    (p : Graph × RotationCertificate) :
    hol3Plane a₁ b₁ p = hol3Plane a₂ b₂ p := by
  by_cases hp : IsPlaneReg3 p
  · have h1 := hol3_eq_of_XY_eq hX hY p.1
    simpa [hol3Plane, hol3, hp, hp.1] using h1
  · simp [hol3Plane, hp]

/-! ### Holographic Transformation Theorem for 3-Regular Graphs -/

/-- Index `Bool` into `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToFin2 : Bool → Fin 2
  | false => 0
  | true => 1

@[simp] theorem boolToFin2_false : boolToFin2 false = 0 := rfl
@[simp] theorem boolToFin2_true : boolToFin2 true = 1 := rfl

/-- **Holographic Transformation Theorem** (Valiant's Holant Theorem on 3-regular multigraphs):
For any `2 × 2` complex matrices `T, S` with `T * S = 1`, the bipartite Holant on the incidence
subdivision of `G` with edge signature `g_T(x, y) = ∑_{i, j} T i x * T j y * g(i, j)` and vertex
signature `f_S(x, y, z) = ∑_c S x c * S y c * S z c` equals `hol3Raw a 1 b G`. -/
theorem hol3Raw_holographic_transform (a b : ℂ) {G : Graph} (hG : IsReg3Graph G)
    (T S : Matrix (Fin 2) (Fin 2) ℂ) (hTS : T * S = 1) :
    hol3Raw a 1 b G =
      ∑ τ : Dart G → Bool,
        (∏ e : Fin G.edges.length,
          ∑ i : Bool, ∑ j : Bool,
            T (boolToFin2 i) (boolToFin2 (τ (e, false))) *
            T (boolToFin2 j) (boolToFin2 (τ (e, true))) *
            edgeWeight a 1 b i j) *
        (∏ v : Fin G.vertices.length,
          ∑ c : Bool, ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
            S (boolToFin2 (τ d)) (boolToFin2 c)) := by
  classical
  -- Pull sums out of products on RHS to sum over
  -- `(σ : Fin |V| → Bool, η : Dart G → Bool, τ : Dart G → Bool)`
  have hTS_bool : ∀ (i c : Bool),
      ∑ x : Bool, T (boolToFin2 i) (boolToFin2 x) * S (boolToFin2 x) (boolToFin2 c) =
      if i = c then 1 else 0 := by
    intro i c
    have h := congrFun (congrFun hTS (boolToFin2 i)) (boolToFin2 c)
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h
    cases i <;> cases c <;> simpa [boolToFin2, Fintype.sum_bool, add_comm] using h
  -- Rewrite each vertex sum as ∑ σ and each edge sum as ∑ η
  have hLHS : hol3Raw a 1 b G =
      ∑ σ : Fin G.vertices.length → Bool,
        ∑ η : Dart G → Bool,
          (∏ e : Fin G.edges.length, edgeWeight a 1 b (η (e, false)) (η (e, true))) *
          (∏ d : Dart G, if η d = assignAt G σ d.vertex then 1 else 0) := by
    unfold hol3Raw
    refine Finset.sum_congr rfl fun σ _ => ?_
    let η₀ : Dart G → Bool := fun d => assignAt G σ d.vertex
    rw [Finset.sum_eq_single η₀]
    · have h1 : (∏ d : Dart G, if η₀ d = assignAt G σ d.vertex then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun d _ => by simp [η₀]
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp [η₀, dart_vertex_false, dart_vertex_true]
    · intro η _ hne
      have hex : ∃ d : Dart G, η d ≠ assignAt G σ d.vertex := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨d₀, hd₀⟩ := hex
      have h0 : (∏ d : Dart G, if η d = assignAt G σ d.vertex then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ d₀) (by rw [ite_eq_right hd₀])
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ η₀) h
  rw [hLHS]
  -- Now expand the RHS using Fintype.prod_sum on vertices and edges
  have hDartPart : ∀ (τ : Dart G → Bool) (σ : Fin G.vertices.length → Bool),
      (∏ v : Fin G.vertices.length,
        ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
          S (boolToFin2 (τ d)) (boolToFin2 (σ v))) =
      ∏ d : Dart G, S (boolToFin2 (τ d)) (boolToFin2 (assignAt G σ d.vertex)) := by
    intro τ σ
    have hdisj : (↑(Finset.univ : Finset (Fin G.vertices.length)) :
        Set (Fin G.vertices.length)).PairwiseDisjoint
        (fun v => Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val])) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      have heq := (List.Nodup.getElem_inj_iff hG.1).mp (hv1.symm.trans hv2)
      exact hne (Fin.ext heq)
    have hbi : Finset.univ.biUnion
        (fun v : Fin G.vertices.length =>
          Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val])) = Finset.univ := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hdv : d.vertex ∈ G.vertices := by
        rcases d with ⟨⟨i, hi⟩, b⟩
        have he := hG.2.1 G.edges[i] (List.getElem_mem hi)
        cases b
        · simpa [dart_vertex_false G ⟨i, hi⟩] using he.1
        · simpa [dart_vertex_true G ⟨i, hi⟩] using he.2
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hdv
      exact ⟨⟨k, hk⟩, hvk.symm⟩
    have hcongr : (∏ v : Fin G.vertices.length,
        ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
          S (boolToFin2 (τ d)) (boolToFin2 (σ v))) =
      ∏ v : Fin G.vertices.length,
        ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
          S (boolToFin2 (τ d)) (boolToFin2 (assignAt G σ d.vertex)) := by
      refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun d hd => ?_
      have hv := (Finset.mem_filter.mp hd).2
      rw [hv, assignAt_getElem G hG.1]
    rw [hcongr, ← Finset.prod_biUnion hdisj, hbi]
  have hEdgeProd : ∀ (τ : Dart G → Bool),
      (∏ e : Fin G.edges.length,
        ∑ i : Bool, ∑ j : Bool,
          T (boolToFin2 i) (boolToFin2 (τ (e, false))) *
          T (boolToFin2 j) (boolToFin2 (τ (e, true))) *
          edgeWeight a 1 b i j) =
      ∑ η : Dart G → Bool,
        (∏ e : Fin G.edges.length, edgeWeight a 1 b (η (e, false)) (η (e, true))) *
        (∏ d : Dart G, T (boolToFin2 (η d)) (boolToFin2 (τ d))) := by
    intro τ
    have h1 : ∀ e : Fin G.edges.length,
        (∑ i : Bool, ∑ j : Bool,
          T (boolToFin2 i) (boolToFin2 (τ (e, false))) *
          T (boolToFin2 j) (boolToFin2 (τ (e, true))) *
          edgeWeight a 1 b i j) =
        ∑ p : Bool → Bool,
          edgeWeight a 1 b (p false) (p true) *
            (∏ b : Bool, T (boolToFin2 (p b)) (boolToFin2 (τ (e, b)))) := by
      intro e
      let eqv : (Bool × Bool) ≃ (Bool → Bool) :=
        { toFun := fun p b => if b then p.2 else p.1
          invFun := fun f => (f false, f true)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => funext fun b => by cases b <;> rfl }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [eqv]
      ring
    simp_rw [h1]
    rw [Fintype.prod_sum]
    let eqvD : (Fin G.edges.length → Bool → Bool) ≃ (Dart G → Bool) :=
      Equiv.curry (Fin G.edges.length) Bool Bool |>.symm
    rw [← Equiv.sum_comp eqvD]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type]
    rfl
  have hRHS_eq :
      (∑ τ : Dart G → Bool,
        (∏ e : Fin G.edges.length,
          ∑ i : Bool, ∑ j : Bool,
            T (boolToFin2 i) (boolToFin2 (τ (e, false))) *
            T (boolToFin2 j) (boolToFin2 (τ (e, true))) *
            edgeWeight a 1 b i j) *
        (∏ v : Fin G.vertices.length,
          ∑ c : Bool, ∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
            S (boolToFin2 (τ d)) (boolToFin2 c))) =
      ∑ η : Dart G → Bool,
        ∑ σ : Fin G.vertices.length → Bool,
          (∏ e : Fin G.edges.length, edgeWeight a 1 b (η (e, false)) (η (e, true))) *
          (∑ τ : Dart G → Bool,
            ∏ d : Dart G,
              T (boolToFin2 (η d)) (boolToFin2 (τ d)) *
              S (boolToFin2 (τ d)) (boolToFin2 (assignAt G σ d.vertex))) := by
    simp_rw [hEdgeProd, Fintype.prod_sum, hDartPart, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm] at hRHS_eq
  rw [hRHS_eq]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun η _ => ?_
  congr 1
  let F : Dart G → Bool → ℂ := fun d x =>
    T (boolToFin2 (η d)) (boolToFin2 x) * S (boolToFin2 x) (boolToFin2 (assignAt G σ d.vertex))
  change (∏ d : Dart G, if η d = assignAt G σ d.vertex then (1 : ℂ) else 0) =
    ∑ τ : Dart G → Bool, ∏ d : Dart G, F d (τ d)
  rw [← Fintype.prod_sum F]
  refine Finset.prod_congr rfl fun d _ => ?_
  exact (hTS_bool (η d) (assignAt G σ d.vertex)).symm

end Papers.arxiv_1001_0464
