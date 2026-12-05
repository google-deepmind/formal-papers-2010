module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.ExpanderMatchings
public import Papers.arxiv_1001_4987.Deg6GapIS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyer–Frieze–Jerrum degree-25 bipartite blowup (construction and YES bound)

This module implements the seeded `(p = 10, q = 9, d_L = 18, d_R = 20)` random bipartite blowup
`dfj25Graph K G0 w` on a base graph `G0`, proves polynomial-time computability of `dfj25SeedLen`
and `dfj25Graph`, proves `GraphHasMaxDegree 25 (dfj25Graph K G0 w)` whenever `G0.vertices.Nodup`
and `GraphHasMaxDegree 6 G0`, and establishes the deterministic YES-instance lower bound
`2 ^ ((9 * N0 + |I|) * K) ≤ numIS (dfj25Graph K G0 w)`.

## Main definitions

* `Papers.arxiv_1001_4987.simpleEdgePairs`
* `Papers.arxiv_1001_4987.dfj25SeedLen`
* `Papers.arxiv_1001_4987.dfj25Graph`

## Main results

* `Papers.arxiv_1001_4987.computableInPolyTime_dfj25SeedLen`
* `Papers.arxiv_1001_4987.computableInPolyTime_dfj25Graph`
* `Papers.arxiv_1001_4987.dfj25Graph_maxDegree`
* `Papers.arxiv_1001_4987.dfj25Graph_yes_lower`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Simple canonical undirected edges of a `Graph` -/

/-- Decidable adjacency test on raw vertex IDs of a `Graph`. -/
@[expose] def graphAdjBool (G : Graph) (a b : ℕ) : Bool :=
  decide (a ≠ b) && (decide ((a, b) ∈ G.edges) || decide ((b, a) ∈ G.edges))

theorem graphAdjBool_eq_true {G : Graph} {a b : ℕ} :
    graphAdjBool G a b = true ↔ a ≠ b ∧ ((a, b) ∈ G.edges ∨ (b, a) ∈ G.edges) := by
  simp [graphAdjBool]

/-- Canonical list of ordered vertex-index pairs `(i, j)` (`i < j < G.vertices.length`) whose
endpoints are adjacent in `G`. -/
@[expose] def simpleEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.vertices
  V.zipIdx.flatMap fun ui =>
    V.zipIdx.flatMap fun vj =>
      if ui.2 < vj.2 && graphAdjBool G ui.1 vj.1 then [(ui.2, vj.2)] else []

/-- Bit-width per Lehmer step for the `N₀` vertex-gadget permutations of size `180 * K`. -/
@[expose] def dfj25VBitWidth (N0 K : ℕ) : ℕ :=
  N0 + 2 * K + 16

/-- Bit-width per Lehmer step for the `E₀` cross-edge permutations of size `10 * K`. -/
@[expose] def dfj25EBitWidth (E0 K : ℕ) : ℕ :=
  E0 + 2 * K + 8

/-- Number of seed bits consumed by the vertex-gadget permutations. -/
@[expose] def dfj25VBits (K : ℕ) (G0 : Graph) : ℕ :=
  let N0 := G0.vertices.length
  N0 * (180 * K) * dfj25VBitWidth N0 K

theorem dfj25VBits_eq_mul (K : ℕ) (G0 : Graph) :
    dfj25VBits K G0 = G0.vertices.length * (180 * K * dfj25VBitWidth G0.vertices.length K) := by
  unfold dfj25VBits; ring

/-- Number of seed bits consumed by the cross-edge permutations. -/
@[expose] def dfj25EBits (K : ℕ) (G0 : Graph) : ℕ :=
  let E0 := (simpleEdgePairs G0).length
  E0 * (10 * K) * dfj25EBitWidth E0 K

/-- Total random seed length (in bits) for `dfj25Graph K G0`. -/
@[expose] def dfj25SeedLen (K : ℕ) (G0 : Graph) : ℕ :=
  dfj25VBits K G0 + dfj25EBits K G0

/-- Unique vertex ID in `0, ..., N0 * (19 * K) - 1` for block `u`, side `isRight`, slot `r`. -/
@[expose] def dfj25Vid (K u : ℕ) (isRight : Bool) (r : ℕ) : ℕ :=
  u * (19 * K) + (if isRight then 10 * K + r else r)

theorem dfj25Vid_false (K u r : ℕ) : dfj25Vid K u false r = u * (19 * K) + r := rfl

theorem dfj25Vid_true (K u r : ℕ) : dfj25Vid K u true r = u * (19 * K) + (10 * K + r) := rfl

/-- Seeded degree-`≤ 25` bipartite blowup graph `dfj25Graph K G0 w`. -/
@[expose] def dfj25Graph (K : ℕ) (G0 : Graph) (w : List Bool) : Graph :=
  let N0 := G0.vertices.length
  let E0 := simpleEdgePairs G0
  let tV := dfj25VBitWidth N0 K
  let tE := dfj25EBitWidth E0.length K
  let vBits := N0 * (180 * K) * tV
  let verts := List.range (N0 * (19 * K))
  let vEdges := (List.range N0).flatMap fun u =>
    let perm := lehmerPermList (180 * K) tV (w.drop (u * (180 * K * tV)))
    (List.range (180 * K)).map fun p =>
      (dfj25Vid K u false (p / 18), dfj25Vid K u true ((perm.getD p 0) / 20))
  let eEdges := E0.zipIdx.flatMap fun eidx =>
    let perm := lehmerPermList (10 * K) tE (w.drop (vBits + eidx.2 * (10 * K * tE)))
    (List.range (10 * K)).map fun r =>
      (dfj25Vid K eidx.1.1 false r, dfj25Vid K eidx.1.2 false (perm.getD r 0))
  ⟨verts, vEdges ++ eEdges⟩

/-! ### Polynomial-time computability of `simpleEdgePairs`, `dfj25SeedLen`, `dfj25Graph` -/

private theorem computableInPolyTime_graphAdjBool {α : Type} {encA : α ↪ List Bool}
    {g : α → Graph} {a b : α → ℕ}
    (hg : ComputableInPolyTime g encA encGraph)
    (ha : ComputableInPolyTime a encA encNat)
    (hb : ComputableInPolyTime b encA encNat) :
    ComputableInPolyTime (fun x => graphAdjBool (g x) (a x) (b x)) encA encBool := by
  have hE := encGraph_edges_polyTime hg
  have hne := ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_eq' ha hb)
  have hm1 := ComputableInPolyTime.decide_mem hE (ha.prod hb)
  have hm2 := ComputableInPolyTime.decide_mem hE (hb.prod ha)
  exact hne.bool_and' (hm1.bool_or' hm2)

theorem computableInPolyTime_simpleEdgePairs :
    ComputableInPolyTime simpleEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime (fun G : Graph => G.vertices) encGraph (encList encNat) :=
    encGraph_vertices_polyTime .id'
  have hVz : ComputableInPolyTime (fun G : Graph => G.vertices.zipIdx)
      encGraph (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hV
  let enc1 := encPair encGraph (encPair encNat encUnary)
  let enc2 := encPair enc1 (encPair encNat encUnary)
  have hVz1 : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) => q.1.vertices.zipIdx) enc1 (encList (encPair encNat encUnary)) :=
    hVz.comp (ComputableInPolyTime.fst _ _)
  have hG2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) enc2 encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hu1 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1) enc2 encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hi : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2) enc2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hv1 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1) enc2 encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hj : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) enc2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hcond : ComputableInPolyTime
      (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.1.2.2 < q.2.2) && graphAdjBool q.1.1 q.1.2.1 q.2.1) enc2 encBool :=
    (ComputableInPolyTime.unary_lt' hi hj).bool_and'
      (computableInPolyTime_graphAdjBool hG2 hu1 hv1)
  have hcell : ComputableInPolyTime
      (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
        if decide (q.1.2.2 < q.2.2) && graphAdjBool q.1.1 q.1.2.1 q.2.1 then [(q.1.2.2, q.2.2)]
        else []) enc2 (encList (encPair encUnary encUnary)) :=
    hcond.ite' (ComputableInPolyTime.cons' (hi.prod hj) (.const [])) (.const [])
  have hinner : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => p.1.vertices.zipIdx.flatMap fun vj =>
        if decide (p.2.2 < vj.2) && graphAdjBool p.1 p.2.1 vj.1 then [(p.2.2, vj.2)] else [])
      (encPair encGraph (encPair encNat encUnary)) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput hVz1 hcell
  have hres : ComputableInPolyTime
      (fun G : Graph => G.vertices.zipIdx.flatMap fun ui =>
        G.vertices.zipIdx.flatMap fun vj =>
          if decide (ui.2 < vj.2) && graphAdjBool G ui.1 vj.1 then [(ui.2, vj.2)] else [])
      encGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput hVz hinner
  exact hres.of_enc_eq fun G => by simp [simpleEdgePairs]

private theorem computableInPolyTime_dfj25Vid_binary {α : Type} {encA : α ↪ List Bool}
    {K u r : α → ℕ} {b : α → Bool}
    (hK : ComputableInPolyTime K encA encUnary)
    (hu : ComputableInPolyTime u encA encUnary)
    (hr : ComputableInPolyTime r encA encNat)
    (hb : ComputableInPolyTime b encA encBool) :
    ComputableInPolyTime (fun a => dfj25Vid (K a) (u a) (b a) (r a)) encA encNat := by
  have hKN := ComputableInPolyTime.unary_to_binary.comp hK
  have huN := ComputableInPolyTime.unary_to_binary.comp hu
  have h19 := ComputableInPolyTime.binary_mul' huN
    (ComputableInPolyTime.binary_mul' (.const 19) hKN)
  have h10 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (.const 10) hKN) hr
  exact ComputableInPolyTime.binary_add' h19 (hb.ite' h10 hr)

private theorem computableInPolyTime_div_const_binary {α : Type} {encA : α ↪ List Bool}
    (c : ℕ) {f : α → ℕ} (hf : ComputableInPolyTime f encA encNat) :
    ComputableInPolyTime (fun a => f a / c) encA encNat := by
  have h1 : ComputableInPolyTime (fun n : ℕ => n / c) encNat encNat := by
    have hdiv := ComputableInPolyTime.binary_div' ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) c)
    exact hdiv
  exact h1.comp hf

theorem computableInPolyTime_dfj25SeedLen :
    ComputableInPolyTime (fun p : ℕ × Graph => dfj25SeedLen p.1 p.2)
      (encPair encUnary encGraph) encUnary := by
  have hK : ComputableInPolyTime (fun p : ℕ × Graph => p.1) (encPair encUnary encGraph) encUnary :=
    ComputableInPolyTime.fst _ _
  have hG : ComputableInPolyTime (fun p : ℕ × Graph => p.2) (encPair encUnary encGraph) encGraph :=
    ComputableInPolyTime.snd _ _
  have hN0 : ComputableInPolyTime (fun p : ℕ × Graph => p.2.vertices.length)
      (encPair encUnary encGraph) encUnary :=
    (ComputableInPolyTime.length encNat).comp (encGraph_vertices_polyTime hG)
  have hE0 : ComputableInPolyTime (fun p : ℕ × Graph => (simpleEdgePairs p.2).length)
      (encPair encUnary encGraph) encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp
      (computableInPolyTime_simpleEdgePairs.comp hG)
  have htV := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hN0 (ComputableInPolyTime.unary_mul' (.const 2) hK))
    (.const 16)
  have htE := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hE0 (ComputableInPolyTime.unary_mul' (.const 2) hK))
    (.const 8)
  have hvBits := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' hN0 (ComputableInPolyTime.unary_mul' (.const 180) hK)) htV
  have heBits := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' hE0 (ComputableInPolyTime.unary_mul' (.const 10) hK)) htE
  exact ComputableInPolyTime.unary_add' hvBits heBits

theorem computableInPolyTime_dfj25Graph :
    ComputableInPolyTime (fun p : (ℕ × Graph) × List Bool => dfj25Graph p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encGraph) encBits) encGraph := by
  let encIn := encPair (encPair encUnary encGraph) encBits
  have hK : ComputableInPolyTime (fun p : (ℕ × Graph) × List Bool => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun p : (ℕ × Graph) × List Bool => p.1.2) encIn encGraph :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun p : (ℕ × Graph) × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hN0 : ComputableInPolyTime (fun p : (ℕ × Graph) × List Bool => p.1.2.vertices.length)
      encIn encUnary :=
    (ComputableInPolyTime.length encNat).comp (encGraph_vertices_polyTime hG)
  have hElist : ComputableInPolyTime (fun p : (ℕ × Graph) × List Bool => simpleEdgePairs p.1.2)
      encIn (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_simpleEdgePairs.comp hG
  have hE0 : ComputableInPolyTime
      (fun p : (ℕ × Graph) × List Bool => (simpleEdgePairs p.1.2).length) encIn encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hElist
  have htV := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hN0 (ComputableInPolyTime.unary_mul' (.const 2) hK))
    (.const 16)
  have htE := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hE0 (ComputableInPolyTime.unary_mul' (.const 2) hK))
    (.const 8)
  have hvBits := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' hN0 (ComputableInPolyTime.unary_mul' (.const 180) hK)) htV
  have hverts : ComputableInPolyTime
      (fun p : (ℕ × Graph) × List Bool => List.range (p.1.2.vertices.length * (19 * p.1.1)))
      encIn (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul' hN0
          (ComputableInPolyTime.unary_mul' (.const 19) hK)))).of_enc_eq
      fun _ => by simp
  have hvEdges : ComputableInPolyTime
      (fun p : (ℕ × Graph) × List Bool =>
        let N0 := p.1.2.vertices.length
        let tV := dfj25VBitWidth N0 p.1.1
        (List.range N0).flatMap fun u =>
          let perm := lehmerPermList (180 * p.1.1) tV (p.2.drop (u * (180 * p.1.1 * tV)))
          (List.range (180 * p.1.1)).map fun q =>
            (dfj25Vid p.1.1 u false (q / 18), dfj25Vid p.1.1 u true ((perm.getD q 0) / 20)))
      encIn (encList (encPair encNat encNat)) := by
    let encU := encPair encIn encUnary
    have hin : ComputableInPolyTime (fun z : ((ℕ × Graph) × List Bool) × ℕ => z.1) encU encIn :=
      ComputableInPolyTime.fst _ _
    have hu : ComputableInPolyTime (fun z : ((ℕ × Graph) × List Bool) × ℕ => z.2) encU encUnary :=
      ComputableInPolyTime.snd _ _
    have h180K := ComputableInPolyTime.unary_mul' (.const 180) (hK.comp hin)
    have htVu := htV.comp hin
    have hoff := ComputableInPolyTime.unary_mul' hu
      (ComputableInPolyTime.unary_mul' h180K htVu)
    have hperm : ComputableInPolyTime
        (fun z : ((ℕ × Graph) × List Bool) × ℕ =>
          let tV := dfj25VBitWidth z.1.1.2.vertices.length z.1.1.1
          lehmerPermList (180 * z.1.1.1) tV (z.1.2.drop (z.2 * (180 * z.1.1.1 * tV))))
        encU (encList encNat) :=
      computableInPolyTime_lehmerPermList.comp
        ((h180K.prod htVu).prod (ComputableInPolyTime.bitsDropWithInput (hw.comp hin) hoff))
    let encUP := encPair encU encUnary
    have hup_u := ComputableInPolyTime.fst encU encUnary
    have hup_q := ComputableInPolyTime.snd encU encUnary
    have hqN := ComputableInPolyTime.unary_to_binary.comp hup_q
    have hpq : ComputableInPolyTime
        (fun z : (((ℕ × Graph) × List Bool) × ℕ) × ℕ =>
          let tV := dfj25VBitWidth z.1.1.1.2.vertices.length z.1.1.1.1
          (lehmerPermList (180 * z.1.1.1.1) tV
            (z.1.1.2.drop (z.1.2 * (180 * z.1.1.1.1 * tV)))).getD z.2 0)
        encUP encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        ((hperm.comp hup_u).prod hup_q)
    have hL := computableInPolyTime_dfj25Vid_binary (hK.comp (hin.comp hup_u)) (hu.comp hup_u)
      (computableInPolyTime_div_const_binary 18 hqN) (.const false)
    have hR := computableInPolyTime_dfj25Vid_binary (hK.comp (hin.comp hup_u)) (hu.comp hup_u)
      (computableInPolyTime_div_const_binary 20 hpq) (.const true)
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN0)
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h180K) (hL.prod hR))
  have heEdges : ComputableInPolyTime
      (fun p : (ℕ × Graph) × List Bool =>
        let N0 := p.1.2.vertices.length
        let E0 := simpleEdgePairs p.1.2
        let tV := dfj25VBitWidth N0 p.1.1
        let tE := dfj25EBitWidth E0.length p.1.1
        let vBits := N0 * (180 * p.1.1) * tV
        E0.zipIdx.flatMap fun eidx =>
          let perm := lehmerPermList (10 * p.1.1) tE
            (p.2.drop (vBits + eidx.2 * (10 * p.1.1 * tE)))
          (List.range (10 * p.1.1)).map fun r =>
            (dfj25Vid p.1.1 eidx.1.1 false r, dfj25Vid p.1.1 eidx.1.2 false (perm.getD r 0)))
      encIn (encList (encPair encNat encNat)) := by
    let encE := encPair encIn (encPair (encPair encUnary encUnary) encUnary)
    have hin : ComputableInPolyTime
        (fun z : ((ℕ × Graph) × List Bool) × ((ℕ × ℕ) × ℕ) => z.1) encE encIn :=
      ComputableInPolyTime.fst _ _
    have hu : ComputableInPolyTime
        (fun z : ((ℕ × Graph) × List Bool) × ((ℕ × ℕ) × ℕ) => z.2.1.1) encE encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hv : ComputableInPolyTime
        (fun z : ((ℕ × Graph) × List Bool) × ((ℕ × ℕ) × ℕ) => z.2.1.2) encE encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hidx : ComputableInPolyTime
        (fun z : ((ℕ × Graph) × List Bool) × ((ℕ × ℕ) × ℕ) => z.2.2) encE encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have h10K := ComputableInPolyTime.unary_mul' (.const 10) (hK.comp hin)
    have htEu := htE.comp hin
    have hoff := ComputableInPolyTime.unary_add' (hvBits.comp hin)
      (ComputableInPolyTime.unary_mul' hidx (ComputableInPolyTime.unary_mul' h10K htEu))
    have hperm : ComputableInPolyTime
        (fun z : ((ℕ × Graph) × List Bool) × ((ℕ × ℕ) × ℕ) =>
          let N0 := z.1.1.2.vertices.length
          let E0 := simpleEdgePairs z.1.1.2
          let tV := dfj25VBitWidth N0 z.1.1.1
          let tE := dfj25EBitWidth E0.length z.1.1.1
          lehmerPermList (10 * z.1.1.1) tE
            (z.1.2.drop (N0 * (180 * z.1.1.1) * tV + z.2.2 * (10 * z.1.1.1 * tE))))
        encE (encList encNat) :=
      computableInPolyTime_lehmerPermList.comp
        ((h10K.prod htEu).prod (ComputableInPolyTime.bitsDropWithInput (hw.comp hin) hoff))
    let encER := encPair encE encUnary
    have her_e := ComputableInPolyTime.fst encE encUnary
    have her_r := ComputableInPolyTime.snd encE encUnary
    have hpr : ComputableInPolyTime
        (fun z : (((ℕ × Graph) × List Bool) × ((ℕ × ℕ) × ℕ)) × ℕ =>
          let N0 := z.1.1.1.2.vertices.length
          let E0 := simpleEdgePairs z.1.1.1.2
          let tV := dfj25VBitWidth N0 z.1.1.1.1
          let tE := dfj25EBitWidth E0.length z.1.1.1.1
          (lehmerPermList (10 * z.1.1.1.1) tE
            (z.1.1.2.drop (N0 * (180 * z.1.1.1.1) * tV + z.1.2.2 * (10 * z.1.1.1.1 * tE)))).getD
            z.2 0)
        encER encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        ((hperm.comp her_e).prod her_r)
    have hL := computableInPolyTime_dfj25Vid_binary (hK.comp (hin.comp her_e)) (hu.comp her_e)
      (ComputableInPolyTime.unary_to_binary.comp her_r) (.const false)
    have hR := computableInPolyTime_dfj25Vid_binary (hK.comp (hin.comp her_e)) (hv.comp her_e)
      hpr (.const false)
    exact ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hElist)
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h10K) (hL.prod hR))
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hvEdges heEdges)

/-! ### Structural properties of `simpleEdgePairs`, `dfj25Vid`, and `dfj25Graph` -/

theorem mem_simpleEdgePairs_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ simpleEdgePairs G ↔
      ∃ (hi : i < G.vertices.length) (hj : j < G.vertices.length),
        i < j ∧ G.toSimpleGraph.Adj G.vertices[i] G.vertices[j] := by
  unfold simpleEdgePairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, i'⟩, hai, hj_mem⟩
    obtain ⟨⟨b, j'⟩, hbj, hcell⟩ := List.mem_flatMap.mp hj_mem
    obtain ⟨hi', rfl⟩ := mem_zipIdx_lt_and_get hai
    obtain ⟨hj', rfl⟩ := mem_zipIdx_lt_and_get hbj
    split_ifs at hcell with hcond
    · simp only [List.mem_singleton, Prod.mk.injEq] at hcell
      obtain ⟨rfl, rfl⟩ := hcell
      simp only [Bool.and_eq_true, decide_eq_true_eq, graphAdjBool, Bool.or_eq_true] at hcond
      exact ⟨hi', hj', hcond.1, (Graph.toSimpleGraph_adj).mpr hcond.2⟩
    · cases hcell
  · rintro ⟨hi, hj, hlt, hadj⟩
    refine ⟨(G.vertices[i], i), ?_, List.mem_flatMap.mpr ⟨(G.vertices[j], j), ?_, ?_⟩⟩
    · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]
    · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hj]
    · have hcond : (decide (i < j) && graphAdjBool G G.vertices[i] G.vertices[j]) = true := by
        rw [Graph.toSimpleGraph_adj] at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq, graphAdjBool, Bool.or_eq_true]
        exact ⟨hlt, hadj⟩
      simp [hcond]

theorem nodup_simpleEdgePairs (G : Graph) : (simpleEdgePairs G).Nodup := by
  unfold simpleEdgePairs
  rw [List.nodup_flatMap]
  refine ⟨fun ui _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun vj _ => ?_, ?_⟩
    · split_ifs <;> simp
    · exact (nodup_zipIdx G.vertices).pairwise_of_forall_ne fun vj₁ h1 vj₂ h2 hne =>
        List.disjoint_left.mpr fun p hp1 hp2 => by
          dsimp only at hp1 hp2
          split_ifs at hp1 hp2
          · simp only [List.mem_singleton] at hp1 hp2
            have hj : vj₁.2 = vj₂.2 := (Prod.mk.inj (hp1.symm.trans hp2)).2
            obtain ⟨_, hv1⟩ := mem_zipIdx_lt_and_get h1
            obtain ⟨_, hv2⟩ := mem_zipIdx_lt_and_get h2
            exact hne (Prod.ext (by rw [← hv1, ← hv2]; congr 1) hj)
          all_goals cases hp1 <;> cases hp2
  · exact (nodup_zipIdx G.vertices).pairwise_of_forall_ne fun ui₁ h1 ui₂ h2 hne =>
      List.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨vj₁, _, hc1⟩ := List.mem_flatMap.mp hp1
        obtain ⟨vj₂, _, hc2⟩ := List.mem_flatMap.mp hp2
        split_ifs at hc1 hc2
        · simp only [List.mem_singleton] at hc1 hc2
          have hi : ui₁.2 = ui₂.2 := (Prod.mk.inj (hc1.symm.trans hc2)).1
          obtain ⟨_, hv1⟩ := mem_zipIdx_lt_and_get h1
          obtain ⟨_, hv2⟩ := mem_zipIdx_lt_and_get h2
          exact hne (Prod.ext (by rw [← hv1, ← hv2]; congr 1) hi)
        all_goals cases hc1 <;> cases hc2

theorem dfj25Vid_lt {K N0 u r : ℕ} {b : Bool} (hu : u < N0)
    (hr : r < if b then 9 * K else 10 * K) :
    dfj25Vid K u b r < N0 * (19 * K) := by
  unfold dfj25Vid
  have h1 : (u + 1) * (19 * K) ≤ N0 * (19 * K) := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, one_mul] at h1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega

theorem dfj25Vid_inj {K u₁ u₂ r₁ r₂ : ℕ} {b₁ b₂ : Bool} (hK : 1 ≤ K)
    (hr₁ : r₁ < if b₁ then 9 * K else 10 * K)
    (hr₂ : r₂ < if b₂ then 9 * K else 10 * K)
    (heq : dfj25Vid K u₁ b₁ r₁ = dfj25Vid K u₂ b₂ r₂) :
    u₁ = u₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  unfold dfj25Vid at heq
  have hpos : 0 < 19 * K := by omega
  have hlt1 : (if b₁ then 10 * K + r₁ else r₁) < 19 * K := by
    cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr₁ ⊢ <;> omega
  have hlt2 : (if b₂ then 10 * K + r₂ else r₂) < 19 * K := by
    cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr₂ ⊢ <;> omega
  have hu : u₁ = u₂ := by
    have h1 : (u₁ * (19 * K) + (if b₁ then 10 * K + r₁ else r₁)) / (19 * K) = u₁ := by
      rw [mul_comm u₁, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, add_zero]
    have h2 : (u₂ * (19 * K) + (if b₂ then 10 * K + r₂ else r₂)) / (19 * K) = u₂ := by
      rw [mul_comm u₂, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt2, add_zero]
    rw [← h1, ← h2, heq]
  subst hu
  have hrem : (if b₁ then 10 * K + r₁ else r₁) = (if b₂ then 10 * K + r₂ else r₂) := by omega
  cases b₁ <;> cases b₂ <;> simp at hr₁ hr₂ hrem ⊢ <;> omega

private theorem simpleEdgePairs_incident_card_le {G0 : Graph}
    (hnd : G0.vertices.Nodup) (hdeg6 : GraphHasMaxDegree 6 G0)
    {u : ℕ} (hu_lt : u < G0.vertices.length) :
    (Finset.univ.filter fun eidx : Fin (simpleEdgePairs G0).length =>
      ((simpleEdgePairs G0)[eidx.val]'eidx.2).1 = u ∨
      ((simpleEdgePairs G0)[eidx.val]'eidx.2).2 = u).card ≤ 6 := by
  classical
  have hdeg_u := hdeg6 ⟨G0.vertices[u], List.getElem_mem hu_lt⟩
  let nbG0 := Finset.univ.filter fun z : {v // v ∈ G0.vertices} =>
    G0.induced.Adj ⟨G0.vertices[u], List.getElem_mem hu_lt⟩ z
  let mapOther (eidx : Fin (simpleEdgePairs G0).length) : {v // v ∈ G0.vertices} :=
    let e := (simpleEdgePairs G0)[eidx.val]'eidx.2
    if h : e.1 = u ∨ e.2 = u then
      let j := if e.1 = u then e.2 else e.1
      have hj : j < G0.vertices.length := by
        obtain ⟨h1, h2, _, _⟩ := mem_simpleEdgePairs_iff.mp (List.getElem_mem eidx.2)
        dsimp only [j]; split_ifs <;> assumption
      ⟨G0.vertices[j], List.getElem_mem hj⟩
    else ⟨G0.vertices[u], List.getElem_mem hu_lt⟩
  have hle_nb : (Finset.univ.filter fun eidx : Fin (simpleEdgePairs G0).length =>
      ((simpleEdgePairs G0)[eidx.val]'eidx.2).1 = u ∨
      ((simpleEdgePairs G0)[eidx.val]'eidx.2).2 = u).card ≤ nbG0.card := by
    refine Finset.card_le_card_of_injOn mapOther (fun eidx he => ?_) (fun e₁ h1 e₂ h2 heq => ?_)
    · have hor : ((simpleEdgePairs G0)[eidx.val]'eidx.2).1 = u ∨
          ((simpleEdgePairs G0)[eidx.val]'eidx.2).2 = u := (Finset.mem_filter.mp he).2
      obtain ⟨h1, h2, hlt, hadj⟩ := mem_simpleEdgePairs_iff.mp (List.getElem_mem eidx.2)
      simp only [Finset.mem_coe, nbG0, Finset.mem_filter, Finset.mem_univ, true_and,
        mapOther, hor, ↓reduceDIte]
      change G0.toSimpleGraph.Adj G0.vertices[u] _
      split_ifs with hL
      · exact hL ▸ hadj
      · have hR : ((simpleEdgePairs G0)[eidx.val]'eidx.2).2 = u := hor.resolve_left hL
        exact hR ▸ hadj.symm
    · have hor1 : ((simpleEdgePairs G0)[e₁.val]'e₁.2).1 = u ∨
          ((simpleEdgePairs G0)[e₁.val]'e₁.2).2 = u := (Finset.mem_filter.mp h1).2
      have hor2 : ((simpleEdgePairs G0)[e₂.val]'e₂.2).1 = u ∨
          ((simpleEdgePairs G0)[e₂.val]'e₂.2).2 = u := (Finset.mem_filter.mp h2).2
      obtain ⟨h1a, h1b, hlt1, _⟩ := mem_simpleEdgePairs_iff.mp (List.getElem_mem e₁.2)
      obtain ⟨h2a, h2b, hlt2, _⟩ := mem_simpleEdgePairs_iff.mp (List.getElem_mem e₂.2)
      have hval : (mapOther e₁).1 = (mapOther e₂).1 := congrArg Subtype.val heq
      simp only [mapOther, hor1, hor2, ↓reduceDIte] at hval
      have hj_eq : (if ((simpleEdgePairs G0)[e₁.val]'e₁.2).1 = u then
            ((simpleEdgePairs G0)[e₁.val]'e₁.2).2 else ((simpleEdgePairs G0)[e₁.val]'e₁.2).1) =
          (if ((simpleEdgePairs G0)[e₂.val]'e₂.2).1 = u then
            ((simpleEdgePairs G0)[e₂.val]'e₂.2).2 else ((simpleEdgePairs G0)[e₂.val]'e₂.2).1) :=
        (List.Nodup.getElem_inj_iff hnd).mp hval
      have he_eq : (simpleEdgePairs G0)[e₁.val]'e₁.2 = (simpleEdgePairs G0)[e₂.val]'e₂.2 := by
        set p1 := (simpleEdgePairs G0)[e₁.val]'e₁.2
        set p2 := (simpleEdgePairs G0)[e₂.val]'e₂.2
        change p1.1 < p1.2 at hlt1
        change p2.1 < p2.2 at hlt2
        rcases hor1 with h1L | h1R <;> rcases hor2 with h2L | h2R
        · simp only [h1L, h2L, ↓reduceIte] at hj_eq; exact Prod.ext (h1L.trans h2L.symm) hj_eq
        · have h2nL : p2.1 ≠ u := by omega
          simp only [h1L, h2nL, ↓reduceIte] at hj_eq; omega
        · have h1nL : p1.1 ≠ u := by omega
          simp only [h1nL, h2L, ↓reduceIte] at hj_eq; omega
        · have h1nL : p1.1 ≠ u := by omega
          have h2nL : p2.1 ≠ u := by omega
          simp only [h1nL, h2nL, ↓reduceIte] at hj_eq; exact Prod.ext hj_eq (h1R.trans h2R.symm)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_simpleEdgePairs G0)).mp he_eq)
  exact hle_nb.trans hdeg_u

private theorem dfj25Graph_maxDegree_left {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (hnd : G0.vertices.Nodup) (hdeg6 : GraphHasMaxDegree 6 G0) (w : List Bool)
    {u rem : ℕ} (hu_lt : u < G0.vertices.length) (hside : rem < 10 * K) :
    ∃ N : Finset ℕ, N.card ≤ 25 ∧
      ∀ y : ℕ, (dfj25Graph K G0 w).toSimpleGraph.Adj (dfj25Vid K u false rem) y → y ∈ N := by
  classical
  let N0 := G0.vertices.length
  let E0 := simpleEdgePairs G0
  let tV := dfj25VBitWidth N0 K
  let tE := dfj25EBitWidth E0.length K
  let vBits := N0 * (180 * K) * tV
  let x := dfj25Vid K u false rem
  let πu := decodedPerm (180 * K) tV (w.drop (u * (180 * K * tV)))
  let gadNb : Finset ℕ := (Finset.univ : Finset (Fin 18)).image fun a =>
    dfj25Vid K u true ((πu ⟨18 * rem + a.val, by have := a.2; omega⟩).val / 20)
  have hgad_card : gadNb.card ≤ 18 := Finset.card_image_le.trans (by simp)
  let incIdx : Finset (Fin E0.length) := Finset.univ.filter fun eidx : Fin E0.length =>
    (E0[eidx.val]'eidx.2).1 = u ∨ (E0[eidx.val]'eidx.2).2 = u
  have hinc_card : incIdx.card ≤ 6 := simpleEdgePairs_incident_card_le hnd hdeg6 hu_lt
  let crossNb : Finset ℕ := incIdx.image fun eidx =>
    let σ := decodedPerm (10 * K) tE (w.drop (vBits + eidx.val * (10 * K * tE)))
    if (E0[eidx.val]'eidx.2).1 = u then
      dfj25Vid K (E0[eidx.val]'eidx.2).2 false (σ ⟨rem, hside⟩).val
    else dfj25Vid K (E0[eidx.val]'eidx.2).1 false (σ⁻¹ ⟨rem, hside⟩).val
  have hcross_card : crossNb.card ≤ 6 := Finset.card_image_le.trans hinc_card
  refine ⟨gadNb ∪ crossNb, (Finset.card_union_le _ _).trans (by omega), fun y hy => ?_⟩
  rw [Graph.toSimpleGraph_adj] at hy
  have hdir : ∀ a b : ℕ, (a, b) ∈ (dfj25Graph K G0 w).edges →
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) → y ∈ gadNb ∪ crossNb := by
    intro a b hab hpair
    rcases List.mem_append.mp hab with hvE | heE
    · obtain ⟨u', _, hp⟩ := List.mem_flatMap.mp hvE
      obtain ⟨p, hp_rng, heq⟩ := List.mem_map.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hp_lt : p < 180 * K := List.mem_range.mp hp_rng
      have hperm_eq := lehmerPermList_getD_eq_decodedPerm (180 * K) tV
        (w.drop (u' * (180 * K * tV))) ⟨p, hp_lt⟩
      have hpr_lt : (lehmerPermList (180 * K) tV
          (w.drop (u' * (180 * K * tV)))).getD p 0 / 20 < 9 * K := by
        rw [hperm_eq]
        have := (decodedPerm (180 * K) tV (w.drop (u' * (180 * K * tV))) ⟨p, hp_lt⟩).2; omega
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hu_eq, _, hr_eq⟩ := dfj25Vid_inj hK
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) h1
        subst hu_eq
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨p % 18, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, ?_⟩)
        have hp_eq : 18 * rem + p % 18 = p := by rw [← hr_eq]; exact Nat.div_add_mod p 18
        rw [← h2, hperm_eq]
        congr 2; exact congrArg Fin.val (congrArg πu (Fin.ext hp_eq))
      · have hb := (dfj25Vid_inj hK (by simpa using hpr_lt)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) h2).2.1
        cases hb
    · obtain ⟨⟨e, idx⟩, hzi, hr⟩ := List.mem_flatMap.mp heE
      obtain ⟨hidx_lt, he_eq⟩ := mem_zipIdx_lt_and_get hzi
      change idx < E0.length at hidx_lt
      change E0[idx]'hidx_lt = e at he_eq
      obtain ⟨r, hr_rng, heq⟩ := List.mem_map.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hr_lt : r < 10 * K := List.mem_range.mp hr_rng
      have hperm_eq := lehmerPermList_getD_eq_decodedPerm (10 * K) tE
        (w.drop (vBits + idx * (10 * K * tE))) ⟨r, hr_lt⟩
      have hpr_lt : (lehmerPermList (10 * K) tE
          (w.drop (vBits + idx * (10 * K * tE)))).getD r 0 < 10 * K := by
        rw [hperm_eq]; exact (decodedPerm (10 * K) tE (w.drop (vBits + idx * (10 * K * tE)))
          ⟨r, hr_lt⟩).2
      refine Finset.mem_union_right _ ?_
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hu_eq, _, hr_eq⟩ := dfj25Vid_inj hK
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) h1
        have he1 : (E0[idx]'hidx_lt).1 = u := by rw [he_eq, hu_eq]
        have hmem : (⟨idx, hidx_lt⟩ : Fin E0.length) ∈ incIdx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he1⟩
        refine Finset.mem_image.mpr ⟨⟨idx, hidx_lt⟩, hmem, ?_⟩
        simp only [he1, ↓reduceIte]
        rw [he_eq, ← h2, hperm_eq]
        congr 1; exact congrArg Fin.val (congrArg _ (Fin.ext hr_eq.symm))
      · obtain ⟨hu_eq, _, hr_eq⟩ := dfj25Vid_inj hK (by simpa using hpr_lt)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) h2
        have he2 : (E0[idx]'hidx_lt).2 = u := by rw [he_eq, hu_eq]
        obtain ⟨_, _, hlt_e, _⟩ := mem_simpleEdgePairs_iff.mp (List.getElem_mem hidx_lt)
        change (E0[idx]'hidx_lt).1 < (E0[idx]'hidx_lt).2 at hlt_e
        have he1_ne : (E0[idx]'hidx_lt).1 ≠ u := by omega
        have hmem : (⟨idx, hidx_lt⟩ : Fin E0.length) ∈ incIdx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he2⟩
        refine Finset.mem_image.mpr ⟨⟨idx, hidx_lt⟩, hmem, ?_⟩
        simp only [he1_ne, ↓reduceIte]
        rw [he_eq, ← h1]
        congr 1
        have hinv : (decodedPerm (10 * K) tE (w.drop (vBits + idx * (10 * K * tE))))⁻¹
            ⟨rem, hside⟩ = ⟨r, hr_lt⟩ := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          apply Fin.ext; rw [hperm_eq] at hr_eq; exact hr_eq.symm
        exact congrArg Fin.val hinv
  rcases hy.2 with h | h
  · exact hdir x y h (Or.inl ⟨rfl, rfl⟩)
  · exact hdir y x h (Or.inr ⟨rfl, rfl⟩)

private theorem dfj25Graph_maxDegree_right {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (w : List Bool) {u s : ℕ} (hs_lt : s < 9 * K) :
    ∃ N : Finset ℕ, N.card ≤ 25 ∧
      ∀ y : ℕ, (dfj25Graph K G0 w).toSimpleGraph.Adj (dfj25Vid K u true s) y → y ∈ N := by
  classical
  let N0 := G0.vertices.length
  let E0 := simpleEdgePairs G0
  let tV := dfj25VBitWidth N0 K
  let tE := dfj25EBitWidth E0.length K
  let vBits := N0 * (180 * K) * tV
  let x := dfj25Vid K u true s
  let πu := decodedPerm (180 * K) tV (w.drop (u * (180 * K * tV)))
  let gadNb : Finset ℕ := (Finset.univ : Finset (Fin 20)).image fun b =>
    dfj25Vid K u false ((πu⁻¹ ⟨20 * s + b.val, by have := b.2; omega⟩).val / 18)
  have hgad_card : gadNb.card ≤ 20 := Finset.card_image_le.trans (by simp)
  refine ⟨gadNb, hgad_card.trans (by omega), fun y hy => ?_⟩
  rw [Graph.toSimpleGraph_adj] at hy
  have hdir : ∀ a b : ℕ, (a, b) ∈ (dfj25Graph K G0 w).edges →
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) → y ∈ gadNb := by
    intro a b hab hpair
    rcases List.mem_append.mp hab with hvE | heE
    · obtain ⟨u', _, hp⟩ := List.mem_flatMap.mp hvE
      obtain ⟨p, hp_rng, heq⟩ := List.mem_map.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hp_lt : p < 180 * K := List.mem_range.mp hp_rng
      have hperm_eq := lehmerPermList_getD_eq_decodedPerm (180 * K) tV
        (w.drop (u' * (180 * K * tV))) ⟨p, hp_lt⟩
      have hpr_lt : (lehmerPermList (180 * K) tV
          (w.drop (u' * (180 * K * tV)))).getD p 0 / 20 < 9 * K := by
        rw [hperm_eq]
        have := (decodedPerm (180 * K) tV (w.drop (u' * (180 * K * tV))) ⟨p, hp_lt⟩).2; omega
      rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hb := (dfj25Vid_inj hK
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by simpa using hs_lt) h1).2.1
        cases hb
      · obtain ⟨hu_eq, _, hs_eq⟩ :=
          dfj25Vid_inj hK (by simpa using hpr_lt) (by simpa using hs_lt) h2
        subst hu_eq
        set q := (πu ⟨p, hp_lt⟩).val
        have hq_div : q / 20 = s := by rw [hperm_eq] at hs_eq; exact hs_eq
        refine Finset.mem_image.mpr ⟨⟨q % 20, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        have hq_eq : 20 * s + q % 20 = q := by rw [← hq_div]; exact Nat.div_add_mod q 20
        have hinv : πu⁻¹ ⟨20 * s + q % 20, by have := Nat.mod_lt q (by omega : 0 < 20); omega⟩ =
            ⟨p, hp_lt⟩ := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          exact Fin.ext hq_eq
        rw [hinv, ← h1]
    · obtain ⟨⟨e, idx⟩, _, hr⟩ := List.mem_flatMap.mp heE
      obtain ⟨r, hr_rng, heq⟩ := List.mem_map.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hr_lt : r < 10 * K := List.mem_range.mp hr_rng
      have hpr_lt : (lehmerPermList (10 * K) tE
          (w.drop (vBits + idx * (10 * K * tE)))).getD r 0 < 10 * K := by
        rw [lehmerPermList_getD_eq_decodedPerm (10 * K) tE _ ⟨r, hr_lt⟩]
        exact (decodedPerm (10 * K) tE (w.drop (vBits + idx * (10 * K * tE))) ⟨r, hr_lt⟩).2
      rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hb := (dfj25Vid_inj hK
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by simpa using hs_lt) h1).2.1
        cases hb
      · have hb := (dfj25Vid_inj hK (by simpa using hpr_lt) (by simpa using hs_lt) h2).2.1
        cases hb
  rcases hy.2 with h | h
  · exact hdir x y h (Or.inl ⟨rfl, rfl⟩)
  · exact hdir y x h (Or.inr ⟨rfl, rfl⟩)

theorem dfj25Graph_maxDegree {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (hnd : G0.vertices.Nodup) (hdeg6 : GraphHasMaxDegree 6 G0) (w : List Bool) :
    GraphHasMaxDegree 25 (dfj25Graph K G0 w) := by
  classical
  let N0 := G0.vertices.length
  let G := dfj25Graph K G0 w
  intro ⟨x, hx⟩
  have hx_lt : x < N0 * (19 * K) := List.mem_range.mp hx
  have hpos19 : 0 < 19 * K := by omega
  set u := x / (19 * K)
  set rem := x % (19 * K)
  have hu_lt : u < N0 := (Nat.div_lt_iff_lt_mul hpos19).mpr hx_lt
  have hrem_lt : rem < 19 * K := Nat.mod_lt _ hpos19
  have hx_decomp : x = u * (19 * K) + rem := by
    have := Nat.div_add_mod x (19 * K); rw [mul_comm] at this; exact this.symm
  suffices hset : ∃ N : Finset ℕ, N.card ≤ 25 ∧ ∀ y : ℕ, G.toSimpleGraph.Adj x y → y ∈ N by
    obtain ⟨N, hNcard, hN⟩ := hset
    have hle : (Finset.univ.filter fun y : {v // v ∈ G.vertices} => G.induced.Adj ⟨x, hx⟩ y).card ≤
        N.card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun y hy => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact hN y.1 hy)
        (fun _ _ _ _ h => Subtype.ext h)
    exact hle.trans hNcard
  by_cases hside : rem < 10 * K
  · have hx_eq : x = dfj25Vid K u false rem := by simp [dfj25Vid, hx_decomp]
    rw [hx_eq]
    exact dfj25Graph_maxDegree_left hK hnd hdeg6 w hu_lt hside
  · have hx_eq : x = dfj25Vid K u true (rem - 10 * K) := by
      simp only [dfj25Vid, ↓reduceIte]; omega
    rw [hx_eq]
    exact dfj25Graph_maxDegree_right hK w (by omega)

/-! ### Deterministic YES-instance lower bound on `numIS (dfj25Graph K G0 w)` -/

theorem dfj25Graph_yes_lower {K : ℕ} (hK : 1 ≤ K) {G0 : Graph}
    (hnd : G0.vertices.Nodup) {I : Finset ℕ} (hIsub : I ⊆ G0.vertices.toFinset)
    (hIind : G0.toSimpleGraph.IsIndepSet (I : Set ℕ)) (w : List Bool) :
    2 ^ ((9 * G0.vertices.length + I.card) * K) ≤ numIS (dfj25Graph K G0 w) := by
  classical
  set N0 := G0.vertices.length
  set E0 := simpleEdgePairs G0
  set tV := dfj25VBitWidth N0 K
  set tE := dfj25EBitWidth E0.length K
  set vBits := N0 * (180 * K) * tV
  let Iidx : Finset (Fin N0) := Finset.univ.filter fun u => G0.vertices[u.val] ∈ I
  have hIidx_card : Iidx.card = I.card := by
    refine Finset.card_bij (fun (u : Fin N0) _ => G0.vertices[u.val])
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u₁ _ u₂ _ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
      (fun v hv => ?_)
    have hvG : v ∈ G0.vertices := List.mem_toFinset.mp (hIsub hv)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvG
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  -- Build a large independent-set pool `P ⊆ vertices.toFinset`: `L_u` for `u ∈ Iidx`, `R_u` for `u
  -- ∉ Iidx`.
  let blockOf (u : Fin N0) : Finset ℕ :=
    if u ∈ Iidx then (Finset.range (10 * K)).image (dfj25Vid K u.val false)
    else (Finset.range (9 * K)).image (dfj25Vid K u.val true)
  let P : Finset ℕ := (Finset.univ : Finset (Fin N0)).biUnion blockOf
  have hP_card : P.card = (9 * N0 + I.card) * K := by
    rw [Finset.card_biUnion]
    · have hblk : ∀ u : Fin N0, (blockOf u).card = 9 * K + (if u ∈ Iidx then K else 0) := by
        intro u
        dsimp only [blockOf]
        split_ifs
        · rw [Finset.card_image_of_injOn, Finset.card_range]
          · omega
          · intro r₁ h1 r₂ h2 heq
            exact (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp h1)
              (by simpa using Finset.mem_range.mp h2) heq).2.2
        · rw [Finset.card_image_of_injOn, Finset.card_range]
          · omega
          · intro r₁ h1 r₂ h2 heq
            exact (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp h1)
              (by simpa using Finset.mem_range.mp h2) heq).2.2
      simp_rw [hblk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        hIidx_card]
      ring
    · intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 => by
        dsimp only [blockOf] at h1 h2
        split_ifs at h1 h2 <;>
        · obtain ⟨r₁, hr1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨r₂, hr2, heq⟩ := Finset.mem_image.mp h2
          exact hne (Fin.ext (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hr2)
            (by simpa using Finset.mem_range.mp hr1) heq).1.symm)
  have hP_sub : P ⊆ (dfj25Graph K G0 w).vertices.toFinset := by
    intro x hx
    rw [List.mem_toFinset]
    change x ∈ List.range (N0 * (19 * K))
    rw [List.mem_range]
    obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx
    dsimp only [blockOf] at hxu
    split_ifs at hxu <;>
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxu
      exact dfj25Vid_lt u.2 (by simpa using Finset.mem_range.mp hr)
  have hP_indep : (dfj25Graph K G0 w).toSimpleGraph.IsIndepSet (P : Set ℕ) := by
    intro a ha b hb _ hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    suffices hno : ∀ x y : ℕ, (x, y) ∈ (dfj25Graph K G0 w).edges → x ∈ P → y ∈ P → False by
      rcases hadj.2 with h | h
      · exact hno a b h ha hb
      · exact hno b a h hb ha
    intro x y hxy hx hy
    obtain ⟨ux, _, hxb⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨uy, _, hyb⟩ := Finset.mem_biUnion.mp hy
    rcases List.mem_append.mp hxy with hvE | heE
    · obtain ⟨u, _, hp⟩ := List.mem_flatMap.mp hvE
      obtain ⟨p, hp_rng, heq⟩ := List.mem_map.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hp_lt : p < 180 * K := List.mem_range.mp hp_rng
      have hpr_lt : (lehmerPermList (180 * K) tV (w.drop (u * (180 * K * tV)))).getD p 0 / 20 <
          9 * K := by
        rw [lehmerPermList_getD_eq_decodedPerm (180 * K) tV _ ⟨p, hp_lt⟩]
        have := (decodedPerm (180 * K) tV (w.drop (u * (180 * K * tV))) ⟨p, hp_lt⟩).2; omega
      dsimp only [blockOf] at hxb hyb
      split_ifs at hxb with hxI
      · obtain ⟨rx, hrx, hxeq⟩ := Finset.mem_image.mp hxb
        have hux : ux.val = u := (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hrx)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hxeq).1
        split_ifs at hyb with hyI
        · obtain ⟨ry, hry, hyeq⟩ := Finset.mem_image.mp hyb
          cases (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hry)
            (by simpa using hpr_lt) hyeq).2.1
        · obtain ⟨ry, hry, hyeq⟩ := Finset.mem_image.mp hyb
          have huy : uy.val = u := (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hry)
            (by simpa using hpr_lt) hyeq).1
          exact hyI ((Fin.ext (huy.trans hux.symm)) ▸ hxI)
      · obtain ⟨rx, hrx, hxeq⟩ := Finset.mem_image.mp hxb
        cases (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hrx)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hxeq).2.1
    · obtain ⟨⟨e, idx⟩, hzi, hr⟩ := List.mem_flatMap.mp heE
      obtain ⟨hidx_lt, he_eq⟩ := mem_zipIdx_lt_and_get hzi
      obtain ⟨r, hr_rng, heq⟩ := List.mem_map.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hr_lt : r < 10 * K := List.mem_range.mp hr_rng
      have hpr_lt : (lehmerPermList (10 * K) tE
          (w.drop (vBits + idx * (10 * K * tE)))).getD r 0 < 10 * K := by
        rw [lehmerPermList_getD_eq_decodedPerm (10 * K) tE _ ⟨r, hr_lt⟩]
        exact (decodedPerm (10 * K) tE _ ⟨r, hr_lt⟩).2
      dsimp only [blockOf] at hxb hyb
      split_ifs at hxb with hxI
      · split_ifs at hyb with hyI
        · obtain ⟨rx, hrx, hxeq⟩ := Finset.mem_image.mp hxb
          obtain ⟨ry, hry, hyeq⟩ := Finset.mem_image.mp hyb
          have hux : ux.val = e.1 := (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hrx)
            (by simpa using hr_lt) hxeq).1
          have huy : uy.val = e.2 := (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hry)
            (by simpa using hpr_lt) hyeq).1
          obtain ⟨_, _, _, hadj⟩ := mem_simpleEdgePairs_iff.mp (he_eq ▸ List.getElem_mem hidx_lt)
          have hm1 : G0.vertices[e.1] ∈ I := by
            have h := (Finset.mem_filter.mp hxI).2
            convert h using 2; exact hux.symm
          have hm2 : G0.vertices[e.2] ∈ I := by
            have h := (Finset.mem_filter.mp hyI).2
            convert h using 2; exact huy.symm
          exact hIind hm1 hm2 hadj.ne hadj
        · obtain ⟨ry, hry, hyeq⟩ := Finset.mem_image.mp hyb
          cases (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hry)
            (by simpa using hpr_lt) hyeq).2.1
      · obtain ⟨rx, hrx, hxeq⟩ := Finset.mem_image.mp hxb
        cases (dfj25Vid_inj hK (by simpa using Finset.mem_range.mp hrx)
          (by simpa using hr_lt) hxeq).2.1
  -- Every subset `S ⊆ P` is an independent set of `dfj25Graph K G0 w`!
  rw [numIS_eq_card]
  have hsub : P.powerset ⊆ (dfj25Graph K G0 w).vertices.toFinset.powerset.filter fun S =>
      (dfj25Graph K G0 w).toSimpleGraph.IsIndepSet (S : Set ℕ) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSP.trans hP_sub), ?_⟩
    intro a ha b hb hne hadj
    exact hP_indep (hSP ha) (hSP hb) hne hadj
  calc 2 ^ ((9 * N0 + I.card) * K) = P.powerset.card := by rw [Finset.card_powerset, hP_card]
    _ ≤ _ := Finset.card_le_card hsub


end Papers.arxiv_1001_4987
