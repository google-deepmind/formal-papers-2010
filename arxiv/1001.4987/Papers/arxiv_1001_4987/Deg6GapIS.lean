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
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomized degree-6 gap-IS reduction from MAX-E3SAT (construction and specification)

This module defines the polynomial-time seeded reduction `deg6Graph` from
`GapMaxExactThreeSAT (199/200) (176/200)` to maximum-degree-`6` graphs:

* Each clause of `φ` is replicated `M = N₀ + 10 * φ.length + 1` times to obtain `ψ` of length
  `m' = M * φ.length`.
* Each clause `j < m'` is represented by a triangle `{3j, 3j + 1, 3j + 2}`.
* Each distinct variable `v = V[u]` with `d_v` occurrences in `ψ` receives a bipartite
  consistency gadget `H_u` on sides `A_u` (`true`) and `B_u` (`false`), each of size
  `n_u = 3 * d_v ≥ 3 * M ≥ N₀`, joined by 5 seeded Lehmer permutations read contiguously inside
  block `u` of the seed.
* Each literal occurrence `(j, p)` of `(v, pol)` with occurrence rank `rk < d_v` attaches its
  clause vertex `3j + p` to the 3 dedicated vertices `3*rk + 0, 3*rk + 1, 3*rk + 2` on the
  opposite side `!pol` of `H_u`.

This file proves polynomial-time computability of `deg6SeedLen` and `deg6Graph`, structural list
lemmas, and `deg6Graph_spec` (nodup vertex list, `21 * m'` vertices, maximum degree `≤ 6`).
The YES/NO independent-set gap analysis lives in `Deg6GapISAnalysis.lean`.

## Main definitions

* `Papers.arxiv_1001_4987.repMult`
* `Papers.arxiv_1001_4987.deg6SeedLen`
* `Papers.arxiv_1001_4987.deg6Graph`
* `Papers.arxiv_1001_4987.GraphIndepCardBound`

## Main results

* `Papers.arxiv_1001_4987.computableInPolyTime_deg6SeedLen`
* `Papers.arxiv_1001_4987.computableInPolyTime_deg6Graph`
* `Papers.arxiv_1001_4987.deg6Graph_spec`
* `Papers.arxiv_1001_4987.graphIndepCardBound_iff`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Construction parameters and vertex encoding -/

/-- Clause replication factor ensuring every variable gadget has size `≥ 3 * N₀` and total union
failure probability `< 1 / 20`. -/
@[expose] def repMult (N0 : ℕ) (φ : CNF ℕ) : ℕ :=
  N0 + 10 * φ.length + 1

theorem one_le_repMult (N0 : ℕ) (φ : CNF ℕ) : 1 ≤ repMult N0 φ := by
  unfold repMult; omega

theorem add_le_repMult (N0 : ℕ) (φ : CNF ℕ) : N0 + 10 * φ.length + 1 ≤ repMult N0 φ := by
  unfold repMult; omega

/-- Replicate each clause of `φ` `M` times. -/
@[expose] def replicateCNF (M : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.flatMap (List.replicate M)

/-- Bit-width `t` per Lehmer step for replicated formula length `m'`. -/
@[expose] def deg6BitWidth (m' : ℕ) : ℕ :=
  2 * (9 * m') + 4

/-- Seed bit-stride per variable block (holding 5 permutations of size `≤ 9 * m'`). -/
@[expose] def deg6VarStride (m' : ℕ) : ℕ :=
  5 * (9 * m' * deg6BitWidth m')

theorem mul_deg6BitWidth_le_deg6VarStride {m' nu : ℕ} (hnu : nu ≤ 9 * m') :
    5 * nu * deg6BitWidth m' ≤ deg6VarStride m' := by
  unfold deg6VarStride
  calc 5 * nu * deg6BitWidth m' = 5 * (nu * deg6BitWidth m') := by ring
    _ ≤ 5 * (9 * m' * deg6BitWidth m') :=
        Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ hnu)

/-- Total random seed length (in bits) required by `deg6Graph N0 φ`. -/
@[expose] def deg6SeedLen (N0 : ℕ) (φ : CNF ℕ) : ℕ :=
  let ψ := replicateCNF (repMult N0 φ) φ
  ψ.distinctVars.length * deg6VarStride ψ.length

/-- Unique vertex ID for side `b : Bool`, slot `r < 9 * m'`, variable index `u` in `deg6Graph`. -/
@[expose] def deg6VarVid (m' u r : ℕ) (b : Bool) : ℕ :=
  3 * m' + (u * (9 * m') + r) * 2 + b.toNat

/-- Seeded degree-`≤ 6` graph associated to `φ : CNF ℕ` and bit-seed `w : List Bool`. -/
@[expose] def deg6Graph (N0 : ℕ) (φ : CNF ℕ) (w : List Bool) : Graph :=
  let ψ := replicateCNF (repMult N0 φ) φ
  let m' := ψ.length
  let V := ψ.distinctVars
  let lits := ψ.flatten
  let vars := lits.map Prod.fst
  let t := deg6BitWidth m'
  let varStr := deg6VarStride m'
  let clauseVerts := List.range (3 * m')
  let varVerts := V.zipIdx.flatMap fun vu =>
    (List.range (3 * vars.count vu.1)).flatMap fun r =>
      [deg6VarVid m' vu.2 r false, deg6VarVid m' vu.2 r true]
  let triEdges := (List.range m').flatMap fun j =>
    [(3 * j, 3 * j + 1), (3 * j + 1, 3 * j + 2), (3 * j + 2, 3 * j)]
  let attachEdges := lits.zipIdx.flatMap fun li =>
    let u := V.idxOf li.1.1
    let rk := (vars.take li.2).count li.1.1
    [(li.2, deg6VarVid m' u (3 * rk) (!li.1.2)),
     (li.2, deg6VarVid m' u (3 * rk + 1) (!li.1.2)),
     (li.2, deg6VarVid m' u (3 * rk + 2) (!li.1.2))]
  let matchEdges := V.zipIdx.flatMap fun vu =>
    let nu := 3 * vars.count vu.1
    (List.range 5).flatMap fun c =>
      let perm := lehmerPermList nu t (w.drop (vu.2 * varStr + c * (nu * t)))
      (List.range nu).map fun r =>
        (deg6VarVid m' vu.2 r true, deg6VarVid m' vu.2 (perm.getD r 0) false)
  ⟨clauseVerts ++ varVerts, triEdges ++ attachEdges ++ matchEdges⟩

/-- Decoded permutation `Equiv.Perm (Fin nu)` for a bit-slice `bs` of `lehmerPermList`. -/
noncomputable def decodedPerm (nu t : ℕ) (bs : List Bool) : Equiv.Perm (Fin nu) :=
  lehmerEquiv nu fun i : Fin nu =>
    ⟨msbVal ((bs.drop (i.val * t)).take t) % (nu - i.val), Nat.mod_lt _ (by omega)⟩

theorem decodedPerm_eq (nu t : ℕ) (bs : List Bool) :
    decodedPerm nu t bs = lehmerEquiv nu fun i : Fin nu =>
      ⟨msbVal ((bs.drop (i.val * t)).take t) % (nu - i.val), Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Computably decidable predicate asserting every independent set `S` of `G` satisfies
`200 * S.card ≤ bound`. -/
@[expose] def GraphIndepCardBound (G : Graph) (bound : ℕ) : Prop :=
  ∀ S ∈ G.vertices.toFinset.powerset,
    (∀ e ∈ G.edges, e.1 ≠ e.2 → ¬ (e.1 ∈ S ∧ e.2 ∈ S)) → 200 * S.card ≤ bound

instance instDecidableGraphIndepCardBound (G : Graph) (bound : ℕ) :
    Decidable (GraphIndepCardBound G bound) := by
  unfold GraphIndepCardBound; infer_instance

theorem graphIndepCardBound_iff (G : Graph) (bound : ℕ) :
    GraphIndepCardBound G bound ↔
      ∀ S : Finset ℕ, S ⊆ G.vertices.toFinset →
        G.toSimpleGraph.IsIndepSet (S : Set ℕ) → 200 * S.card ≤ bound := by
  constructor
  · intro h S hS hInd
    refine h S (Finset.mem_powerset.mpr hS) fun e he hne ⟨h1, h2⟩ => ?_
    exact hInd h1 h2 hne ((Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl he⟩)
  · intro h S hS hNoEdge
    refine h S (Finset.mem_powerset.mp hS) fun a ha b hb hne hadj => ?_
    rw [Graph.toSimpleGraph_adj] at hadj
    rcases hadj.2 with he | he
    · exact hNoEdge (a, b) he hne ⟨ha, hb⟩
    · exact hNoEdge (b, a) he (Ne.symm hne) ⟨hb, ha⟩

/-! ### Polynomial-time computability of `deg6SeedLen` and `deg6Graph` -/

private theorem computableInPolyTime_listCountUnary {α : Type} {encA : α ↪ List Bool}
    {l : α → List ℕ} {x : α → ℕ}
    (hl : ComputableInPolyTime l encA (encList encNat))
    (hx : ComputableInPolyTime x encA encNat) :
    ComputableInPolyTime (fun a => (l a).count (x a)) encA encUnary := by
  have hfilt : ComputableInPolyTime (fun a => (l a).filter fun y => decide (y = x a))
      encA (encList encNat) :=
    ComputableInPolyTime.filterWithInput hl
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encA encNat)
        (hx.comp (ComputableInPolyTime.fst encA encNat)))
  exact ((ComputableInPolyTime.length encNat).comp hfilt).of_enc_eq fun a => by
    simp only [Function.comp_apply]
    rw [List.count_eq_length_filter]
    congr 1

private theorem computableInPolyTime_replicateCNF (N0 : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => replicateCNF (repMult N0 φ) φ) encCNF encCNF := by
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    CNF.computableInPolyTime_length ComputableInPolyTime.id'
  have hM : ComputableInPolyTime (repMult N0) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const N0)
        (ComputableInPolyTime.unary_mul' (.const 10) hlen))
      (.const 1)
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.replicate (hM.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_deg6VarVid_binary {α : Type} {encA : α ↪ List Bool}
    {m' u r : α → ℕ} {b : α → Bool}
    (hm' : ComputableInPolyTime m' encA encUnary)
    (hu : ComputableInPolyTime u encA encUnary)
    (hr : ComputableInPolyTime r encA encNat)
    (hb : ComputableInPolyTime b encA encBool) :
    ComputableInPolyTime (fun a => deg6VarVid (m' a) (u a) (r a) (b a)) encA encNat := by
  have hmN := ComputableInPolyTime.unary_to_binary.comp hm'
  have huN := ComputableInPolyTime.unary_to_binary.comp hu
  have hbN : ComputableInPolyTime (fun a => (b a).toNat) encA encNat :=
    (hb.ite' (.const 1) (.const 0)).of_enc_eq fun a => by cases b a <;> rfl
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 3) hmN)
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' huN (ComputableInPolyTime.binary_mul' (.const 9) hmN))
          hr)
        (.const 2)))
    hbN

theorem computableInPolyTime_deg6SeedLen (N0 : ℕ) :
    ComputableInPolyTime (deg6SeedLen N0) encCNF encUnary := by
  have hψ := computableInPolyTime_replicateCNF N0
  have hm' : ComputableInPolyTime (fun φ => (replicateCNF (repMult N0 φ) φ).length)
      encCNF encUnary := CNF.computableInPolyTime_length hψ
  have hVlen : ComputableInPolyTime (fun φ => (replicateCNF (repMult N0 φ) φ).distinctVars.length)
      encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp
      ((CNF.computableInPolyTime_distinctVars encNat).comp hψ)
  have ht : ComputableInPolyTime (fun φ => deg6BitWidth (replicateCNF (repMult N0 φ) φ).length)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.unary_mul' (.const 9) hm'))
      (.const 4)
  have hstr : ComputableInPolyTime
      (fun φ => deg6VarStride (replicateCNF (repMult N0 φ) φ).length) encCNF encUnary :=
    ComputableInPolyTime.unary_mul' (.const 5)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' (.const 9) hm') ht)
  exact ComputableInPolyTime.unary_mul' hVlen hstr

theorem computableInPolyTime_deg6Graph (N0 : ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => deg6Graph N0 p.1 p.2)
      (encPair encCNF encBits) encGraph := by
  let encIn := encPair encCNF encBits
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.1) encIn encCNF :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hψ : ComputableInPolyTime (fun p : CNF ℕ × List Bool => replicateCNF (repMult N0 p.1) p.1)
      encIn encCNF := (computableInPolyTime_replicateCNF N0).comp hφ
  have hm' : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => (replicateCNF (repMult N0 p.1) p.1).length) encIn encUnary :=
    CNF.computableInPolyTime_length hψ
  have hV : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => (replicateCNF (repMult N0 p.1) p.1).distinctVars)
      encIn (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).comp hψ
  have hlits : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => (replicateCNF (repMult N0 p.1) p.1).flatten)
      encIn (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.flatMapWithInput (f := fun _ (c : Clause ℕ) => c) hψ
      (ComputableInPolyTime.snd encIn (encList (encPair encNat encBool)))).of_enc_eq fun p => by
      congr 1
      exact List.flatMap_id.symm
  have hvars : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => (replicateCNF (repMult N0 p.1) p.1).flatten.map Prod.fst)
      encIn (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encBool)).comp hlits
  have ht : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => deg6BitWidth (replicateCNF (repMult N0 p.1) p.1).length)
      encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.unary_mul' (.const 9) hm'))
      (.const 4)
  have hvarStr : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => deg6VarStride (replicateCNF (repMult N0 p.1) p.1).length)
      encIn encUnary :=
    ComputableInPolyTime.unary_mul' (.const 5)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' (.const 9) hm') ht)
  have hclauseV : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => List.range (3 * (replicateCNF (repMult N0 p.1) p.1).length))
      encIn (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul' (.const 3) hm'))).of_enc_eq
      fun _ => by simp
  have hVzip : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => (replicateCNF (repMult N0 p.1) p.1).distinctVars.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hV
  have hvarV : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool =>
        let ψ := replicateCNF (repMult N0 p.1) p.1
        let vars := ψ.flatten.map Prod.fst
        ψ.distinctVars.zipIdx.flatMap fun vu =>
          (List.range (3 * vars.count vu.1)).flatMap fun r =>
            [deg6VarVid ψ.length vu.2 r false, deg6VarVid ψ.length vu.2 r true])
      encIn (encList encNat) := by
    let encPV := encPair encIn (encPair encNat encUnary)
    have hpv_in : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.1)
        encPV encIn := ComputableInPolyTime.fst _ _
    have hpv_v : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.2.1)
        encPV encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hpv_u : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.2.2)
        encPV encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hnu : ComputableInPolyTime
        (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) =>
          3 * ((replicateCNF (repMult N0 q.1.1) q.1.1).flatten.map Prod.fst).count q.2.1)
        encPV encUnary :=
      ComputableInPolyTime.unary_mul' (.const 3)
        (computableInPolyTime_listCountUnary (hvars.comp hpv_in) hpv_v)
    have hpair_r : ComputableInPolyTime
        (fun q : ((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
          [deg6VarVid (replicateCNF (repMult N0 q.1.1.1) q.1.1.1).length q.1.2.2 q.2 false,
           deg6VarVid (replicateCNF (repMult N0 q.1.1.1) q.1.1.1).length q.1.2.2 q.2 true])
        (encPair encPV encUnary) (encList encNat) := by
      have hm1 := hm'.comp (hpv_in.comp (ComputableInPolyTime.fst encPV encUnary))
      have hu1 := hpv_u.comp (ComputableInPolyTime.fst encPV encUnary)
      have hr1 := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encPV encUnary)
      have hv0 := computableInPolyTime_deg6VarVid_binary hm1 hu1 hr1 (.const false)
      have hv1 := computableInPolyTime_deg6VarVid_binary hm1 hu1 hr1 (.const true)
      exact ComputableInPolyTime.cons' hv0 (ComputableInPolyTime.cons' hv1 (.const []))
    exact ComputableInPolyTime.flatMapWithInput hVzip
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hnu) hpair_r)
  have htri : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool =>
        (List.range (replicateCNF (repMult N0 p.1) p.1).length).flatMap fun j =>
          [(3 * j, 3 * j + 1), (3 * j + 1, 3 * j + 2), (3 * j + 2, 3 * j)])
      encIn (encList (encPair encNat encNat)) := by
    have hj0 : ComputableInPolyTime (fun j : ℕ => 3 * j) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (.const 3) ComputableInPolyTime.id')
    have hj1 : ComputableInPolyTime (fun j : ℕ => 3 * j + 1) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 3) ComputableInPolyTime.id') (.const 1))
    have hj2 : ComputableInPolyTime (fun j : ℕ => 3 * j + 2) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 3) ComputableInPolyTime.id') (.const 2))
    have hbody : ComputableInPolyTime
        (fun j : ℕ => [(3 * j, 3 * j + 1), (3 * j + 1, 3 * j + 2), (3 * j + 2, 3 * j)])
        encUnary (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.cons' (hj0.prod hj1)
        (ComputableInPolyTime.cons' (hj1.prod hj2)
          (ComputableInPolyTime.cons' (hj2.prod hj0) (.const [])))
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm')
      (hbody.comp (ComputableInPolyTime.snd encIn encUnary))
  have hattach : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool =>
        let ψ := replicateCNF (repMult N0 p.1) p.1
        let V := ψ.distinctVars
        let lits := ψ.flatten
        let vars := lits.map Prod.fst
        lits.zipIdx.flatMap fun li =>
          let u := V.idxOf li.1.1
          let rk := (vars.take li.2).count li.1.1
          [(li.2, deg6VarVid ψ.length u (3 * rk) (!li.1.2)),
           (li.2, deg6VarVid ψ.length u (3 * rk + 1) (!li.1.2)),
           (li.2, deg6VarVid ψ.length u (3 * rk + 2) (!li.1.2))])
      encIn (encList (encPair encNat encNat)) := by
    let encPL := encPair encIn (encPair (encPair encNat encBool) encUnary)
    have hpl_in : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) => q.1)
        encPL encIn := ComputableInPolyTime.fst _ _
    have hpl_v : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) => q.2.1.1)
        encPL encNat :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hpl_pol : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) => !q.2.1.2)
        encPL encBool :=
      ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hpl_idx : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) => q.2.2)
        encPL encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hpl_idxN : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) => q.2.2)
        encPL encNat := ComputableInPolyTime.unary_to_binary.comp hpl_idx
    have hu : ComputableInPolyTime
        (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) =>
          (replicateCNF (repMult N0 q.1.1) q.1.1).distinctVars.idxOf q.2.1.1)
        encPL encUnary :=
      (ComputableInPolyTime.idxOf encNat).comp ((hV.comp hpl_in).prod hpl_v)
    have hrk : ComputableInPolyTime
        (fun q : (CNF ℕ × List Bool) × (Literal ℕ × ℕ) =>
          (((replicateCNF (repMult N0 q.1.1) q.1.1).flatten.map Prod.fst).take q.2.2).count q.2.1.1)
        encPL encUnary :=
      computableInPolyTime_listCountUnary
        (ComputableInPolyTime.listTakeWithInput (hvars.comp hpl_in) hpl_idx) hpl_v
    have hr0 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (.const 3) hrk)
    have hr1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 3) hrk) (.const 1))
    have hr2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 3) hrk) (.const 2))
    have hv0 := computableInPolyTime_deg6VarVid_binary (hm'.comp hpl_in) hu hr0 hpl_pol
    have hv1 := computableInPolyTime_deg6VarVid_binary (hm'.comp hpl_in) hu hr1 hpl_pol
    have hv2 := computableInPolyTime_deg6VarVid_binary (hm'.comp hpl_in) hu hr2 hpl_pol
    exact ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encBool)).comp hlits)
      (ComputableInPolyTime.cons' (hpl_idxN.prod hv0)
        (ComputableInPolyTime.cons' (hpl_idxN.prod hv1)
          (ComputableInPolyTime.cons' (hpl_idxN.prod hv2) (.const []))))
  have hmatch : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool =>
        let ψ := replicateCNF (repMult N0 p.1) p.1
        let m' := ψ.length
        let vars := ψ.flatten.map Prod.fst
        let t := deg6BitWidth m'
        let varStr := deg6VarStride m'
        ψ.distinctVars.zipIdx.flatMap fun vu =>
          let nu := 3 * vars.count vu.1
          (List.range 5).flatMap fun c =>
            let perm := lehmerPermList nu t (p.2.drop (vu.2 * varStr + c * (nu * t)))
            (List.range nu).map fun r =>
              (deg6VarVid m' vu.2 r true, deg6VarVid m' vu.2 (perm.getD r 0) false))
      encIn (encList (encPair encNat encNat)) := by
    let encPV := encPair encIn (encPair encNat encUnary)
    let encPVC := encPair encPV encUnary
    have hpv_in : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.1)
        encPV encIn := ComputableInPolyTime.fst _ _
    have hpv_v : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.2.1)
        encPV encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hpv_u : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.2.2)
        encPV encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hnu_pv : ComputableInPolyTime
        (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) =>
          3 * ((replicateCNF (repMult N0 q.1.1) q.1.1).flatten.map Prod.fst).count q.2.1)
        encPV encUnary :=
      ComputableInPolyTime.unary_mul' (.const 3)
        (computableInPolyTime_listCountUnary (hvars.comp hpv_in) hpv_v)
    have hpvc_pv : ComputableInPolyTime
        (fun q : ((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ => q.1) encPVC encPV :=
      ComputableInPolyTime.fst _ _
    have hpvc_c : ComputableInPolyTime
        (fun q : ((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ => q.2) encPVC encUnary :=
      ComputableInPolyTime.snd _ _
    have hpvc_in := hpv_in.comp hpvc_pv
    have hnu := hnu_pv.comp hpvc_pv
    have hu := hpv_u.comp hpvc_pv
    have hoff : ComputableInPolyTime
        (fun q : ((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
          let ψ := replicateCNF (repMult N0 q.1.1.1) q.1.1.1
          let nu := 3 * (ψ.flatten.map Prod.fst).count q.1.2.1
          q.1.2.2 * deg6VarStride ψ.length + q.2 * (nu * deg6BitWidth ψ.length))
        encPVC encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hu (hvarStr.comp hpvc_in))
        (ComputableInPolyTime.unary_mul' hpvc_c
          (ComputableInPolyTime.unary_mul' hnu (ht.comp hpvc_in)))
    have hperm : ComputableInPolyTime
        (fun q : ((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
          let ψ := replicateCNF (repMult N0 q.1.1.1) q.1.1.1
          let nu := 3 * (ψ.flatten.map Prod.fst).count q.1.2.1
          let t := deg6BitWidth ψ.length
          lehmerPermList nu t (q.1.1.2.drop (q.1.2.2 * deg6VarStride ψ.length + q.2 * (nu * t))))
        encPVC (encList encNat) :=
      computableInPolyTime_lehmerPermList.comp
        ((hnu.prod (ht.comp hpvc_in)).prod
          (ComputableInPolyTime.bitsDropWithInput (hw.comp hpvc_in) hoff))
    have hedge_r : ComputableInPolyTime
        (fun z : (((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ) × ℕ =>
          let ψ := replicateCNF (repMult N0 z.1.1.1.1) z.1.1.1.1
          let nu := 3 * (ψ.flatten.map Prod.fst).count z.1.1.2.1
          let t := deg6BitWidth ψ.length
          let perm := lehmerPermList nu t
            (z.1.1.1.2.drop (z.1.1.2.2 * deg6VarStride ψ.length + z.1.2 * (nu * t)))
          (deg6VarVid ψ.length z.1.1.2.2 z.2 true,
           deg6VarVid ψ.length z.1.1.2.2 (perm.getD z.2 0) false))
        (encPair encPVC encUnary) (encPair encNat encNat) := by
      have hz_pvc := ComputableInPolyTime.fst encPVC encUnary
      have hz_r := ComputableInPolyTime.snd encPVC encUnary
      have hm1 := hm'.comp (hpvc_in.comp hz_pvc)
      have hu1 := hu.comp hz_pvc
      have hpr_nat : ComputableInPolyTime
          (fun z : (((CNF ℕ × List Bool) × (ℕ × ℕ)) × ℕ) × ℕ =>
            let ψ := replicateCNF (repMult N0 z.1.1.1.1) z.1.1.1.1
            let nu := 3 * (ψ.flatten.map Prod.fst).count z.1.1.2.1
            let t := deg6BitWidth ψ.length
            (lehmerPermList nu t
              (z.1.1.1.2.drop (z.1.1.2.2 * deg6VarStride ψ.length + z.1.2 * (nu * t)))).getD
              z.2 0)
          (encPair encPVC encUnary) encNat :=
        (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
          ((hperm.comp hz_pvc).prod hz_r)
      have hvL := computableInPolyTime_deg6VarVid_binary hm1 hu1
        (ComputableInPolyTime.unary_to_binary.comp hz_r) (.const true)
      have hvR := computableInPolyTime_deg6VarVid_binary hm1 hu1 hpr_nat (.const false)
      exact hvL.prod hvR
    exact ComputableInPolyTime.flatMapWithInput hVzip
      (ComputableInPolyTime.flatMapWithInput (.const (List.range 5))
        (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnu) hedge_r))
  exact encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' hclauseV hvarV)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' htri hattach) hmatch)

/-! ### Structural helpers: replication, `zipIdx`, vertex injectivity, decoded matchings -/

theorem map_fst_zipIdx {α : Type*} (l : List α) : l.zipIdx.map Prod.fst = l := by
  suffices ∀ (k : ℕ), (l.zipIdx k).map Prod.fst = l from this 0
  induction l with
  | nil => intro _; rfl
  | cons a tl ih => intro k; simp [List.zipIdx_cons, ih (k + 1)]

theorem nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  have hge : ∀ (m : List α) (k : ℕ) (p : α × ℕ), p ∈ m.zipIdx k → k ≤ p.2 := by
    intro m
    induction m with
    | nil => intro _ _ hp; cases hp
    | cons a tl ih =>
      intro k p hp
      simp only [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact le_rfl
      · exact Nat.le_of_succ_le (ih (k + 1) p htl)
  suffices ∀ (k : ℕ), (l.zipIdx k).Nodup from this 0
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a tl ih =>
    intro k
    rw [List.zipIdx_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (k + 1)⟩
    have := hge tl (k + 1) (a, k) hmem
    omega

theorem mem_zipIdx_lt_and_get {α : Type*} {L : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ L.zipIdx) : ∃ hi : i < L.length, L[i]'hi = a := by
  have h0 := List.mem_zipIdx_iff_getElem?.mp h
  have hi : i < L.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h0; cases h0
  rw [List.getElem?_eq_getElem hi] at h0
  exact ⟨hi, Option.some.inj h0⟩

theorem replicateCNF_length (M : ℕ) (φ : CNF ℕ) :
    (replicateCNF M φ).length = M * φ.length := by
  unfold replicateCNF
  induction φ with
  | nil => simp
  | cons c tl ih => simp [ih]; ring

theorem replicateCNF_isExactThreeDistinct (M : ℕ) {φ : CNF ℕ}
    (hφ : φ.IsExactThreeDistinct) : (replicateCNF M φ).IsExactThreeDistinct := by
  intro c hc
  obtain ⟨c₀, hc₀, hrep⟩ := List.mem_flatMap.mp hc
  rw [List.mem_replicate] at hrep
  exact hrep.2 ▸ hφ c₀ hc₀

theorem replicateCNF_countUnsat (M : ℕ) (φ : CNF ℕ) (σ : ℕ → Bool) :
    (replicateCNF M φ).countUnsat σ = M * φ.countUnsat σ := by
  unfold replicateCNF CNF.countUnsat
  induction φ with
  | nil => simp
  | cons c tl ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_replicate, ih]
    cases (!Clause.eval σ c) <;> simp [Nat.mul_add, Nat.add_comm]

private theorem flatten_map_fst_eq_vars (ψ : CNF ℕ) : ψ.flatten.map Prod.fst = ψ.vars := rfl

theorem deg6Graph_vertices_eq (N0 : ℕ) (φ : CNF ℕ) (w : List Bool) :
    (deg6Graph N0 φ w).vertices =
      let ψ := replicateCNF (repMult N0 φ) φ
      List.range (3 * ψ.length) ++ ψ.distinctVars.zipIdx.flatMap fun vu =>
        (List.range (3 * (ψ.flatten.map Prod.fst).count vu.1)).flatMap fun r =>
          [deg6VarVid ψ.length vu.2 r false, deg6VarVid ψ.length vu.2 r true] := rfl

theorem flatten_length_of_e3 {ψ : CNF ℕ} (hψ : ψ.IsExactThreeDistinct) :
    ψ.flatten.length = 3 * ψ.length := by
  induction ψ with
  | nil => simp
  | cons c tl ih =>
    have hc : c.length = 3 := (hψ c List.mem_cons_self).1
    have htl : CNF.IsExactThreeDistinct tl := fun c' hc' => hψ c' (List.mem_cons_of_mem _ hc')
    simp only [List.flatten_cons, List.length_append, List.length_cons, hc, ih htl]
    ring

theorem flatten_getElem_of_e3 {L : CNF ℕ} (hL : L.IsExactThreeDistinct)
    (j : ℕ) (hj : j < L.length) (p : ℕ) (hp : p < 3) :
    L.flatten[3 * j + p]'(by rw [flatten_length_of_e3 hL]; omega) =
      L[j][p]'(by rw [(hL L[j] (List.getElem_mem hj)).1]; exact hp) := by
  induction L generalizing j with
  | nil => cases hj
  | cons c tl ih =>
    have hc : c.length = 3 := (hL c List.mem_cons_self).1
    have htl : CNF.IsExactThreeDistinct tl := fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')
    cases j with
    | zero =>
      simp only [List.flatten_cons, Nat.mul_zero, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ j' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      have hsub : 3 * (j' + 1) + p - c.length = 3 * j' + p := by omega
      simpa [hsub] using ih htl j' (by simpa using hj)

theorem deg6VarVid_ge (m' u r : ℕ) (b : Bool) : 3 * m' ≤ deg6VarVid m' u r b := by
  unfold deg6VarVid; omega

theorem deg6VarVid_inj {m' u₁ u₂ r₁ r₂ : ℕ} {b₁ b₂ : Bool}
    (hr₁ : r₁ < 9 * m') (hr₂ : r₂ < 9 * m')
    (heq : deg6VarVid m' u₁ r₁ b₁ = deg6VarVid m' u₂ r₂ b₂) :
    u₁ = u₂ ∧ r₁ = r₂ ∧ b₁ = b₂ := by
  unfold deg6VarVid at heq
  have hb1 : b₁.toNat < 2 := by cases b₁ <;> decide
  have hb2 : b₂.toNat < 2 := by cases b₂ <;> decide
  have hbe : b₁.toNat = b₂.toNat := by omega
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  have hmid : u₁ * (9 * m') + r₁ = u₂ * (9 * m') + r₂ := by omega
  have hpos : 0 < 9 * m' := by omega
  have hdiv : u₁ = u₂ := by
    have h1 : (u₁ * (9 * m') + r₁) / (9 * m') = u₁ := by
      rw [mul_comm u₁, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₁, add_zero]
    have h2 : (u₂ * (9 * m') + r₂) / (9 * m') = u₂ := by
      rw [mul_comm u₂, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₂, add_zero]
    rw [← h1, ← h2, hmid]
  exact ⟨hdiv, by nlinarith, hb⟩

theorem sum_count_distinctVars (ψ : CNF ℕ) :
    (ψ.distinctVars.map fun v => (ψ.flatten.map Prod.fst).count v).sum =
      (ψ.flatten.map Prod.fst).length := by
  have hnd : ψ.distinctVars.Nodup := CNF.nodup_distinctVars ψ
  have hmem : ∀ x ∈ ψ.flatten.map Prod.fst, x ∈ ψ.distinctVars := fun x hx => by
    rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars]; exact hx
  suffices ∀ (V L : List ℕ), V.Nodup → (∀ x ∈ L, x ∈ V) →
    (V.map fun v => L.count v).sum = L.length from
    this ψ.distinctVars (ψ.flatten.map Prod.fst) hnd hmem
  intro V L hV hsub
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : a ∈ V := hsub a List.mem_cons_self
    have htl : ∀ x ∈ tl, x ∈ V := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hstep : (V.map fun v => (a :: tl).count v).sum =
        (V.map fun v => tl.count v).sum + (V.map fun v => if v == a then 1 else 0).sum := by
      clear ih htl ha hV hsub
      induction V with
      | nil => simp
      | cons v vs ihV =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihV, List.count_cons]
        by_cases h : v = a
        · subst h; simp; omega
        · have h' : a ≠ v := Ne.symm h
          simp [h, h']; omega
    have h1 : (V.map fun v => if v == a then 1 else 0).sum = 1 := by
      clear ih htl hstep hsub
      induction V with
      | nil => cases ha
      | cons v vs ihV =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hV
        rcases List.mem_cons.mp ha with rfl | hmem'
        · have hzero : (vs.map fun x => if x == a then 1 else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have hne : x ≠ a := fun h => hnot (h ▸ hx)
            simp [hne]
          simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, hzero, add_zero]
        · have hne : (v == a) = false := beq_false_of_ne (fun h => hnot (h ▸ hmem'))
          simp only [List.map_cons, List.sum_cons, hne, Bool.false_eq_true, ↓reduceIte, zero_add,
            ihV hnd' hmem']
    rw [hstep, ih htl, h1, List.length_cons]

theorem count_take_inj {L : List ℕ} {i₁ i₂ : ℕ}
    (h1 : i₁ < L.length) (h2 : i₂ < L.length) (hv : L[i₁] = L[i₂])
    (hc : (L.take i₁).count L[i₁] = (L.take i₂).count L[i₂]) : i₁ = i₂ := by
  by_contra hne
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this h2 h1 hv.symm hc.symm (Ne.symm hne) (by omega)
  have htake : L.take i₂ = L.take i₁ ++ L[i₁] :: (L.drop (i₁ + 1)).take (i₂ - (i₁ + 1)) := by
    have hsplit : L = L.take i₁ ++ L[i₁] :: L.drop (i₁ + 1) := by
      rw [← List.drop_eq_getElem_cons h1, List.take_append_drop]
    conv_lhs => rw [hsplit]
    have hlen1 : (L.take i₁).length = i₁ := List.length_take_of_le (le_of_lt h1)
    rw [List.take_append, hlen1, List.take_of_length_le (by omega)]
    congr 1
    have hsub : i₂ - i₁ = (i₂ - (i₁ + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
  rw [hv] at hc
  have hgt : (L.take i₁).count L[i₂] < (L.take i₂).count L[i₂] := by
    rw [htake, List.count_append, List.count_cons, hv]; simp
  omega

theorem count_take_lt_count {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (L.take i).count L[i] < L.count L[i] := by
  set x := L[i]
  have hsplit : L = L.take i ++ x :: L.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_rhs => rw [hsplit]
  rw [List.count_append, List.count_cons_self]
  omega

theorem lehmerPermList_getD_eq_decodedPerm (nu t : ℕ) (bs : List Bool) (r : Fin nu) :
    (lehmerPermList nu t bs).getD r.val 0 = (decodedPerm nu t bs r).val := by
  rw [lehmerPermList_eq_decode]
  dsimp only [decodedPerm]
  rw [lehmerEquiv_apply]
  exact (lehmerToPerm_apply (fun i : Fin nu =>
    ⟨msbVal ((bs.drop (i.val * t)).take t) % (nu - i.val), Nat.mod_lt _ (by omega)⟩) r).symm

theorem count_ge_mul_of_mem_replicate {M : ℕ} {φ : CNF ℕ}
    {v : ℕ} (hv : v ∈ (replicateCNF M φ).distinctVars) :
    M ≤ ((replicateCNF M φ).flatten.map Prod.fst).count v := by
  have hrep_c : ∀ (k : ℕ) (c : Clause ℕ),
      ((List.replicate k c).flatten.map Prod.fst).count v = k * (c.map Prod.fst).count v := by
    intro k c
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.count_append, ihk]
      ring
  have hcount_rep : ∀ (L : CNF ℕ),
      ((replicateCNF M L).flatten.map Prod.fst).count v = M * (L.flatten.map Prod.fst).count v := by
    intro L
    induction L with
    | nil => simp [replicateCNF]
    | cons c tl ih =>
      change ((List.replicate M c ++ replicateCNF M tl).flatten.map Prod.fst).count v =
        M * ((c ++ tl.flatten).map Prod.fst).count v
      rw [List.flatten_append, List.map_append, List.count_append, List.map_append,
        List.count_append, hrep_c, ih]
      ring
  rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars] at hv
  have hpos : 0 < ((replicateCNF M φ).flatten.map Prod.fst).count v := List.count_pos_iff.mpr hv
  rw [hcount_rep] at hpos ⊢
  have h1 : 1 ≤ (φ.flatten.map Prod.fst).count v := by
    rcases Nat.eq_zero_or_pos ((φ.flatten.map Prod.fst).count v) with h0 | hp
    · rw [h0, mul_zero] at hpos; exact absurd hpos (by omega)
    · exact hp
  exact le_trans (by omega : M ≤ M * 1) (Nat.mul_le_mul_left M h1)

/-! ### Graph size, vertex uniqueness, and maximum degree `≤ 6` -/

private theorem card_six_le (a b c d e f : ℕ) : ({a, b, c, d, e, f} : Finset ℕ).card ≤ 6 := by
  have h1 := Finset.card_insert_le a {b, c, d, e, f}
  have h2 := Finset.card_insert_le b {c, d, e, f}
  have h3 := Finset.card_insert_le c {d, e, f}
  have h4 := Finset.card_insert_le d {e, f}
  have h5 := Finset.card_insert_le e {f}
  simp only [Finset.card_singleton] at h5
  omega

theorem deg6Graph_spec (N0 : ℕ) (φ : CNF ℕ) (hφ : φ.IsExactThreeDistinct) (w : List Bool) :
    (deg6Graph N0 φ w).vertices.Nodup ∧
    (deg6Graph N0 φ w).vertices.length = 21 * (repMult N0 φ * φ.length) ∧
    GraphHasMaxDegree 6 (deg6Graph N0 φ w) := by
  classical
  set M := repMult N0 φ
  set ψ := replicateCNF M φ
  set m' := ψ.length
  set V := ψ.distinctVars
  set lits := ψ.flatten
  set vars := lits.map Prod.fst
  set t := deg6BitWidth m'
  set varStr := deg6VarStride m'
  have hm'_eq : m' = M * φ.length := replicateCNF_length M φ
  have hψ_e3 : ψ.IsExactThreeDistinct := replicateCNF_isExactThreeDistinct M hφ
  have hlits_len : lits.length = 3 * m' := flatten_length_of_e3 hψ_e3
  have hvars_len : vars.length = 3 * m' := by simp [vars, hlits_len]
  have hsum_c : (V.map fun v => vars.count v).sum = 3 * m' := by
    rw [sum_count_distinctVars ψ, hvars_len]
  have hcnt_le : ∀ v : ℕ, 3 * vars.count v ≤ 9 * m' := fun v => by
    have : vars.count v ≤ vars.length := List.count_le_length
    omega
  -- 1. `vertices.Nodup`.
  have hnodup : (deg6Graph N0 φ w).vertices.Nodup := by
    change (List.range (3 * m') ++ V.zipIdx.flatMap fun vu =>
      (List.range (3 * vars.count vu.1)).flatMap fun r =>
        [deg6VarVid m' vu.2 r false, deg6VarVid m' vu.2 r true]).Nodup
    rw [List.nodup_append]
    refine ⟨List.nodup_range, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun vu _ => ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun r _ => ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
          unfold deg6VarVid; simp
        · exact List.nodup_range.pairwise_of_forall_ne fun r₁ hr₁ r₂ hr₂ hne =>
            List.disjoint_left.mpr fun x h1 h2 => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
              have hr1' : r₁ < 9 * m' := lt_of_lt_of_le (List.mem_range.mp hr₁) (hcnt_le vu.1)
              have hr2' : r₂ < 9 * m' := lt_of_lt_of_le (List.mem_range.mp hr₂) (hcnt_le vu.1)
              rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
                exact hne (deg6VarVid_inj hr1' hr2' h).2.1
      · refine (nodup_zipIdx V).pairwise_of_forall_ne fun vu₁ h1 vu₂ h2 hne =>
          List.disjoint_left.mpr fun x hm1 hm2 => by
            obtain ⟨r₁, hr₁, hx1⟩ := List.mem_flatMap.mp hm1
            obtain ⟨r₂, hr₂, hx2⟩ := List.mem_flatMap.mp hm2
            have hr1' : r₁ < 9 * m' := lt_of_lt_of_le (List.mem_range.mp hr₁) (hcnt_le vu₁.1)
            have hr2' : r₂ < 9 * m' := lt_of_lt_of_le (List.mem_range.mp hr₂) (hcnt_le vu₂.1)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
            have hu_eq : vu₁.2 = vu₂.2 := by
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
                exact (deg6VarVid_inj hr1' hr2' h).1
            obtain ⟨hi1, hv1⟩ := mem_zipIdx_lt_and_get h1
            obtain ⟨hi2, hv2⟩ := mem_zipIdx_lt_and_get h2
            have hval : vu₁.1 = vu₂.1 := by rw [← hv1, ← hv2]; congr 1
            exact hne (Prod.ext hval hu_eq)
    · intro a ha b hb hab
      subst hab
      have hlt : a < 3 * m' := List.mem_range.mp ha
      obtain ⟨vu, _, hr⟩ := List.mem_flatMap.mp hb
      obtain ⟨r, _, hpair⟩ := List.mem_flatMap.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact absurd (deg6VarVid_ge m' vu.2 r false) (by omega)
      · exact absurd (deg6VarVid_ge m' vu.2 r true) (by omega)
  -- 2. `vertices.length = 21 * m'`.
  have hlen : (deg6Graph N0 φ w).vertices.length = 21 * (M * φ.length) := by
    rw [← hm'_eq]
    change (List.range (3 * m') ++ V.zipIdx.flatMap fun vu =>
      (List.range (3 * vars.count vu.1)).flatMap fun r =>
        [deg6VarVid m' vu.2 r false, deg6VarVid m' vu.2 r true]).length = 21 * m'
    rw [List.length_append, List.length_range, List.length_flatMap]
    have hinner : (V.zipIdx.map fun vu =>
        ((List.range (3 * vars.count vu.1)).flatMap fun r =>
          [deg6VarVid m' vu.2 r false, deg6VarVid m' vu.2 r true]).length).sum =
        6 * (V.map fun v => vars.count v).sum := by
      have hlen_in : ∀ vu : ℕ × ℕ,
          ((List.range (3 * vars.count vu.1)).flatMap fun r =>
            [deg6VarVid m' vu.2 r false, deg6VarVid m' vu.2 r true]).length =
          6 * vars.count vu.1 := fun vu => by
        rw [List.length_flatMap]; simp; omega
      simp_rw [hlen_in]
      calc (V.zipIdx.map fun vu => 6 * vars.count vu.1).sum
          = ((V.zipIdx.map Prod.fst).map fun v => 6 * vars.count v).sum := by
            rw [List.map_map]; rfl
        _ = (V.map fun v => 6 * vars.count v).sum := by rw [map_fst_zipIdx]
        _ = 6 * (V.map fun v => vars.count v).sum := by
            clear hsum_c
            induction V with
            | nil => simp
            | cons v vs ih => simp [ih]; ring
    rw [hinner, hsum_c]; omega
  -- 3. `GraphHasMaxDegree 6`.
  have hdeg : GraphHasMaxDegree 6 (deg6Graph N0 φ w) := by
    intro ⟨v, hv⟩
    let G := deg6Graph N0 φ w
    suffices hset : ∃ N : Finset ℕ, N.card ≤ 6 ∧
        ∀ u : ℕ, G.toSimpleGraph.Adj v u → u ∈ N by
      obtain ⟨N, hNcard, hN⟩ := hset
      have hle : (Finset.univ.filter fun u : {x // x ∈ G.vertices} =>
            G.induced.Adj ⟨v, hv⟩ u).card ≤ N.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun u hu => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hN u.1 hu)
          (fun _ _ _ _ h => Subtype.ext h)
      exact hle.trans hNcard
    rcases List.mem_append.mp hv with hcl | hvar
    · -- Clause vertex `v < 3 * m'`.
      have hv_lt : v < 3 * m' := List.mem_range.mp hcl
      have hv_lits : v < lits.length := by omega
      set j := v / 3
      set li := lits[v]'hv_lits
      set u0 := V.idxOf li.1
      set rk0 := (vars.take v).count li.1
      refine ⟨{3 * j, 3 * j + 1, 3 * j + 2,
        deg6VarVid m' u0 (3 * rk0) (!li.2),
        deg6VarVid m' u0 (3 * rk0 + 1) (!li.2),
        deg6VarVid m' u0 (3 * rk0 + 2) (!li.2)}, card_six_le _ _ _ _ _ _, fun x hx => ?_⟩
      · rw [Graph.toSimpleGraph_adj] at hx
        obtain ⟨hne_vx, hedges⟩ := hx
        have hmem_e : ∀ a b : ℕ, (a, b) ∈ G.edges → a = v ∨ b = v →
            (if a = v then b else a) ∈ ({3 * j, 3 * j + 1, 3 * j + 2,
              deg6VarVid m' u0 (3 * rk0) (!li.2),
              deg6VarVid m' u0 (3 * rk0 + 1) (!li.2),
              deg6VarVid m' u0 (3 * rk0 + 2) (!li.2)} : Finset ℕ) := by
          intro a b hab hside
          rcases List.mem_append.mp hab with h12 | hmatch
          · rcases List.mem_append.mp h12 with htri | hatt
            · obtain ⟨j', _, htri'⟩ := List.mem_flatMap.mp htri
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htri'
              have hj' : j' = j := by
                rcases htri' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  rcases hside with h | h <;> omega
              subst hj'
              rcases htri' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases hside with h | h <;> (split_ifs <;> first | omega | simp_all)
            · obtain ⟨⟨l, idx⟩, hzi, h3⟩ := List.mem_flatMap.mp hatt
              obtain ⟨hlt_idx, hl_eq⟩ := mem_zipIdx_lt_and_get hzi
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
              have hidx_v : idx = v := by
                rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  rcases hside with h | h
                all_goals
                  first
                  | exact h
                  | (have hge : 3 * m' ≤ v := h ▸ deg6VarVid_ge m' _ _ _; omega)
              subst hidx_v
              have hli : l = li := hl_eq.symm
              subst hli
              rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals
                simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                first
                | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · obtain ⟨vu, _, h5⟩ := List.mem_flatMap.mp hmatch
            obtain ⟨c, _, hr⟩ := List.mem_flatMap.mp h5
            obtain ⟨r, _, heq⟩ := List.mem_map.mp hr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rcases hside with h | h <;>
              (have hge : 3 * m' ≤ v := h ▸ deg6VarVid_ge m' _ _ _; omega)
        rcases hedges with h | h
        · simpa using hmem_e v x h (Or.inl rfl)
        · have hne : x ≠ v := Ne.symm hne_vx
          simpa [hne] using hmem_e x v h (Or.inr rfl)
    · -- Variable vertex `v = deg6VarVid m' u r b`.
      obtain ⟨⟨v0, u⟩, hvu, hr_mem⟩ := List.mem_flatMap.mp hvar
      obtain ⟨r, hr_rng, hb_mem⟩ := List.mem_flatMap.mp hr_mem
      obtain ⟨hu_lt, hv0_eq⟩ := mem_zipIdx_lt_and_get hvu
      set nu := 3 * vars.count v0
      have hr_lt : r < nu := List.mem_range.mp hr_rng
      have hr_lt9 : r < 9 * m' := lt_of_lt_of_le hr_lt (hcnt_le v0)
      have hb_ex : ∃ b : Bool, v = deg6VarVid m' u r b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
        rcases hb_mem with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      obtain ⟨b, rfl⟩ := hb_ex
      let matchNb : Finset ℕ := (Finset.univ : Finset (Fin 5)).image fun c =>
        let π := decodedPerm nu t (w.drop (u * varStr + c.val * (nu * t)))
        if b then deg6VarVid m' u (π ⟨r, hr_lt⟩).val false
        else deg6VarVid m' u (π⁻¹ ⟨r, hr_lt⟩).val true
      have hmatch_card : matchNb.card ≤ 5 := by
        calc matchNb.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
          _ = 5 := by simp
      let attSet : Finset ℕ := (Finset.range lits.length).filter fun idx =>
        ∃ h : idx < lits.length, lits[idx].1 = v0 ∧ (vars.take idx).count v0 = r / 3
      have hatt_card : attSet.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ h1 i₂ h2 => ?_
        simp only [attSet, Finset.mem_filter, Finset.mem_range] at h1 h2
        obtain ⟨hi1, hv1, hc1⟩ := h1.2
        obtain ⟨hi2, hv2, hc2⟩ := h2.2
        have hi1' : i₁ < vars.length := by simp [vars, hi1]
        have hi2' : i₂ < vars.length := by simp [vars, hi2]
        have hvv1 : vars[i₁]'hi1' = v0 := by simp [vars, hv1]
        have hvv2 : vars[i₂]'hi2' = v0 := by simp [vars, hv2]
        exact count_take_inj hi1' hi2' (hvv1.trans hvv2.symm) (by rw [hvv1, hvv2, hc1, hc2])
      refine ⟨matchNb ∪ attSet, (Finset.card_union_le _ _).trans (by omega), fun x hx => ?_⟩
      rw [Graph.toSimpleGraph_adj] at hx
      obtain ⟨_, hedges⟩ := hx
      have hdir : ∀ a d : ℕ, (a, d) ∈ G.edges →
          (a = deg6VarVid m' u r b ∧ d = x) ∨ (a = x ∧ d = deg6VarVid m' u r b) →
          x ∈ matchNb ∪ attSet := by
        intro a d had hpair
        rcases List.mem_append.mp had with h12 | hm
        · rcases List.mem_append.mp h12 with htri | hatt
          · obtain ⟨j', hj', htri'⟩ := List.mem_flatMap.mp htri
            have hj'_lt : j' < m' := List.mem_range.mp hj'
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htri'
            rcases htri' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hpair with ⟨h, _⟩ | ⟨_, h⟩
            all_goals
              have := deg6VarVid_ge m' u r b
              omega
          · obtain ⟨⟨l, idx⟩, hzi, h3⟩ := List.mem_flatMap.mp hatt
            obtain ⟨hlt_idx, hl_eq⟩ := mem_zipIdx_lt_and_get hzi
            change idx < lits.length at hlt_idx
            change lits[idx]'hlt_idx = l at hl_eq
            have hlt_v : l.1 ∈ V := by
              rw [CNF.mem_distinctVars, ← flatten_map_fst_eq_vars]
              exact List.mem_map.mpr ⟨l, hl_eq ▸ List.getElem_mem hlt_idx, rfl⟩
            have hrk_lt : (vars.take idx).count l.1 < vars.count l.1 := by
              have hidx_v : idx < vars.length := by rw [hvars_len]; omega
              have hget_v : vars[idx]'hidx_v = l.1 := by simp only [vars, List.getElem_map, hl_eq]
              simpa [hget_v] using count_take_lt_count hidx_v
            have h3rk_lt : 3 * (vars.take idx).count l.1 + 2 < 9 * m' := by
              have := hcnt_le l.1; omega
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
            have hx_idx : x = idx ∧ V.idxOf l.1 = u ∧ (vars.take idx).count l.1 = r / 3 := by
              rcases h3 with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [ha] at h1; exact absurd (h1 ▸ deg6VarVid_ge m' u r b) (by omega)
              · rw [hd] at h2
                change deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1) (!l.2) =
                  deg6VarVid m' u r b at h2
                obtain ⟨hu', hr', _⟩ := deg6VarVid_inj (by omega) hr_lt9 h2
                exact ⟨h1.symm.trans ha, hu', by omega⟩
              · rw [ha] at h1; exact absurd (h1 ▸ deg6VarVid_ge m' u r b) (by omega)
              · rw [hd] at h2
                change deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 1) (!l.2) =
                  deg6VarVid m' u r b at h2
                obtain ⟨hu', hr', _⟩ := deg6VarVid_inj (by omega) hr_lt9 h2
                exact ⟨h1.symm.trans ha, hu', by omega⟩
              · rw [ha] at h1; exact absurd (h1 ▸ deg6VarVid_ge m' u r b) (by omega)
              · rw [hd] at h2
                change deg6VarVid m' (V.idxOf l.1) (3 * (vars.take idx).count l.1 + 2) (!l.2) =
                  deg6VarVid m' u r b at h2
                obtain ⟨hu', hr', _⟩ := deg6VarVid_inj (by omega) hr_lt9 h2
                exact ⟨h1.symm.trans ha, hu', by omega⟩
            obtain ⟨rfl, hu_att, hrk_att⟩ := hx_idx
            have hl1 : l.1 = v0 := by
              have hi_lt : V.idxOf l.1 < V.length := List.idxOf_lt_length_iff.mpr hlt_v
              have hg := List.getElem_idxOf hi_lt
              rw [← hv0_eq, ← hg]; simp only [hu_att]; rfl
            refine Finset.mem_union_right _ ?_
            simp only [attSet, Finset.mem_filter, Finset.mem_range]
            exact ⟨hlt_idx, hlt_idx, by rw [hl_eq, hl1], by rw [← hl1]; exact hrk_att⟩
        · obtain ⟨⟨v', u'⟩, hvu', h5⟩ := List.mem_flatMap.mp hm
          obtain ⟨c, hc5, hr'⟩ := List.mem_flatMap.mp h5
          obtain ⟨r', hr'rng, heq⟩ := List.mem_map.mp hr'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨hu'_lt, hv'_eq⟩ := mem_zipIdx_lt_and_get hvu'
          set nu' := 3 * vars.count v'
          have hr'_lt : r' < nu' := List.mem_range.mp hr'rng
          have hpr_eq := lehmerPermList_getD_eq_decodedPerm nu' t
            (w.drop (u' * varStr + c * (nu' * t))) ⟨r', hr'_lt⟩
          have hr'_lt9 : r' < 9 * m' := lt_of_lt_of_le hr'_lt (hcnt_le v')
          have hpr_lt9 : (lehmerPermList nu' t
              (w.drop (u' * varStr + c * (nu' * t)))).getD r' 0 < 9 * m' := by
            rw [hpr_eq]
            exact lt_of_lt_of_le (decodedPerm nu' t _ ⟨r', hr'_lt⟩).2 (hcnt_le v')
          have hc_lt : c < 5 := List.mem_range.mp hc5
          refine Finset.mem_union_left _ ?_
          simp only [matchNb, Finset.mem_image, Finset.mem_univ, true_and]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain ⟨hu_eq, hr_eq, hb_eq⟩ := deg6VarVid_inj hr'_lt9 hr_lt9 h1
            dsimp only at hu_eq hr_eq hb_eq
            subst hr_eq; subst hb_eq
            have hv'_v0 : v' = v0 := by rw [← hv'_eq, ← hv0_eq]; congr 1
            subst hv'_v0
            refine ⟨⟨c, hc_lt⟩, ?_⟩
            simp only [↓reduceIte]
            rw [← h2, hpr_eq, hu_eq]
          · obtain ⟨hu_eq, hr_eq, hb_eq⟩ := deg6VarVid_inj hpr_lt9 hr_lt9 h2
            dsimp only at hu_eq hr_eq hb_eq
            subst hb_eq
            have hv'_v0 : v' = v0 := by rw [← hv'_eq, ← hv0_eq]; congr 1
            subst hv'_v0
            refine ⟨⟨c, hc_lt⟩, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hinv : (decodedPerm nu t (w.drop (u * varStr + c * (nu * t))))⁻¹ ⟨r, hr_lt⟩ =
                ⟨r', hr'_lt⟩ := by
              rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
              apply Fin.ext
              rw [hpr_eq] at hr_eq
              simpa [nu', nu, hu_eq] using hr_eq.symm
            rw [hinv, ← h1, hu_eq]
      rcases hedges with h | h
      · exact hdir (deg6VarVid m' u r b) x h (Or.inl ⟨rfl, rfl⟩)
      · exact hdir x (deg6VarVid m' u r b) h (Or.inr ⟨rfl, rfl⟩)
  exact ⟨hnodup, hlen, hdeg⟩

end Papers.arxiv_1001_4987
