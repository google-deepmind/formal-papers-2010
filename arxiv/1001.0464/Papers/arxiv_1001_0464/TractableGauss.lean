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

public import Papers.arxiv_1001_0464.BSSAlgo
public import Papers.arxiv_1001_0464.HolantDefs
public import Papers.arxiv_1001_0464.TractableGaussCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Mod-4 Quadratic Gauss-Sum Holant Algorithms

Proves polynomial-time computability of `gaussElim` and `graphQuadForm`, establishing
`BSSPolyTime` for `Hol(1, -1)`, `Hol(i, i)`, and `Hol(-i, -i)` (`Corollary neatLittleTrick`,
`Kowalczyk.tex:974-990`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM

/-! ### Polynomial-Time Computability of `gaussStep` and `gaussElim` -/

private theorem length_encBool_eq (b : Bool) : (encBool b).length = (encBool false).length := by
  cases b <;> rfl

private theorem length_encZ4_eq (z : Z4) : (encZ4 z).length = (encZ4 (false, false)).length := by
  cases z with
  | mk a b =>
      simp only [length_encPair, length_encBool_eq a, length_encBool_eq b]

private theorem length_encList_bool (l : List Bool) :
    (encList encBool l).length = (2 * (encBool false).length + 1) * l.length := by
  rw [length_encList]
  have h : (l.map fun x => 2 * (encBool x).length + 1) =
      List.replicate l.length (2 * (encBool false).length + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [h, List.sum_replicate, smul_eq_mul, mul_comm]

private theorem length_encList_z4 (l : List Z4) :
    (encList encZ4 l).length = (2 * (encZ4 (false, false)).length + 1) * l.length := by
  rw [length_encList]
  have h : (l.map fun x => 2 * (encZ4 x).length + 1) =
      List.replicate l.length (2 * (encZ4 (false, false)).length + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [h, List.sum_replicate, smul_eq_mul, mul_comm]

private theorem length_encList_boolMat_le {A B : List (List Bool)}
    (hlen : A.length ≤ B.length)
    (hrow : ∀ i (hi : i < A.length), (A[i]'hi).length ≤ (B[i]'(lt_of_lt_of_le hi hlen)).length) :
    (encList (encList encBool) A).length ≤ (encList (encList encBool) B).length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
      cases B with
      | nil => simp at hlen
      | cons b bs =>
          rw [length_encList, length_encList, List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons]
          have h0 : a.length ≤ b.length := hrow 0 (by simp)
          have h1 : (encList encBool a).length ≤ (encList encBool b).length := by
            rw [length_encList_bool, length_encList_bool]
            exact Nat.mul_le_mul_left _ h0
          have h2 := ih (B := bs) (by simpa using hlen) (fun i hi =>
            hrow (i + 1) (Nat.succ_lt_succ hi))
          rw [length_encList, length_encList] at h2
          omega

private theorem computableInPolyTime_add4 :
    ComputableInPolyTime (fun p : Z4 × Z4 => add4 p.1 p.2) (encPair encZ4 encZ4) encZ4 := by
  have ha1 : ComputableInPolyTime (fun p : Z4 × Z4 => p.1.1) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have ha2 : ComputableInPolyTime (fun p : Z4 × Z4 => p.1.2) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb1 : ComputableInPolyTime (fun p : Z4 × Z4 => p.2.1) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hb2 : ComputableInPolyTime (fun p : Z4 × Z4 => p.2.2) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.bool_xor.comp (ha1.prod hb1)).prod
    (ComputableInPolyTime.bool_xor.comp
      ((ComputableInPolyTime.bool_xor.comp (ha2.prod hb2)).prod
        (ComputableInPolyTime.bool_and.comp (ha1.prod hb1))))

private theorem computableInPolyTime_mul4 :
    ComputableInPolyTime (fun p : Z4 × Z4 => mul4 p.1 p.2) (encPair encZ4 encZ4) encZ4 := by
  have ha1 : ComputableInPolyTime (fun p : Z4 × Z4 => p.1.1) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have ha2 : ComputableInPolyTime (fun p : Z4 × Z4 => p.1.2) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb1 : ComputableInPolyTime (fun p : Z4 × Z4 => p.2.1) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hb2 : ComputableInPolyTime (fun p : Z4 × Z4 => p.2.2) (encPair encZ4 encZ4) encBool :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.bool_and.comp (ha1.prod hb1)).prod
    (ComputableInPolyTime.bool_xor.comp
      ((ComputableInPolyTime.bool_and.comp (ha1.prod hb2)).prod
        (ComputableInPolyTime.bool_and.comp (ha2.prod hb1))))

private theorem computableInPolyTime_dropAt {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun q : ℕ × List α => dropAt q.1 q.2)
      (encPair encUnary (encList encA)) (encList encA) := by
  let encQ := encPair encUnary (encList encA)
  have hP : ComputableInPolyTime (fun q : ℕ × List α => q.1) encQ encUnary :=
    ComputableInPolyTime.fst _ _
  have hZip : ComputableInPolyTime (fun q : ℕ × List α => q.2.zipIdx) encQ
      (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp (ComputableInPolyTime.snd _ _)
  have hFilt : ComputableInPolyTime
      (fun q : ℕ × List α => q.2.zipIdx.filter fun x => decide (x.2 ≠ q.1))
      encQ (encList (encPair encA encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hZip ?_
    let encM := encPair encQ (encPair encA encUnary)
    have h1 : ComputableInPolyTime (fun r : (ℕ × List α) × (α × ℕ) => r.2.2) encM encUnary :=
      (ComputableInPolyTime.snd encA encUnary).comp
        (ComputableInPolyTime.snd encQ (encPair encA encUnary))
    have h2 : ComputableInPolyTime (fun r : (ℕ × List α) × (α × ℕ) => r.1.1) encM encUnary :=
      hP.comp (ComputableInPolyTime.fst _ _)
    convert ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' h1 h2) using 1
    funext r; by_cases h : r.2.2 = r.1.1 <;> simp [h]
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encA encUnary)).comp hFilt

private theorem computableInPolyTime_updateLCase1 :
    ComputableInPolyTime (fun q : Z4 × (List Bool × List Z4) => updateLCase1 q.1 q.2.1 q.2.2)
      (encPair encZ4 (encPair (encList encBool) (encList encZ4))) (encList encZ4) := by
  let encQ := encPair encZ4 (encPair (encList encBool) (encList encZ4))
  have hW : ComputableInPolyTime (fun q : Z4 × (List Bool × List Z4) => q.1) encQ encZ4 :=
    ComputableInPolyTime.fst _ _
  have hR0 : ComputableInPolyTime (fun q : Z4 × (List Bool × List Z4) => q.2.1) encQ
      (encList encBool) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hL : ComputableInPolyTime (fun q : Z4 × (List Bool × List Z4) => q.2.2) encQ
      (encList encZ4) := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encZ4).comp hL) ?_
  let encM := encPair encQ (encPair encZ4 encUnary)
  have hQ : ComputableInPolyTime (fun r : (Z4 × (List Bool × List Z4)) × (Z4 × ℕ) => r.1)
      encM encQ := ComputableInPolyTime.fst _ _
  have hVal : ComputableInPolyTime (fun r : (Z4 × (List Bool × List Z4)) × (Z4 × ℕ) => r.2.1)
      encM encZ4 := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hIdx : ComputableInPolyTime (fun r : (Z4 × (List Bool × List Z4)) × (Z4 × ℕ) => r.2.2)
      encM encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hCond := ComputableInPolyTime.listGetDWithInput (hR0.comp hQ) hIdx false
  exact ComputableInPolyTime.ite' hCond
    (computableInPolyTime_add4.comp (hVal.prod (hW.comp hQ))) hVal

private theorem computableInPolyTime_updateACase1 :
    ComputableInPolyTime (fun q : List Bool × List (List Bool) => updateACase1 q.1 q.2)
      (encPair (encList encBool) (encList (encList encBool))) (encList (encList encBool)) := by
  let encQ := encPair (encList encBool) (encList (encList encBool))
  have hR0 : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encQ
      (encList encBool) := ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.2) encQ
      (encList (encList encBool)) := ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.zipIdx (encList encBool)).comp hA) ?_
  let encM := encPair encQ (encPair (encList encBool) encUnary)
  have hQ : ComputableInPolyTime (fun r : (List Bool × List (List Bool)) × (List Bool × ℕ) => r.1)
      encM encQ := ComputableInPolyTime.fst _ _
  have hRow : ComputableInPolyTime
      (fun r : (List Bool × List (List Bool)) × (List Bool × ℕ) => r.2.1)
      encM (encList encBool) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hJ : ComputableInPolyTime (fun r : (List Bool × List (List Bool)) × (List Bool × ℕ) => r.2.2)
      encM encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encBool).comp hRow) ?_
  let encN := encPair encM (encPair encBool encUnary)
  have hM : ComputableInPolyTime
      (fun s : ((List Bool × List (List Bool)) × (List Bool × ℕ)) × (Bool × ℕ) => s.1)
      encN encM := ComputableInPolyTime.fst _ _
  have hCell : ComputableInPolyTime
      (fun s : ((List Bool × List (List Bool)) × (List Bool × ℕ)) × (Bool × ℕ) => s.2.1)
      encN encBool := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hK : ComputableInPolyTime
      (fun s : ((List Bool × List (List Bool)) × (List Bool × ℕ)) × (Bool × ℕ) => s.2.2)
      encN encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hNe : ComputableInPolyTime
      (fun s : ((List Bool × List (List Bool)) × (List Bool × ℕ)) × (Bool × ℕ) =>
        decide (s.1.2.2 ≠ s.2.2)) encN encBool := by
    convert ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' (hJ.comp hM) hK) using 1
    funext s; by_cases h : s.1.2.2 = s.2.2 <;> simp [h]
  have hRj := ComputableInPolyTime.listGetDWithInput (hR0.comp (hQ.comp hM)) (hJ.comp hM) false
  have hRk := ComputableInPolyTime.listGetDWithInput (hR0.comp (hQ.comp hM)) hK false
  exact ComputableInPolyTime.bool_xor.comp
    (hCell.prod (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hNe.prod hRj)).prod hRk)))

private theorem computableInPolyTime_updateLCase2 :
    ComputableInPolyTime
      (fun q : (Bool × Z4) × ((List Bool × List Bool) × List Z4) =>
        updateLCase2 q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2)
      (encPair (encPair encBool encZ4)
        (encPair (encPair (encList encBool) (encList encBool)) (encList encZ4)))
      (encList encZ4) := by
  let encQ := encPair (encPair encBool encZ4)
    (encPair (encPair (encList encBool) (encList encBool)) (encList encZ4))
  have hB0 : ComputableInPolyTime
      (fun q : (Bool × Z4) × ((List Bool × List Bool) × List Z4) => q.1.1) encQ encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hVp : ComputableInPolyTime
      (fun q : (Bool × Z4) × ((List Bool × List Bool) × List Z4) => q.1.2) encQ encZ4 :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hR0 : ComputableInPolyTime
      (fun q : (Bool × Z4) × ((List Bool × List Bool) × List Z4) => q.2.1.1) encQ
      (encList encBool) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hRp : ComputableInPolyTime
      (fun q : (Bool × Z4) × ((List Bool × List Bool) × List Z4) => q.2.1.2) encQ
      (encList encBool) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hL : ComputableInPolyTime
      (fun q : (Bool × Z4) × ((List Bool × List Bool) × List Z4) => q.2.2) encQ (encList encZ4) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encZ4).comp hL) ?_
  let encM := encPair encQ (encPair encZ4 encUnary)
  have hQ : ComputableInPolyTime
      (fun r : ((Bool × Z4) × ((List Bool × List Bool) × List Z4)) × (Z4 × ℕ) => r.1)
      encM encQ := ComputableInPolyTime.fst _ _
  have hVal : ComputableInPolyTime
      (fun r : ((Bool × Z4) × ((List Bool × List Bool) × List Z4)) × (Z4 × ℕ) => r.2.1)
      encM encZ4 := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hK : ComputableInPolyTime
      (fun r : ((Bool × Z4) × ((List Bool × List Bool) × List Z4)) × (Z4 × ℕ) => r.2.2)
      encM encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hVpB := computableInPolyTime_mul4.comp
    ((hVp.comp hQ).prod ((ComputableInPolyTime.const true).prod (hB0.comp hQ)))
  have hRk := ComputableInPolyTime.listGetDWithInput (hR0.comp hQ) hK false
  have hRpk := ComputableInPolyTime.listGetDWithInput (hRp.comp hQ) hK false
  have hT1 := ComputableInPolyTime.ite' hRk (computableInPolyTime_add4.comp (hVal.prod hVpB)) hVal
  have hBit := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.bool_and.comp ((hB0.comp hQ).prod hRpk)).prod
      (ComputableInPolyTime.bool_and.comp (hRk.prod hRpk)))
  exact computableInPolyTime_add4.comp
    (hT1.prod ((ComputableInPolyTime.const false).prod hBit))

private theorem computableInPolyTime_updateACase2 :
    ComputableInPolyTime
      (fun q : Bool × ((List Bool × List Bool) × List (List Bool)) =>
        updateACase2 q.1 q.2.1.1 q.2.1.2 q.2.2)
      (encPair encBool (encPair (encPair (encList encBool) (encList encBool))
        (encList (encList encBool))))
      (encList (encList encBool)) := by
  let encQ := encPair encBool (encPair (encPair (encList encBool) (encList encBool))
    (encList (encList encBool)))
  have hVp1 : ComputableInPolyTime
      (fun q : Bool × ((List Bool × List Bool) × List (List Bool)) => q.1) encQ encBool :=
    ComputableInPolyTime.fst _ _
  have hR0 : ComputableInPolyTime
      (fun q : Bool × ((List Bool × List Bool) × List (List Bool)) => q.2.1.1) encQ
      (encList encBool) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hRp : ComputableInPolyTime
      (fun q : Bool × ((List Bool × List Bool) × List (List Bool)) => q.2.1.2) encQ
      (encList encBool) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hA : ComputableInPolyTime
      (fun q : Bool × ((List Bool × List Bool) × List (List Bool)) => q.2.2) encQ
      (encList (encList encBool)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.zipIdx (encList encBool)).comp hA) ?_
  let encM := encPair encQ (encPair (encList encBool) encUnary)
  have hQ : ComputableInPolyTime
      (fun r : (Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ) => r.1)
      encM encQ := ComputableInPolyTime.fst _ _
  have hRow : ComputableInPolyTime
      (fun r : (Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ) => r.2.1)
      encM (encList encBool) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hJ : ComputableInPolyTime
      (fun r : (Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ) => r.2.2)
      encM encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encBool).comp hRow) ?_
  let encN := encPair encM (encPair encBool encUnary)
  have hM : ComputableInPolyTime
      (fun s : ((Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ)) ×
        (Bool × ℕ) => s.1) encN encM := ComputableInPolyTime.fst _ _
  have hCell : ComputableInPolyTime
      (fun s : ((Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ)) ×
        (Bool × ℕ) => s.2.1) encN encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hK : ComputableInPolyTime
      (fun s : ((Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ)) ×
        (Bool × ℕ) => s.2.2) encN encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hNe : ComputableInPolyTime
      (fun s : ((Bool × ((List Bool × List Bool) × List (List Bool))) × (List Bool × ℕ)) ×
        (Bool × ℕ) => decide (s.1.2.2 ≠ s.2.2)) encN encBool := by
    convert ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' (hJ.comp hM) hK) using 1
    funext s; by_cases h : s.1.2.2 = s.2.2 <;> simp [h]
  have hR0j := ComputableInPolyTime.listGetDWithInput (hR0.comp (hQ.comp hM)) (hJ.comp hM) false
  have hRpj := ComputableInPolyTime.listGetDWithInput (hRp.comp (hQ.comp hM)) (hJ.comp hM) false
  have hR0k := ComputableInPolyTime.listGetDWithInput (hR0.comp (hQ.comp hM)) hK false
  have hRpk := ComputableInPolyTime.listGetDWithInput (hRp.comp (hQ.comp hM)) hK false
  have hD1 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp ((hVp1.comp (hQ.comp hM)).prod hR0j)).prod hR0k)
  have hD2 := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.bool_and.comp (hR0j.prod hRpk)).prod
      (ComputableInPolyTime.bool_and.comp (hRpj.prod hR0k)))
  have hDelta := ComputableInPolyTime.bool_xor.comp (hD1.prod hD2)
  exact ComputableInPolyTime.bool_xor.comp
    (hCell.prod (ComputableInPolyTime.bool_and.comp (hNe.prod hDelta)))

private theorem computableInPolyTime_gaussStep :
    ComputableInPolyTime gaussStep encGaussState encGaussState := by
  have hId : ComputableInPolyTime (fun st : GaussState => st) encGaussState encGaussState :=
    ComputableInPolyTime.id'
  have hKill : ComputableInPolyTime (fun st : GaussState => st.1) encGaussState encBool :=
    ComputableInPolyTime.fst _ _
  have hC : ComputableInPolyTime (fun st : GaussState => st.2.1) encGaussState encZ4 :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hL : ComputableInPolyTime (fun st : GaussState => st.2.2.1) encGaussState (encList encZ4) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hA : ComputableInPolyTime (fun st : GaussState => st.2.2.2.1) encGaussState
      (encList (encList encBool)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hFacs : ComputableInPolyTime (fun st : GaussState => st.2.2.2.2) encGaussState
      (encList encZ4) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hLlen := (ComputableInPolyTime.length encZ4).comp hL
  have hLnil := ComputableInPolyTime.decide_eq' hLlen (ComputableInPolyTime.const 0)
  have hL0 := ComputableInPolyTime.listGetDWithInput hL
    (ComputableInPolyTime.const 0) (false, false)
  have hLtail := (ComputableInPolyTime.tail (encA := encZ4)).comp hL
  have hA0 := ComputableInPolyTime.listGetDWithInput hA (ComputableInPolyTime.const 0) []
  have hR0 := (ComputableInPolyTime.tail (encA := encBool)).comp hA0
  have hA' := (ComputableInPolyTime.map (encA := encList encBool)
      (ComputableInPolyTime.tail (encA := encBool))).comp
    ((ComputableInPolyTime.tail (encA := encList encBool)).comp hA)
  -- Case 1 branch
  have hL01 : ComputableInPolyTime (fun st : GaussState => (st.2.2.1.getD 0 (false, false)).1)
      encGaussState encBool := (ComputableInPolyTime.fst _ _).comp hL0
  have hL02 : ComputableInPolyTime (fun st : GaussState => (st.2.2.1.getD 0 (false, false)).2)
      encGaussState encBool := (ComputableInPolyTime.snd _ _).comp hL0
  have hW := (ComputableInPolyTime.const (encOut := encBool) true).prod
    (ComputableInPolyTime.bool_not.comp hL02)
  have hFac1 : ComputableInPolyTime
      (fun st : GaussState =>
        if (st.2.2.1.getD 0 (false, false)).2 then (true, true) else (false, true))
      encGaussState encZ4 :=
    ComputableInPolyTime.ite' hL02
      (ComputableInPolyTime.const (encOut := encZ4) (true, true))
      (ComputableInPolyTime.const (encOut := encZ4) (false, true))
  have hCase1 := (ComputableInPolyTime.const (encOut := encBool) false).prod
    (hC.prod ((computableInPolyTime_updateLCase1.comp (hW.prod (hR0.prod hLtail))).prod
      ((computableInPolyTime_updateACase1.comp (hR0.prod hA')).prod
        (ComputableInPolyTime.cons' hFac1 hFacs))))
  -- Case 2 branches
  have hP : ComputableInPolyTime (fun st : GaussState => (st.2.2.2.1.getD 0 []).tail.findIdx id)
      encGaussState encUnary :=
    ComputableInPolyTime.findIdxWithInput hR0 (ComputableInPolyTime.snd _ _)
  have hLtailLen := (ComputableInPolyTime.length encZ4).comp hLtail
  have hPlt := ComputableInPolyTime.unary_lt.comp (hP.prod hLtailLen)
  have hVp := ComputableInPolyTime.listGetDWithInput hLtail hP (false, false)
  have hR0' := (computableInPolyTime_dropAt encBool).comp (hP.prod hR0)
  have hAp := ComputableInPolyTime.listGetDWithInput hA' hP []
  have hRp := (computableInPolyTime_dropAt encBool).comp (hP.prod hAp)
  have hL'' := (computableInPolyTime_dropAt encZ4).comp (hP.prod hLtail)
  have hA'' : ComputableInPolyTime
      (fun st : GaussState =>
        let p := (st.2.2.2.1.getD 0 []).tail.findIdx id
        let A' := st.2.2.2.1.tail.map List.tail
        (dropAt p A').map (dropAt p))
      encGaussState (encList (encList encBool)) := by
    have hD1 := (computableInPolyTime_dropAt (encList encBool)).comp (hP.prod hA')
    refine ComputableInPolyTime.mapWithInput hD1 ?_
    exact (computableInPolyTime_dropAt encBool).comp
      ((hP.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hC' := ComputableInPolyTime.ite' hL02 (computableInPolyTime_add4.comp (hC.prod hVp)) hC
  have hL2 := computableInPolyTime_updateLCase2.comp
    ((hL02.prod hVp).prod ((hR0'.prod hRp).prod hL''))
  have hA2 := computableInPolyTime_updateACase2.comp
    (((ComputableInPolyTime.fst _ _).comp hVp).prod ((hR0'.prod hRp).prod hA''))
  have hCase2b := (ComputableInPolyTime.const (encOut := encBool) false).prod
    (hC'.prod (hL2.prod (hA2.prod
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encZ4) (true, false))
        hFacs))))
  have hCase2aKill := (ComputableInPolyTime.const (encOut := encBool) true).prod
    (hC.prod ((ComputableInPolyTime.const (encOut := encList encZ4) []).prod
      ((ComputableInPolyTime.const (encOut := encList (encList encBool)) []).prod hFacs)))
  have hCase2aKeep := (ComputableInPolyTime.const (encOut := encBool) false).prod
    (hC.prod (hLtail.prod (hA'.prod
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encZ4) (true, false))
        hFacs))))
  have hCase2 := ComputableInPolyTime.ite' hPlt hCase2b
    (ComputableInPolyTime.ite' hL02 hCase2aKill hCase2aKeep)
  have hNonEmpty := ComputableInPolyTime.ite' hL01 hCase1 hCase2
  have hBody := ComputableInPolyTime.ite' hLnil hId hNonEmpty
  convert ComputableInPolyTime.ite' hKill hId hBody using 1
  funext st
  rcases st with ⟨killed, c, l, A, facs⟩
  cases killed
  · cases l with
    | nil => simp
    | cons l₀ lTail =>
        cases hl0 : l₀.1
        · simp only [Function.comp_apply, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
            List.tail_cons, gaussStep_cons_even hl0, hl0]
          simp
        · simp only [Function.comp_apply, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
            List.tail_cons, gaussStep_cons_odd hl0, hl0]
  · simp

private theorem encGaussState_gaussStep_le (st : GaussState) :
    (encGaussState (gaussStep st)).length ≤
      (encGaussState st).length + (2 * (encZ4 (false, false)).length + 1) := by
  rcases st with ⟨killed, c, l, A, facs⟩
  have hlen_eq : ∀ (k₁ k₂ : Bool) (c₁ c₂ : Z4) (l₁ l₂ : List Z4) (A₁ A₂ : List (List Bool))
      (f₁ f₂ : List Z4),
      l₁.length ≤ l₂.length →
      (encList (encList encBool) A₁).length ≤ (encList (encList encBool) A₂).length →
      f₁.length ≤ f₂.length + 1 →
      (encGaussState (k₁, (c₁, (l₁, (A₁, f₁))))).length ≤
        (encGaussState (k₂, (c₂, (l₂, (A₂, f₂))))).length +
          (2 * (encZ4 (false, false)).length + 1) := by
    intro k₁ k₂ c₁ c₂ l₁ l₂ A₁ A₂ f₁ f₂ hl hA hf
    simp only [length_encPair]
    simp only [length_encBool_eq k₁, length_encBool_eq k₂, length_encBool_eq c₁.1,
      length_encBool_eq c₁.2, length_encBool_eq c₂.1, length_encBool_eq c₂.2,
      length_encList_z4]
    have hL : (2 * (encZ4 (false, false)).length + 1) * l₁.length ≤
        (2 * (encZ4 (false, false)).length + 1) * l₂.length := Nat.mul_le_mul_left _ hl
    have hF : (2 * (encZ4 (false, false)).length + 1) * f₁.length ≤
        (2 * (encZ4 (false, false)).length + 1) * f₂.length +
          (2 * (encZ4 (false, false)).length + 1) := by
      calc (2 * (encZ4 (false, false)).length + 1) * f₁.length
          ≤ (2 * (encZ4 (false, false)).length + 1) * (f₂.length + 1) := Nat.mul_le_mul_left _ hf
        _ = (2 * (encZ4 (false, false)).length + 1) * f₂.length +
              (2 * (encZ4 (false, false)).length + 1) := by ring
    have hzk : (encZ4 (false, false)).length =
        2 * (encBool false).length + 1 + (encBool false).length :=
      length_encPair (enc₁ := encBool) (enc₂ := encBool) (false, false)
    omega
  by_cases hk : killed = true
  · subst hk; simp
  have hkf : killed = false := Bool.eq_false_iff.mpr hk
  subst hkf
  cases l with
  | nil => simp
  | cons l₀ lTail =>
      have hAtail_le : ∀ (M : List (List Bool)),
          (encList (encList encBool) (M.tail.map List.tail)).length ≤
            (encList (encList encBool) M).length := by
        intro M
        cases M with
        | nil => simp
        | cons r rs =>
            rw [List.tail_cons, length_encList (l := r :: rs), List.map_cons, List.sum_cons]
            have hsub : (encList (encList encBool) (rs.map List.tail)).length ≤
                (encList (encList encBool) rs).length :=
              length_encList_boolMat_le (by simp) (fun i hi => by
                have hi' : i < rs.length := by simpa using hi
                simp [List.length_tail])
            rw [length_encList (l := rs)] at hsub; omega
      by_cases hodd : l₀.1 = true
      · rw [gaussStep_cons_odd hodd]
        refine hlen_eq _ _ _ _ _ _ _ _ _ _ (by simp) ?_ (by simp)
        refine (length_encList_boolMat_le (B := A.tail.map List.tail) (by simp)
          fun i hi => by rw [updateACase1_getElem_length]).trans (hAtail_le A)
      · have heven : l₀.1 = false := Bool.eq_false_iff.mpr hodd
        rw [gaussStep_cons_even heven]; dsimp only
        by_cases hp : ((A.getD 0 []).tail).findIdx id < lTail.length
        · simp only [hp, ↓reduceIte]
          refine hlen_eq _ _ _ _ _ _ _ _ _ _
            (by simp only [updateLCase2_length, length_dropAt, List.length_cons]
                split_ifs; omega) ?_ (by simp)
          let A' := A.tail.map List.tail
          have hdrop_le : ∀ (p : ℕ) (M : List (List Bool)),
              (encList (encList encBool) ((dropAt p M).map (dropAt p))).length ≤
                (encList (encList encBool) M).length := by
            intro p M
            have h1 : ∀ l : List Bool, (encList encBool (dropAt p l)).length ≤
                (encList encBool l).length := fun l => by
              rw [length_encList_bool, length_encList_bool, length_dropAt]
              exact Nat.mul_le_mul_left _ (by split_ifs <;> omega)
            have h2 : ∀ L : List (List Bool),
                (encList (encList encBool) (L.map (dropAt p))).length ≤
                  (encList (encList encBool) L).length := fun L => by
              induction L with
              | nil => simp
              | cons r rs ihr =>
                  rw [List.map_cons, length_encList, length_encList, List.map_cons, List.map_cons,
                    List.sum_cons, List.sum_cons]
                  rw [length_encList, length_encList] at ihr
                  have := h1 r
                  omega
            have h3 : (encList (encList encBool) (dropAt p M)).length ≤
                (encList (encList encBool) M).length := by
              have hsum : ∀ (L : List (List Bool)) (k : ℕ),
                  ((L.eraseIdx k).map fun a => 2 * (encList encBool a).length + 1).sum ≤
                    (L.map fun a => 2 * (encList encBool a).length + 1).sum := by
                intro L
                induction L with
                | nil => intro _; simp
                | cons r rs ih =>
                    intro k
                    cases k with
                    | zero => simp
                    | succ k' =>
                        simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
                        have := ih k'
                        omega
              rw [dropAt_eq_eraseIdx, length_encList (l := M.eraseIdx p), length_encList (l := M)]
              have := hsum M p
              omega
            exact (h2 (dropAt p M)).trans h3
          let p := ((A.getD 0 []).tail).findIdx id
          refine (length_encList_boolMat_le (B := (dropAt p A').map (dropAt p))
            (by rw [updateACase2_length])
            fun i hi => by rw [updateACase2_getElem_length]).trans
              ((hdrop_le p A').trans (hAtail_le A))
        · simp only [hp, ↓reduceIte]
          by_cases hb₀ : l₀.2 = true
          · simp only [hb₀, ↓reduceIte]
            exact hlen_eq _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by omega)
          · simp only [hb₀]
            exact hlen_eq _ _ _ _ _ _ _ _ _ _ (by simp) (hAtail_le A) (by simp)

private theorem computableInPolyTime_gaussElim :
    ComputableInPolyTime (fun q : Z4 × (List Z4 × List (List Bool)) => gaussElim q.1 q.2.1 q.2.2)
      (encPair encZ4 (encPair (encList encZ4) (encList (encList encBool)))) encGaussState := by
  let encQ := encPair encZ4 (encPair (encList encZ4) (encList (encList encBool)))
  have hC : ComputableInPolyTime (fun q : Z4 × (List Z4 × List (List Bool)) => q.1) encQ encZ4 :=
    ComputableInPolyTime.fst _ _
  have hL : ComputableInPolyTime (fun q : Z4 × (List Z4 × List (List Bool)) => q.2.1) encQ
      (encList encZ4) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hA : ComputableInPolyTime (fun q : Z4 × (List Z4 × List (List Bool)) => q.2.2) encQ
      (encList (encList encBool)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hCount := (ComputableInPolyTime.length encZ4).comp hL
  have hInit : ComputableInPolyTime
      (fun q : Z4 × (List Z4 × List (List Bool)) => (false, (q.1, (q.2.1, (q.2.2, [])))))
      encQ encGaussState :=
    (ComputableInPolyTime.const (encOut := encBool) false).prod
      (hC.prod (hL.prod (hA.prod (ComputableInPolyTime.const (encOut := encList encZ4) []))))
  have hIter := ComputableInPolyTime.iterate_of_bounded_growth hCount hInit
    computableInPolyTime_gaussStep encGaussState_gaussStep_le
  convert hIter using 1
  funext q
  simp [gaussElim_eq]

/-! ### Reduction of `Hol(1, -1)`, `Hol(i, i)`, and `Hol(-i, -i)` to `gaussElim` -/

/-- Build the mod-4 quadratic form `(c, l, A)` of a multigraph `G` for edge signature
`edgeWeight a 1 b x y = i^{cEdge + lEdge * (x + y) + 2 * x * y}`. -/
@[expose] def graphQuadForm (cEdge lEdge : Z4) (G : Graph) : Z4 × (List Z4 × List (List Bool)) :=
  let c := G.edges.foldl (fun acc _ => add4 acc cEdge) (false, false)
  let l := G.vertices.map fun v =>
    G.edges.foldl (fun acc e =>
      let t1 := if e.1 = v then add4 acc lEdge else acc
      let t2 := if e.2 = v then add4 t1 lEdge else t1
      if e.1 = v && e.2 = v then add4 t2 (false, true) else t2) (false, false)
  let A := G.vertices.zipIdx.map fun vi =>
    G.vertices.zipIdx.map fun vj =>
      if vi.2 = vj.2 then false
      else G.edges.foldl (fun acc e =>
        acc ^^ ((decide (e.1 = vi.1) && decide (e.2 = vj.1)) ||
          (decide (e.1 = vj.1) && decide (e.2 = vi.1)))) false
  (c, (l, A))

private theorem validQuad_graphQuadForm (cEdge lEdge : Z4) (G : Graph) :
    ValidQuad (graphQuadForm cEdge lEdge G).2.1 (graphQuadForm cEdge lEdge G).2.2 := by
  have hLlen : (graphQuadForm cEdge lEdge G).2.1.length = G.vertices.length := by
    simp [graphQuadForm]
  have hAlen : (graphQuadForm cEdge lEdge G).2.2.length = G.vertices.length := by
    simp [graphQuadForm]
  have hget : ∀ (i : ℕ) (hi : i < G.vertices.length) (j : ℕ) (hj : j < G.vertices.length),
      ((graphQuadForm cEdge lEdge G).2.2.getD i []).getD j false =
        if i = j then false
        else G.edges.foldl (fun acc e =>
          acc ^^ ((decide (e.1 = G.vertices[i]) && decide (e.2 = G.vertices[j])) ||
            (decide (e.1 = G.vertices[j]) && decide (e.2 = G.vertices[i])))) false := by
    intro i hi j hj
    rw [List.getD_eq_getElem (graphQuadForm cEdge lEdge G).2.2 [] (by rw [hAlen]; exact hi)]
    simp only [graphQuadForm, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [List.getD_eq_getElem _ false (by simp [hj])]
    simp
  refine ⟨by rw [hLlen, hAlen], fun i hi => ?_, fun i hi j hj => ?_, fun i hi => ?_⟩
  · rw [hLlen] at hi ⊢
    rw [List.getD_eq_getElem _ _ (by rw [hAlen]; exact hi)]
    simp [graphQuadForm]
  · rw [hLlen] at hi hj
    rw [hget i hi j hj, hget j hj i hi]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]
      have hfold : ∀ (es : List (ℕ × ℕ)) (init : Bool),
          es.foldl (fun acc e =>
            acc ^^ ((decide (e.1 = G.vertices[i]) && decide (e.2 = G.vertices[j])) ||
              (decide (e.1 = G.vertices[j]) && decide (e.2 = G.vertices[i])))) init =
          es.foldl (fun acc e =>
            acc ^^ ((decide (e.1 = G.vertices[j]) && decide (e.2 = G.vertices[i])) ||
              (decide (e.1 = G.vertices[i]) && decide (e.2 = G.vertices[j])))) init := by
        intro es
        induction es with
        | nil => intro _; rfl
        | cons e es ih =>
            intro init
            rw [List.foldl_cons, List.foldl_cons, Bool.or_comm]
            exact ih _
      exact hfold G.edges false
  · rw [hLlen] at hi
    rw [hget i hi i hi]; simp

private theorem graphQuadForm_edges_mod_four (cEdge lEdge : Z4) {G : Graph}
    (hNodup : G.vertices.Nodup) (σ : Fin G.vertices.length → Bool) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) :
    (∑ e : Fin es.length,
      (z4Val cEdge + (if assignAt G σ es[e.val].1 then z4Val lEdge else 0) +
        (if assignAt G σ es[e.val].2 then z4Val lEdge else 0) +
        (if assignAt G σ es[e.val].1 && assignAt G σ es[e.val].2 then 2 else 0))) % 4 =
    (z4Val (es.foldl (fun acc _ => add4 acc cEdge) (false, false)) +
      (∑ i : Fin G.vertices.length, if σ i then
        z4Val (es.foldl (fun acc e =>
          let t1 := if e.1 = G.vertices[i.val] then add4 acc lEdge else acc
          let t2 := if e.2 = G.vertices[i.val] then add4 t1 lEdge else t1
          if e.1 = G.vertices[i.val] && e.2 = G.vertices[i.val] then add4 t2 (false, true)
          else t2) (false, false)) else 0) +
      2 * ∑ i : Fin G.vertices.length, ∑ j : Fin G.vertices.length,
        if i.val < j.val ∧ σ i ∧ σ j ∧
          (es.foldl (fun acc e =>
            acc ^^ ((decide (e.1 = G.vertices[i.val]) && decide (e.2 = G.vertices[j.val])) ||
              (decide (e.1 = G.vertices[j.val]) && decide (e.2 = G.vertices[i.val])))) false)
        then 1 else 0) % 4 := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
        have hes' : ∀ e' ∈ es, e'.1 ∈ G.vertices ∧ e'.2 ∈ G.vertices := fun e' he' =>
          hes e' (List.mem_append_left _ he')
        have he := hes e (List.mem_append_right _ (List.mem_singleton_self e))
        obtain ⟨i1, hi1, hv1⟩ := List.mem_iff_getElem.mp he.1
        obtain ⟨i2, hi2, hv2⟩ := List.mem_iff_getElem.mp he.2
        let u1 : Fin G.vertices.length := ⟨i1, hi1⟩
        let u2 : Fin G.vertices.length := ⟨i2, hi2⟩
        have ha1 : assignAt G σ e.1 = σ u1 := by rw [← hv1]; exact assignAt_getElem G hNodup σ u1
        have ha2 : assignAt G σ e.2 = σ u2 := by rw [← hv2]; exact assignAt_getElem G hNodup σ u2
        have huniq1 : ∀ i : Fin G.vertices.length, e.1 = G.vertices[i.val] ↔ i = u1 := fun i => by
          rw [← hv1, List.Nodup.getElem_inj_iff hNodup]
          exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        have huniq2 : ∀ i : Fin G.vertices.length, e.2 = G.vertices[i.val] ↔ i = u2 := fun i => by
          rw [← hv2, List.Nodup.getElem_inj_iff hNodup]
          exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
        -- LHS splits at last element `e`
        have hLHS :
            (∑ k : Fin (es ++ [e]).length,
              (z4Val cEdge + (if assignAt G σ (es ++ [e])[k.val].1 then z4Val lEdge else 0) +
                (if assignAt G σ (es ++ [e])[k.val].2 then z4Val lEdge else 0) +
                (if assignAt G σ (es ++ [e])[k.val].1 && assignAt G σ (es ++ [e])[k.val].2
                  then 2 else 0))) =
            (∑ k : Fin es.length,
              (z4Val cEdge + (if assignAt G σ es[k.val].1 then z4Val lEdge else 0) +
                (if assignAt G σ es[k.val].2 then z4Val lEdge else 0) +
                (if assignAt G σ es[k.val].1 && assignAt G σ es[k.val].2 then 2 else 0))) +
            (z4Val cEdge + (if σ u1 then z4Val lEdge else 0) + (if σ u2 then z4Val lEdge else 0) +
              (if σ u1 && σ u2 then 2 else 0)) := by
          have hlenE : (es ++ [e]).length = es.length + 1 := by simp
          rw [← Equiv.sum_comp (finCongr hlenE.symm), Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_
            simp [List.getElem_append_left k.isLt]
          · simp [ha1, ha2]
        rw [hLHS, Nat.add_mod, ih hes']
        -- Evaluate the three `foldl_append` updates mod 4
        conv_rhs => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cOld := es.foldl (fun acc _ => add4 acc cEdge) (false, false)
        set lOld : Fin G.vertices.length → Z4 := fun i =>
          es.foldl (fun acc e' =>
            let t1 := if e'.1 = G.vertices[i.val] then add4 acc lEdge else acc
            let t2 := if e'.2 = G.vertices[i.val] then add4 t1 lEdge else t1
            if e'.1 = G.vertices[i.val] && e'.2 = G.vertices[i.val] then add4 t2 (false, true)
            else t2) (false, false)
        set aOld : Fin G.vertices.length → Fin G.vertices.length → Bool := fun i j =>
          es.foldl (fun acc e' =>
            acc ^^ ((decide (e'.1 = G.vertices[i.val]) && decide (e'.2 = G.vertices[j.val])) ||
              (decide (e'.1 = G.vertices[j.val]) && decide (e'.2 = G.vertices[i.val])))) false
        have hcStep : z4Val (add4 cOld cEdge) % 4 = (z4Val cOld + z4Val cEdge) % 4 :=
          z4Val_add4 cOld cEdge
        have hsumMod : ∀ (s : Finset (Fin G.vertices.length))
            (f g : Fin G.vertices.length → ℕ),
            (∀ k ∈ s, f k % 4 = g k % 4) → (∑ k ∈ s, f k) % 4 = (∑ k ∈ s, g k) % 4 := by
          intro s f g hfg
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
                hfg a (Finset.mem_insert_self a s),
                ihs (fun k hk => hfg k (Finset.mem_insert_of_mem hk)), ← Nat.add_mod]
        have hlStep :
            (∑ i : Fin G.vertices.length, if σ i then
              z4Val (let t1 := if e.1 = G.vertices[i.val] then add4 (lOld i) lEdge else lOld i
                let t2 := if e.2 = G.vertices[i.val] then add4 t1 lEdge else t1
                if e.1 = G.vertices[i.val] && e.2 = G.vertices[i.val] then add4 t2 (false, true)
                else t2) else 0) % 4 =
            ((∑ i : Fin G.vertices.length, if σ i then z4Val (lOld i) else 0) +
              (if σ u1 then z4Val lEdge else 0) + (if σ u2 then z4Val lEdge else 0) +
              (if u1 = u2 ∧ σ u1 then 2 else 0)) % 4 := by
          have hterm : ∀ i : Fin G.vertices.length,
              (if σ i then
                z4Val (let t1 := if e.1 = G.vertices[i.val] then add4 (lOld i) lEdge else lOld i
                  let t2 := if e.2 = G.vertices[i.val] then add4 t1 lEdge else t1
                  if e.1 = G.vertices[i.val] && e.2 = G.vertices[i.val] then add4 t2 (false, true)
                  else t2) else 0) % 4 =
              ((if σ i then z4Val (lOld i) else 0) +
                (if i = u1 ∧ σ i then z4Val lEdge else 0) +
                (if i = u2 ∧ σ i then z4Val lEdge else 0) +
                (if i = u1 ∧ i = u2 ∧ σ i then 2 else 0)) % 4 := by
            intro i
            by_cases h1 : i = u1 <;> by_cases h2 : i = u2 <;> cases hsi : σ i
            · simp
            · simp only [(huniq1 i).mpr h1, (huniq2 i).mpr h2, eq_true h1, eq_true h2, decide_true,
                Bool.true_and, ↓reduceIte, and_self]
              rw [z4Val_add4, Nat.add_mod, z4Val_add4,
                Nat.add_mod (z4Val (add4 (lOld i) lEdge)), z4Val_add4]
              have hz2 : z4Val (false, true) = 2 := rfl
              rw [hz2]; omega
            · simp
            · simp only [(huniq1 i).mpr h1, (huniq2 i).not.mpr h2, eq_true h1, eq_false h2,
                decide_true, decide_false, Bool.and_false, ↓reduceIte, and_true, and_false,
                add_zero]
              exact z4Val_add4 (lOld i) lEdge
            · simp
            · simp only [(huniq1 i).not.mpr h1, (huniq2 i).mpr h2, eq_false h1, eq_true h2,
                decide_false, Bool.false_and, ↓reduceIte, and_true, add_zero]
              exact z4Val_add4 (lOld i) lEdge
            · simp
            · simp [(huniq1 i).not.mpr h1, (huniq2 i).not.mpr h2, h1, h2]
          have h1 := hsumMod Finset.univ _ _ (fun i _ => hterm i)
          have hs1 : (∑ i : Fin G.vertices.length, if i = u1 ∧ σ i then z4Val lEdge else 0) =
              if σ u1 then z4Val lEdge else 0 := by
            rw [Finset.sum_eq_single u1]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ u1)).elim
          have hs2 : (∑ i : Fin G.vertices.length, if i = u2 ∧ σ i then z4Val lEdge else 0) =
              if σ u2 then z4Val lEdge else 0 := by
            rw [Finset.sum_eq_single u2]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ u2)).elim
          have hs3 : (∑ i : Fin G.vertices.length, if i = u1 ∧ i = u2 ∧ σ i then 2 else 0) =
              if u1 = u2 ∧ σ u1 then 2 else 0 := by
            rw [Finset.sum_eq_single u1]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ u1)).elim
          simpa [Finset.sum_add_distrib, hs1, hs2, hs3] using h1
        have haStep :
            (2 * ∑ i : Fin G.vertices.length, ∑ j : Fin G.vertices.length,
              if i.val < j.val ∧ σ i ∧ σ j ∧
                (aOld i j ^^
                  ((decide (e.1 = G.vertices[i.val]) && decide (e.2 = G.vertices[j.val])) ||
                  (decide (e.1 = G.vertices[j.val]) && decide (e.2 = G.vertices[i.val]))))
              then 1 else 0) % 4 =
            (2 * (∑ i : Fin G.vertices.length, ∑ j : Fin G.vertices.length,
                if i.val < j.val ∧ σ i ∧ σ j ∧ aOld i j then 1 else 0) +
              (if u1 ≠ u2 ∧ σ u1 ∧ σ u2 then 2 else 0)) % 4 := by
          have hsum2 : ∀ (s : Finset (Fin G.vertices.length))
              (f g : Fin G.vertices.length → ℕ),
              (∀ k ∈ s, (2 * f k) % 4 = (2 * g k) % 4) →
              (2 * ∑ k ∈ s, f k) % 4 = (2 * ∑ k ∈ s, g k) % 4 := by
            intro s f g hfg
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, mul_add, Nat.add_mod,
                  hfg a (Finset.mem_insert_self a s),
                  ihs (fun k hk => hfg k (Finset.mem_insert_of_mem hk)), ← Nat.add_mod]
          have hpair :
              (∑ i : Fin G.vertices.length, ∑ j : Fin G.vertices.length,
                if i.val < j.val ∧ σ i ∧ σ j ∧
                  ((i = u1 ∧ j = u2) ∨ (i = u2 ∧ j = u1)) then 1 else 0) =
              if u1 ≠ u2 ∧ σ u1 ∧ σ u2 then 1 else 0 := by
            by_cases heq : u1 = u2
            · rw [← heq]
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
              by_cases h : i.val < j.val <;> by_cases h1 : i = u1 <;> by_cases h2 : j = u1
              · rw [h1, h2] at h; exact absurd h (lt_irrefl _)
              all_goals simp [h, h1, h2]
            · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
              · rw [Finset.sum_eq_single u1]
                · rw [Finset.sum_eq_single u2]
                  · simp [heq, hlt]
                  · intro j _ hne; simp [hne, show ¬ (u1 = u2) from heq]
                  · intro h; exact (h (Finset.mem_univ u2)).elim
                · intro i _ hne
                  refine Finset.sum_eq_zero fun j _ => ?_
                  by_cases hj : j = u1
                  · subst hj; by_cases hi : i = u2
                    · subst hi; simp [Nat.not_lt.mpr (le_of_lt hlt)]
                    · simp [hne, hi]
                  · simp [hne, hj]
                · intro h; exact (h (Finset.mem_univ u1)).elim
              · rw [Finset.sum_eq_single u2]
                · rw [Finset.sum_eq_single u1]
                  · simp [heq, hgt, and_comm]
                  · intro j _ hne; simp [hne, Ne.symm heq]
                  · intro h; exact (h (Finset.mem_univ u1)).elim
                · intro i _ hne
                  refine Finset.sum_eq_zero fun j _ => ?_
                  by_cases hj : j = u2
                  · subst hj; by_cases hi : i = u1
                    · subst hi; simp [Nat.not_lt.mpr (le_of_lt hgt)]
                    · simp [hne, hi]
                  · simp [hne, hj]
                · intro h; exact (h (Finset.mem_univ u2)).elim
          have h2p : (if u1 ≠ u2 ∧ σ u1 ∧ σ u2 then 2 else 0) =
              2 * (if u1 ≠ u2 ∧ σ u1 ∧ σ u2 then 1 else 0) := by split_ifs <;> decide
          rw [h2p, ← hpair, ← mul_add, ← Finset.sum_add_distrib]
          refine hsum2 Finset.univ _ _ fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine hsum2 Finset.univ _ _ fun j _ => ?_
          have hcond : ((decide (e.1 = G.vertices[i.val]) && decide (e.2 = G.vertices[j.val])) ||
              (decide (e.1 = G.vertices[j.val]) && decide (e.2 = G.vertices[i.val]))) =
              decide ((i = u1 ∧ j = u2) ∨ (i = u2 ∧ j = u1)) := by
            by_cases h1 : i = u1 <;> by_cases h2 : j = u2 <;>
              by_cases h3 : i = u2 <;> by_cases h4 : j = u1 <;>
              simp [huniq1, huniq2, h1, h2, h3, h4]
          rw [hcond]
          by_cases hlt : i.val < j.val <;> cases hsi : σ i <;> cases hsj : σ j <;>
            cases hao : aOld i j <;> by_cases hp' : (i = u1 ∧ j = u2) ∨ (i = u2 ∧ j = u1) <;>
            simp [hlt, hp']
        have hdiag_off : (if u1 = u2 ∧ σ u1 then 2 else 0) +
            (if u1 ≠ u2 ∧ σ u1 ∧ σ u2 then 2 else 0) =
            if σ u1 && σ u2 then 2 else 0 := by
          by_cases h : u1 = u2
          · rw [← h]; cases σ u1 <;> simp
          · cases σ u1 <;> cases σ u2 <;> simp [h]
        conv_rhs =>
          rw [Nat.add_mod, Nat.add_mod (z4Val (add4 cOld cEdge)), hcStep, hlStep, haStep]
        rw [← hdiag_off]
        dsimp only [cOld, lOld, aOld]
        omega

private theorem hol3Raw_eq_quadSum_graphQuadForm {a b : ℂ} {cEdge lEdge : Z4}
    (hwt : ∀ x y : Bool, edgeWeight a 1 b x y =
      Complex.I ^ (z4Val cEdge + (if x then z4Val lEdge else 0) +
        (if y then z4Val lEdge else 0) + (if x && y then 2 else 0)))
    {G : Graph} (hG : IsReg3Graph G) :
    hol3Raw a 1 b G =
      quadSum (graphQuadForm cEdge lEdge G).1 (graphQuadForm cEdge lEdge G).2.1
        (graphQuadForm cEdge lEdge G).2.2 := by
  have hLlen : (graphQuadForm cEdge lEdge G).2.1.length = G.vertices.length := by
    simp [graphQuadForm]
  rw [hol3Raw_eq_sum, quadSum_eq]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod_pow : ∀ (s : Finset (Fin G.edges.length)) (f : Fin G.edges.length → ℕ),
      (∏ e ∈ s, Complex.I ^ f e) = Complex.I ^ (∑ e ∈ s, f e) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_add]
  simp_rw [hwt]
  rw [hprod_pow]
  apply i_pow_eq_of_mod_four
  have hGind := graphQuadForm_edges_mod_four cEdge lEdge hG.1 σ G.edges hG.2.1
  rw [hGind, quadExp_eq]
  rw [← Equiv.sum_comp (finCongr hLlen.symm)]
  have hσ : ∀ i : Fin G.vertices.length,
      (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ) (finCongr hLlen.symm i) = σ i :=
    fun i => by simp
  have hval : ∀ i : Fin G.vertices.length, ((finCongr hLlen.symm) i).val = i.val := fun _ => rfl
  have h1 : (∑ i : Fin G.vertices.length,
      if (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ) (finCongr hLlen.symm i) then
        z4Val (graphQuadForm cEdge lEdge G).2.1[(finCongr hLlen.symm i).val] else 0) =
      ∑ i : Fin G.vertices.length, if σ i then
        z4Val (G.edges.foldl (fun acc e =>
          let t1 := if e.1 = G.vertices[i.val] then add4 acc lEdge else acc
          let t2 := if e.2 = G.vertices[i.val] then add4 t1 lEdge else t1
          if e.1 = G.vertices[i.val] && e.2 = G.vertices[i.val] then add4 t2 (false, true)
          else t2) (false, false)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ i]
    simp only [graphQuadForm, List.getElem_map]
    rfl
  have h2 : (∑ i : Fin (graphQuadForm cEdge lEdge G).2.1.length,
      ∑ j : Fin (graphQuadForm cEdge lEdge G).2.1.length,
        if i.val < j.val ∧
          (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ) i ∧
          (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ) j ∧
          ((graphQuadForm cEdge lEdge G).2.2.getD i.val []).getD j.val false then 1 else 0) =
      ∑ i : Fin G.vertices.length, ∑ j : Fin G.vertices.length,
        if i.val < j.val ∧ σ i ∧ σ j ∧
          (G.edges.foldl (fun acc e =>
            acc ^^ ((decide (e.1 = G.vertices[i.val]) && decide (e.2 = G.vertices[j.val])) ||
              (decide (e.1 = G.vertices[j.val]) && decide (e.2 = G.vertices[i.val])))) false)
        then 1 else 0 := by
    rw [← Equiv.sum_comp (finCongr hLlen.symm)]
    simp_rw [← Equiv.sum_comp (finCongr hLlen.symm)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hσ i, hσ j]
    simp only [hval i, hval j]
    by_cases hlt : i.val < j.val
    · have hget : ((graphQuadForm cEdge lEdge G).2.2.getD i.val []).getD j.val false =
          G.edges.foldl (fun acc e =>
            acc ^^ ((decide (e.1 = G.vertices[i.val]) && decide (e.2 = G.vertices[j.val])) ||
              (decide (e.1 = G.vertices[j.val]) && decide (e.2 = G.vertices[i.val])))) false := by
        rw [List.getD_eq_getElem (graphQuadForm cEdge lEdge G).2.2 [] (by simp [graphQuadForm])]
        simp only [graphQuadForm, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        rw [List.getD_eq_getElem _ false (by simp)]
        simp [ne_of_lt hlt]
      simp only [hlt, true_and, hget]
    · simp [hlt]
  rw [h1, h2]; rfl

private theorem computableInPolyTime_graphQuadForm (cEdge lEdge : Z4) :
    ComputableInPolyTime (graphQuadForm cEdge lEdge) encGraph
      (encPair encZ4 (encPair (encList encZ4) (encList (encList encBool)))) := by
  have hVs := encGraph_vertices_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hEs := encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hC : ComputableInPolyTime
      (fun G : Graph => G.edges.foldl (fun acc _ => add4 acc cEdge) (false, false))
      encGraph encZ4 := by
    refine ComputableInPolyTime.foldl_of_bounded_growth (encA := encPair encNat encNat)
      (step := fun acc (_ : ℕ × ℕ) => add4 acc cEdge) hEs
      (ComputableInPolyTime.const (false, false))
      (computableInPolyTime_add4.comp
        ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const cEdge)))
      (growth := 0) (fun st _ => by simp)
  have hL : ComputableInPolyTime (fun G : Graph => (graphQuadForm cEdge lEdge G).2.1)
      encGraph (encList encZ4) := by
    refine ComputableInPolyTime.mapWithInput hVs ?_
    let encQ := encPair encGraph encNat
    have hEsQ := hEs.comp (ComputableInPolyTime.fst encGraph encNat)
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encQ)
      (encA := encPair encNat encNat) (encB := encZ4)
      (step := fun (q : Graph × ℕ) acc (e : ℕ × ℕ) =>
        let t1 := if e.1 = q.2 then add4 acc lEdge else acc
        let t2 := if e.2 = q.2 then add4 t1 lEdge else t1
        if e.1 = q.2 && e.2 = q.2 then add4 t2 (false, true) else t2)
      ComputableInPolyTime.id' hEsQ (ComputableInPolyTime.const (false, false)) ?_ (.const 0)
      (fun _ st _ _ => by simp)
    let encS := encPair (encPair encQ encZ4) (encPair encNat encNat)
    have hV : ComputableInPolyTime (fun r : ((Graph × ℕ) × Z4) × (ℕ × ℕ) => r.1.1.2) encS encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hAcc : ComputableInPolyTime (fun r : ((Graph × ℕ) × Z4) × (ℕ × ℕ) => r.1.2) encS encZ4 :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hE1 : ComputableInPolyTime (fun r : ((Graph × ℕ) × Z4) × (ℕ × ℕ) => r.2.1) encS encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hE2 : ComputableInPolyTime (fun r : ((Graph × ℕ) × Z4) × (ℕ × ℕ) => r.2.2) encS encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hC1 := ComputableInPolyTime.decide_eq' hE1 hV
    have hC2 := ComputableInPolyTime.decide_eq' hE2 hV
    have hT1 := ComputableInPolyTime.ite' hC1
      (computableInPolyTime_add4.comp (hAcc.prod (ComputableInPolyTime.const lEdge))) hAcc
    have hT2 := ComputableInPolyTime.ite' hC2
      (computableInPolyTime_add4.comp (hT1.prod (ComputableInPolyTime.const lEdge))) hT1
    convert ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and.comp (hC1.prod hC2))
      (computableInPolyTime_add4.comp (hT2.prod (ComputableInPolyTime.const (false, true)))) hT2
      using 1
    funext r; simp
  have hA : ComputableInPolyTime (fun G : Graph => (graphQuadForm cEdge lEdge G).2.2)
      encGraph (encList (encList encBool)) := by
    have hVzip := (ComputableInPolyTime.zipIdx encNat).comp hVs
    refine ComputableInPolyTime.mapWithInput hVzip ?_
    let encM := encPair encGraph (encPair encNat encUnary)
    have hG : ComputableInPolyTime (fun r : Graph × (ℕ × ℕ) => r.1) encM encGraph :=
      ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.mapWithInput (hVzip.comp hG) ?_
    let encN := encPair encM (encPair encNat encUnary)
    have hI : ComputableInPolyTime (fun s : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.2)
        encN encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hJ : ComputableInPolyTime (fun s : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.2)
        encN encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hEqIdx := ComputableInPolyTime.decide_eq' hI hJ
    have hFold : ComputableInPolyTime
        (fun s : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
          s.1.1.edges.foldl (fun acc e =>
            acc ^^ ((decide (e.1 = s.1.2.1) && decide (e.2 = s.2.1)) ||
              (decide (e.1 = s.2.1) && decide (e.2 = s.1.2.1)))) false)
        encN encBool := by
      refine ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encN)
        (encA := encPair encNat encNat) (encB := encBool)
        (step := fun (s : (Graph × (ℕ × ℕ)) × (ℕ × ℕ)) acc (e : ℕ × ℕ) =>
          acc ^^ ((decide (e.1 = s.1.2.1) && decide (e.2 = s.2.1)) ||
            (decide (e.1 = s.2.1) && decide (e.2 = s.1.2.1))))
        ComputableInPolyTime.id' (hEs.comp (hG.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.const false) ?_ (.const 0)
        (fun _ st _ _ => by simp)
      let encS := encPair (encPair encN encBool) (encPair encNat encNat)
      have hN : ComputableInPolyTime
          (fun t : (((Graph × (ℕ × ℕ)) × (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => t.1.1) encS encN :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hAcc : ComputableInPolyTime
          (fun t : (((Graph × (ℕ × ℕ)) × (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => t.1.2) encS encBool :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hE1 : ComputableInPolyTime
          (fun t : (((Graph × (ℕ × ℕ)) × (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => t.2.1) encS encNat :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hE2 : ComputableInPolyTime
          (fun t : (((Graph × (ℕ × ℕ)) × (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => t.2.2) encS encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hVi : ComputableInPolyTime
          (fun s : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.1) encN encNat :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hVj : ComputableInPolyTime
          (fun s : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.1) encN encNat :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have h1 := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_eq' hE1 (hVi.comp hN)).prod
          (ComputableInPolyTime.decide_eq' hE2 (hVj.comp hN)))
      have h2 := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_eq' hE1 (hVj.comp hN)).prod
          (ComputableInPolyTime.decide_eq' hE2 (hVi.comp hN)))
      exact ComputableInPolyTime.bool_xor.comp
        (hAcc.prod (ComputableInPolyTime.bool_or.comp (h1.prod h2)))
    convert ComputableInPolyTime.ite' hEqIdx (ComputableInPolyTime.const false) hFold using 1
    funext s; simp
  exact hC.prod (hL.prod hA)

/-- Any `[a, 1, b]` admitting a mod-4 quadratic exponent presentation
`edgeWeight a 1 b x y = i^{cEdge + lEdge * (x + y) + 2 * x * y}` is in `BSSPolyTime`. -/
theorem bssPolyTime_hol3_of_quadForm {a b : ℂ} (cEdge lEdge : Z4)
    (hwt : ∀ x y : Bool, edgeWeight a 1 b x y =
      Complex.I ^ (z4Val cEdge + (if x then z4Val lEdge else 0) +
        (if y then z4Val lEdge else 0) + (if x && y then 2 else 0))) :
    BSSPolyTime ℂ encGraph (hol3 a b) := by
  let run (G : Graph) : GaussState :=
    let q := graphQuadForm cEdge lEdge G
    gaussElim q.1 q.2.1 q.2.2
  have hRun : ComputableInPolyTime run encGraph encGaussState :=
    computableInPolyTime_gaussElim.comp (computableInPolyTime_graphQuadForm cEdge lEdge)
  let cond (G : Graph) : Bool := isReg3GraphBool G && !(run G).1
  let idxList (G : Graph) : List ℕ :=
    (run G).2.2.2.2.map factorIdx ++ List.replicate (z4Val (run G).2.1) 4
  have hCond : ComputableInPolyTime cond encGraph encBool :=
    ComputableInPolyTime.bool_and.comp (computableInPolyTime_isReg3GraphBool.prod
      (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.fst _ _).comp hRun)))
  have hFacIdx : ComputableInPolyTime factorIdx encZ4 encNat := by
    have h1 : ComputableInPolyTime (fun z : Z4 => z.1) encZ4 encBool :=
      ComputableInPolyTime.fst _ _
    have h2 : ComputableInPolyTime (fun z : Z4 => z.2) encZ4 encBool :=
      ComputableInPolyTime.snd _ _
    convert ComputableInPolyTime.ite' h1
      (ComputableInPolyTime.ite' h2 (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.ite' h2 (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 0))
      using 1
    funext ⟨x, y⟩; cases x <;> cases y <;> rfl
  have hZ4ValU : ComputableInPolyTime z4Val encZ4 encUnary := by
    have h1 : ComputableInPolyTime (fun z : Z4 => z.1) encZ4 encBool :=
      ComputableInPolyTime.fst _ _
    have h2 : ComputableInPolyTime (fun z : Z4 => z.2) encZ4 encBool :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.ite' h1 (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.const 0)).prod
        (ComputableInPolyTime.ite' h2 (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.const 0)))
  have hIdx : ComputableInPolyTime idxList encGraph (encList encNat) := by
    have hFacs : ComputableInPolyTime (fun G : Graph => (run G).2.2.2.2) encGraph (encList encZ4) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hRun)))
    have hC : ComputableInPolyTime (fun G : Graph => (run G).2.1) encGraph encZ4 :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hRun)
    exact ComputableInPolyTime.listAppend'
      ((ComputableInPolyTime.map hFacIdx).comp hFacs)
      (ComputableInPolyTime.replicate (hZ4ValU.comp hC) (ComputableInPolyTime.const 4))
  have hBound : ∀ G, cond G = true → ∀ idx ∈ idxList G, idx < gaussConsts.length := by
    intro G _ idx hidx
    rcases List.mem_append.mp hidx with h1 | h2
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp h1
      exact factorIdx_lt_gaussConsts_length z
    · rw [List.eq_of_mem_replicate h2]; simp
  have hPoly := BSSPolyTime.of_polyTime_const_prod gaussConsts cond idxList hCond hIdx hBound
  refine BSSOracleReducible.congr_left hPoly fun G => ?_
  by_cases hG : IsReg3Graph G
  · have hb : isReg3GraphBool G = true := (isReg3GraphBool_eq_true_iff G).mpr hG
    rw [hol3_of_isReg3Graph hG, hol3Raw_eq_quadSum_graphQuadForm hwt hG,
      gaussElim_spec (validQuad_graphQuadForm cEdge lEdge G)]
    simp only [cond, hb, Bool.true_and, run, idxList]
  · have hb : isReg3GraphBool G = false :=
      Bool.eq_false_iff.mpr fun h => hG ((isReg3GraphBool_eq_true_iff G).mp h)
    simp [hol3_of_not_isReg3Graph hG, cond, hb]

/-- `Hol(1, -1)` is computable in deterministic polynomial time. -/
theorem bssPolyTime_hol3_one_neg_one : BSSPolyTime ℂ encGraph (hol3 1 (-1)) :=
  bssPolyTime_hol3_of_quadForm (false, false) (false, false) fun x y => by
    cases x <;> cases y <;> simp [Complex.I_sq]

/-- `Hol(i, i)` is computable in deterministic polynomial time. -/
theorem bssPolyTime_hol3_I_I : BSSPolyTime ℂ encGraph (hol3 Complex.I Complex.I) :=
  bssPolyTime_hol3_of_quadForm (true, false) (true, true) fun x y => by
    cases x <;> cases y <;> simp

/-- `Hol(-i, -i)` is computable in deterministic polynomial time. -/
theorem bssPolyTime_hol3_neg_I_neg_I : BSSPolyTime ℂ encGraph (hol3 (-Complex.I) (-Complex.I)) :=
  bssPolyTime_hol3_of_quadForm (true, true) (true, false) fun x y => by
    cases x <;> cases y <;> simp

end Papers.arxiv_1001_0464
