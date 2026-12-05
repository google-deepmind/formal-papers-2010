module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Gu, John M. Hitchcock, A. Pavan,
   "Collapsing and Separating Completeness Notions under Average-Case and Worst-Case
   Hypotheses", arXiv:1001.0117, https://arxiv.org/abs/1001.0117. Original paper copyright (c)
   2010 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0117.Defs
public import Papers.arxiv_1001_0117.OWPHardLang
import Papers.arxiv_1001_0117.BlumMicaliGL
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLSynthesis
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Indistinguishability of the tagged Blum–Micali–Goldreich–Levin PRG

Proves `bmTag_indistinguishable`: for any `2 ^ (n ^ ε)`-secure one-way permutation `π` (`0 < ε`),
polynomial-size De Morgan circuits distinguish `bmTag π t₁` from `bmTag π t₂` with advantage at
most `2 ^ (-n ^ (ε / 2))` for all sufficiently large `n`.

The proof absorbs the tag into the distinguisher (`exists_circuit_flipTag`), runs a two-step hybrid
argument against the uniform distribution (`bmTag_hybrid_inverter`), and invokes Goldreich–Levin
inversion (`exists_inverter_of_distinguish`) to contradict `IsCircuitSecureAt`.

## Main results

* `bmTag_indistinguishable`: computational indistinguishability of `bmTag π t₁` and `bmTag π t₂`
  against polynomial-size circuits.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Finset Filter Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Packing `(u, r, ex, b₁, b₂)` into `BitString (n + 2)` -/

private def packVec {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) : BitString (n + 2) :=
  let k := n / 2
  let e := n - 2 * k
  have hn2 : (((k + k) + e) + 1) + 1 = n + 2 := by omega
  fun i => Fin.append (Fin.append (Fin.append (Fin.append u r) ex)
    (fun _ : Fin 1 => b₁)) (fun _ : Fin 1 => b₂) (Fin.cast hn2.symm i)

private lemma packVec_ofFn {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) :
    List.ofFn (packVec u r ex b₁ b₂) =
      List.ofFn u ++ List.ofFn r ++ List.ofFn ex ++ [b₁, b₂] := by
  have h1 : List.ofFn (packVec u r ex b₁ b₂) =
      List.ofFn (Fin.append (Fin.append (Fin.append (Fin.append u r) ex)
        (fun _ : Fin 1 => b₁)) (fun _ : Fin 1 => b₂)) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
  rw [h1, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append]
  simp [List.ofFn_succ, List.append_assoc]

private lemma packVec_get {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) (j : Fin (n + 2)) :
    let k := n / 2
    let e := n - 2 * k
    packVec u r ex b₁ b₂ j =
      if hj1 : j.val < k then u ⟨j.val, hj1⟩
      else if hj2 : j.val < k + k then r ⟨j.val - k, by omega⟩
      else if hj3 : j.val < k + k + e then ex ⟨j.val - (k + k), by omega⟩
      else if j.val = k + k + e then b₁
      else b₂ := by
  intro k e
  dsimp only [packVec]
  simp only [fin_append_val, Fin.val_cast]
  split_ifs <;> first | rfl | omega

private def splitVec {n : ℕ} (s r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2))) :
    BitString n :=
  let k := n / 2
  let e := n - 2 * k
  have hn : k + k + e = n := by omega
  fun i => Fin.append (Fin.append s r) ex (Fin.cast hn.symm i)

private lemma splitVec_get {n : ℕ} (s r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (i : Fin n) :
    let k := n / 2
    splitVec s r ex i =
      if hi1 : i.val < k then s ⟨i.val, hi1⟩
      else if hi2 : i.val < k + k then r ⟨i.val - k, by omega⟩
      else ex ⟨i.val - (k + k), by omega⟩ := by
  intro k
  dsimp only [splitVec]
  simp only [fin_append_val, Fin.val_cast]
  split_ifs <;> first | rfl | omega

private lemma splitVec_get_fst {n : ℕ} (s r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (j : Fin (n / 2)) : splitVec s r ex ⟨j.val, by omega⟩ = s j := by
  rw [splitVec_get]; dsimp only; rw [dite_eq_left j.isLt]

private lemma splitVec_get_snd {n : ℕ} (s r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (j : Fin (n / 2)) : splitVec s r ex ⟨n / 2 + j.val, by omega⟩ = r j := by
  rw [splitVec_get]; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma splitVec_get_ex {n : ℕ} (s r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (j : Fin (n - 2 * (n / 2))) : splitVec s r ex ⟨n / 2 + n / 2 + j.val, by omega⟩ = ex j := by
  rw [splitVec_get]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma packVec_get_fst {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) (j : Fin (n / 2)) : packVec u r ex b₁ b₂ ⟨j.val, by omega⟩ = u j := by
  rw [packVec_get]; dsimp only; rw [dite_eq_left j.isLt]

private lemma packVec_get_snd {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) (j : Fin (n / 2)) : packVec u r ex b₁ b₂ ⟨n / 2 + j.val, by omega⟩ = r j := by
  rw [packVec_get]; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma packVec_get_ex {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) (j : Fin (n - 2 * (n / 2))) :
    packVec u r ex b₁ b₂ ⟨n / 2 + n / 2 + j.val, by omega⟩ = ex j := by
  rw [packVec_get]; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma packVec_get_b1 {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) :
    packVec u r ex b₁ b₂ ⟨n / 2 + n / 2 + (n - 2 * (n / 2)), by omega⟩ = b₁ := by
  rw [packVec_get]; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_left rfl]

private lemma packVec_get_b2 {n : ℕ} (u r : BitString (n / 2)) (ex : BitString (n - 2 * (n / 2)))
    (b₁ b₂ : Bool) :
    packVec u r ex b₁ b₂ ⟨n / 2 + n / 2 + (n - 2 * (n / 2)) + 1, by omega⟩ = b₂ := by
  rw [packVec_get]; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega)]

/-! ### Two-step hybrid argument producing a Goldreich–Levin inverter -/

private lemma bmTag_hybrid_inverter {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length)
    {cD dD cπ dπ n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hpi_bit : ∀ j : Fin (n / 2),
      complexity interpretation (single fun y : BitString (n / 2) => piPerm hbij hlen (n / 2) y j) ≤
        cπ * (3 * (n / 2) + 4) ^ dπ + 2)
    (D : Circuit signature (n + 2) 1) (hD_size : D.size ≤ cD * (n + 1) ^ dD + 2)
    (hgt : 2 * γ <
      |(#(univ.filter fun x : BitString n =>
          D.eval interpretation
            (BitString.ofList (n + 2) (bmTag π (false, false) (List.ofFn x))) 0 = true) : ℝ) /
            (2 : ℝ) ^ n -
        (#(univ.filter fun w : BitString (n + 2) =>
          D.eval interpretation w 0 = true) : ℝ) / (2 : ℝ) ^ (n + 2)|) :
    let k := n / 2
    let sF₀ := (cD * (n + 1) ^ dD + 2) + k * (cπ * (3 * k + 4) ^ dπ + 2) + (5 * k + 1)
    let K := Nat.log 2 (⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ + 2) + 1
    ∃ C : Circuit signature k k, C.size ≤ glCost k K (sF₀ + 6) ∧
      (γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k ≤
        (#(univ.filter fun y : BitString k =>
          C.eval interpretation y = (piPerm hbij hlen k).symm y) : ℝ) := by
  classical
  intro k sF₀ K
  set e := n - 2 * k
  have hn_eq : k + k + e = n := by omega
  let πP : Equiv.Perm (BitString k) := piPerm hbij hlen k
  let p₀ : ℝ :=
    (#(univ.filter fun q : (BitString k × BitString k) × BitString e =>
      D.eval interpretation
        (packVec (πP (πP q.1.1)) q.1.2 q.2 (πP q.1.1 ⬝ᵥ q.1.2) (q.1.1 ⬝ᵥ q.1.2)) 0 = true) : ℝ) /
      (2 : ℝ) ^ (k + k + e)
  let p₁ : ℝ :=
    (#(univ.filter fun q : ((BitString k × BitString k) × Bool) × BitString e =>
      D.eval interpretation
        (packVec (πP (πP q.1.1.1)) q.1.1.2 q.2 (πP q.1.1.1 ⬝ᵥ q.1.1.2) q.1.2) 0 = true) : ℝ) /
      (2 : ℝ) ^ (k + k + 1 + e)
  let p₂ : ℝ :=
    (#(univ.filter fun q : ((BitString k × BitString k) × Bool) × BitString (e + 1) =>
      D.eval interpretation
        (packVec (πP q.1.1.1) q.1.1.2 (fun j => q.2 (Fin.castAdd 1 j)) q.1.2
          (q.2 (Fin.natAdd e 0))) 0 = true) : ℝ) /
      (2 : ℝ) ^ (k + k + 1 + (e + 1))
  have hp₀_eq : p₀ =
      (#(univ.filter fun x : BitString n =>
        D.eval interpretation
          (BitString.ofList (n + 2) (bmTag π (false, false) (List.ofFn x))) 0 = true) : ℝ) /
        (2 : ℝ) ^ n := by
    dsimp only [p₀]
    rw [hn_eq]
    congr 1
    norm_cast
    let eIn : ((BitString k × BitString k) × BitString e) ≃ BitString n :=
      { toFun := fun q => splitVec q.1.1 q.1.2 q.2
        invFun := fun x =>
          ((fun j => x ⟨j.val, by omega⟩, fun j => x ⟨k + j.val, by omega⟩),
            fun j => x ⟨k + k + j.val, by omega⟩)
        left_inv := fun q => by
          refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext j <;> dsimp only
          · exact splitVec_get_fst q.1.1 q.1.2 q.2 j
          · exact splitVec_get_snd q.1.1 q.1.2 q.2 j
          · exact splitVec_get_ex q.1.1 q.1.2 q.2 j
        right_inv := fun x => by
          dsimp only; funext i; rw [splitVec_get]
          split_ifs with hi1 hi2
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
          · congr 1; exact Fin.ext (by dsimp; omega) }
    refine Finset.card_equiv eIn fun q => ?_
    simp only [mem_filter, mem_univ, true_and]
    have hbm := bmTag_apply_split π (false, false) q.1.1 q.1.2 q.2
    have hvec : BitString.ofList (n + 2) (bmTag π (false, false) (List.ofFn (eIn q))) =
        packVec (πP (πP q.1.1)) q.1.2 q.2 (πP q.1.1 ⬝ᵥ q.1.2) (q.1.1 ⬝ᵥ q.1.2) := by
      have heq_in : eIn q =
          (fun i => Fin.append (Fin.append q.1.1 q.1.2) q.2 (Fin.cast hn_eq.symm i)) := rfl
      rw [heq_in, hbm, ← ofFn_piPerm hbij hlen, ← ofFn_piPerm hbij hlen,
        bitInnerProd_ofFn, bitInnerProd_ofFn, Bool.xor_false, Bool.xor_false,
        ← packVec_ofFn, ofList_ofFn_eq_bm]
    rw [hvec]
  have hp₂_eq : p₂ =
      (#(univ.filter fun w : BitString (n + 2) =>
        D.eval interpretation w 0 = true) : ℝ) / (2 : ℝ) ^ (n + 2) := by
    dsimp only [p₂]
    rw [show k + k + 1 + (e + 1) = n + 2 by omega]
    congr 1
    norm_cast
    let eOut : (((BitString k × BitString k) × Bool) × BitString (e + 1)) ≃ BitString (n + 2) :=
      { toFun := fun q => packVec (πP q.1.1.1) q.1.1.2 (fun j => q.2 (Fin.castAdd 1 j))
          q.1.2 (q.2 (Fin.natAdd e 0))
        invFun := fun w =>
          (((πP.symm (fun j => w ⟨j.val, by omega⟩), fun j => w ⟨k + j.val, by omega⟩),
            w ⟨k + k + e, by omega⟩),
            Fin.append (fun j : Fin e => w ⟨k + k + j.val, by omega⟩)
              (fun _ : Fin 1 => w ⟨k + k + e + 1, by omega⟩))
        left_inv := fun q => by
          dsimp only
          refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
          · apply πP.injective; rw [Equiv.apply_symm_apply]; funext j
            exact packVec_get_fst _ _ _ _ _ j
          · funext j; exact packVec_get_snd _ _ _ _ _ j
          · exact packVec_get_b1 _ _ _ _ _
          · funext j
            refine Fin.addCases (fun t => ?_) (fun t => ?_) j
            · simp only [Fin.append_left]; exact packVec_get_ex _ _ _ _ _ t
            · simp only [Fin.append_right, Fin.eq_zero t]; exact packVec_get_b2 _ _ _ _ _
        right_inv := fun w => by
          dsimp only; funext j; rw [packVec_get]
          split_ifs with hj1 hj2 hj3 hj4
          · rw [Equiv.apply_symm_apply]
          · congr 1; exact Fin.ext (by dsimp; omega)
          · rw [Fin.append_left]; congr 1; exact Fin.ext (by dsimp; omega)
          · congr 1; exact Fin.ext (by dsimp; omega)
          · rw [Fin.append_right]; congr 1; exact Fin.ext (by dsimp; omega) }
    refine Finset.card_equiv eOut fun q => ?_
    simp [eOut]
  have hp₁_alt : p₁ =
      (#(univ.filter fun q : (BitString k × BitString k) × BitString (e + 1) =>
        D.eval interpretation
          (packVec (πP q.1.1) q.1.2 (fun j => q.2 (Fin.castAdd 1 j))
            (q.1.1 ⬝ᵥ q.1.2) (q.2 (Fin.natAdd e 0))) 0 = true) : ℝ) /
        (2 : ℝ) ^ (k + k + (e + 1)) := by
    dsimp only [p₁]
    rw [show k + k + 1 + e = k + k + (e + 1) by omega]
    congr 1
    norm_cast
    let eMid : (((BitString k × BitString k) × Bool) × BitString e) ≃
        ((BitString k × BitString k) × BitString (e + 1)) :=
      { toFun := fun q => ((πP q.1.1.1, q.1.1.2), Fin.append q.2 (fun _ : Fin 1 => q.1.2))
        invFun := fun q =>
          (((πP.symm q.1.1, q.1.2), q.2 (Fin.natAdd e 0)), fun j => q.2 (Fin.castAdd 1 j))
        left_inv := fun q => by
          refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_
          · exact Equiv.symm_apply_apply πP _
          · simp
          · funext j; simp
        right_inv := fun q => by
          refine Prod.ext (Prod.ext (Equiv.apply_symm_apply πP _) rfl) ?_
          funext j
          refine Fin.addCases (fun t => by simp) (fun t => by simp [Fin.eq_zero t]) j }
    refine Finset.card_equiv eMid fun q => ?_
    simp only [mem_filter, mem_univ, true_and]
    change D.eval interpretation
        (packVec (πP (πP q.1.1.1)) q.1.1.2 q.2 (πP q.1.1.1 ⬝ᵥ q.1.1.2) q.1.2) 0 = true ↔
      D.eval interpretation
        (packVec (πP (πP q.1.1.1)) q.1.1.2
          (fun j => Fin.append q.2 (fun _ : Fin 1 => q.1.2) (Fin.castAdd 1 j))
          (πP q.1.1.1 ⬝ᵥ q.1.1.2)
          (Fin.append q.2 (fun _ : Fin 1 => q.1.2) (Fin.natAdd e 0))) 0 = true
    simp only [Fin.append_left, Fin.append_right]
  rw [← hp₀_eq, ← hp₂_eq] at hgt
  have hsplit_tri : γ < |p₀ - p₁| ∨ γ < |p₁ - p₂| := by
    have htri : |p₀ - p₂| ≤ |p₀ - p₁| + |p₁ - p₂| := by
      simpa using abs_add_le (p₀ - p₁) (p₁ - p₂)
    by_contra hneither
    push Not at hneither
    linarith
  rcases hsplit_tri with h01 | h12
  · -- Branch 1 (`|p₀ - p₁| > γ`): `F₀(u, r, b₂, ex) = D(π(u), r, ex, u ⬝ᵥ r, b₂)`
    let uOf (v : BitString (((k + k) + 1) + e)) : BitString k := fun j => v ⟨j.val, by omega⟩
    let rOf (v : BitString (((k + k) + 1) + e)) : BitString k := fun j => v ⟨k + j.val, by omega⟩
    let b2Of (v : BitString (((k + k) + 1) + e)) : Bool := v ⟨k + k, by omega⟩
    let exOf (v : BitString (((k + k) + 1) + e)) : BitString e :=
      fun j => v ⟨k + k + 1 + j.val, by omega⟩
    let w0 (i : Fin (n + 2)) : BooleanFunction (((k + k) + 1) + e) :=
      fun v => packVec (πP (uOf v)) (rOf v) (exOf v) (uOf v ⬝ᵥ rOf v) (b2Of v) i
    let F₀ : BooleanFunction (((k + k) + 1) + e) :=
      fun v => D.eval interpretation (fun i => w0 i v) 0
    have hF₀_cc : complexity interpretation (single F₀) ≤ sF₀ := by
      let cost0 (i : Fin (n + 2)) : ℕ :=
        if i.val < k then cπ * (3 * k + 4) ^ dπ + 2
        else if i.val = k + k + e then 5 * k + 1
        else 0
      have hw0 (i : Fin (n + 2)) :
          Synthesis interpretation (inputs (((k + k) + 1) + e)) {w0 i} (cost0 i) := by
        by_cases hi1 : i.val < k
        · obtain ⟨ci, hci, hci_sz⟩ := complexity_le_iff.1 (hpi_bit ⟨i.val, hi1⟩)
          have hsyn := Synthesis.circuit (I := interpretation) (s := inputs (((k + k) + 1) + e)) ci
            (fun j (v : BitString (((k + k) + 1) + e)) => v ⟨j.val, by omega⟩)
            (fun j => ⟨⟨j.val, by omega⟩, rfl⟩)
          refine hsyn.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, ?_⟩)
            (by simpa [cost0, hi1] using hci_sz)
          funext v
          dsimp only [w0]; rw [packVec_get, dite_eq_left hi1]
          exact congrFun (hci (uOf v)) 0
        · by_cases hi2 : i.val < k + k
          · refine (Synthesis.of_mem (s := inputs (((k + k) + 1) + e))
              (f := fun v => v ⟨i.val, by omega⟩)
              ⟨⟨i.val, by omega⟩, rfl⟩).mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_)
              (Nat.zero_le _)
            funext v; dsimp only [w0]; rw [packVec_get, dite_eq_right hi1, dite_eq_left hi2]
            dsimp only [rOf]; congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases hi3 : i.val < k + k + e
            · refine (Synthesis.of_mem (s := inputs (((k + k) + 1) + e))
                (f := fun v => v ⟨i.val + 1, by omega⟩)
                ⟨⟨i.val + 1, by omega⟩, rfl⟩).mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_)
                (Nat.zero_le _)
              funext v; dsimp only [w0]
              rw [packVec_get, dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hi3]
              dsimp only [exOf]; congr 1; exact Fin.ext (by dsimp; omega)
            · by_cases hi4 : i.val = k + k + e
              · obtain ⟨cdot, hcdot, hcdot_sz⟩ := complexity_le_iff.1 (complexity_dotProduct_le k)
                have hsyn := Synthesis.circuit (I := interpretation)
                  (s := inputs (((k + k) + 1) + e)) cdot
                  (fun j (v : BitString (((k + k) + 1) + e)) => v ⟨j.val, by omega⟩)
                  (fun j => ⟨⟨j.val, by omega⟩, rfl⟩)
                refine hsyn.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, ?_⟩)
                  (by dsimp only [cost0]; rw [ite_eq_right hi1, ite_eq_left hi4]; exact hcdot_sz)
                funext v
                dsimp only [w0]
                rw [packVec_get, dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hi3,
                  ite_eq_left hi4]
                exact congrFun (hcdot (fun j : Fin (k + k) => v ⟨j.val, by omega⟩)) 0
              · refine (Synthesis.of_mem (s := inputs (((k + k) + 1) + e))
                  (f := fun v => v ⟨k + k, by omega⟩)
                  ⟨⟨k + k, by omega⟩, rfl⟩).mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_)
                  (Nat.zero_le _)
                funext v; dsimp only [w0]
                rw [packVec_get, dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hi3,
                  ite_eq_right hi4]
      have hsum_cost0 : ∑ i : Fin (n + 2), cost0 i ≤
          k * (cπ * (3 * k + 4) ^ dπ + 2) + (5 * k + 1) := by
        have hle (i : Fin (n + 2)) : cost0 i ≤
            (if i.val < k then cπ * (3 * k + 4) ^ dπ + 2 else 0) +
            (if i = ⟨k + k + e, by omega⟩ then 5 * k + 1 else 0) := by
          dsimp only [cost0]
          by_cases h1 : i.val < k
          · simp [h1]
          · by_cases h2 : i.val = k + k + e
            · have hi : i = ⟨k + k + e, by omega⟩ := Fin.ext h2
              rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left hi, zero_add]
            · simp [h1, h2]
        calc ∑ i : Fin (n + 2), cost0 i
            ≤ ∑ i : Fin (n + 2),
                ((if i.val < k then cπ * (3 * k + 4) ^ dπ + 2 else 0) +
                 (if i = ⟨k + k + e, by omega⟩ then 5 * k + 1 else 0)) :=
              Finset.sum_le_sum fun i _ => hle i
          _ = (∑ i : Fin (n + 2), if i.val < k then cπ * (3 * k + 4) ^ dπ + 2 else 0) +
                (5 * k + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
          _ = k * (cπ * (3 * k + 4) ^ dπ + 2) + (5 * k + 1) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
              congr 2
              trans #(univ : Finset (Fin k))
              · refine Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.1 hi).2⟩)
                  (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
                  fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.2 ⟨mem_univ _, j.isLt⟩, rfl⟩
              · exact Finset.card_fin k
      have h1 : Synthesis interpretation (inputs (((k + k) + 1) + e)) (Set.range w0)
          (k * (cπ * (3 * k + 4) ^ dπ + 2) + (5 * k + 1)) := by
        have hall := Synthesis.iUnion (I := interpretation) (s := inputs (((k + k) + 1) + e))
          (fun i : Fin (n + 2) => {w0 i}) cost0 hw0
        exact hall.mono Set.Subset.rfl
          (Set.range_subset_iff.2 fun i => Set.mem_iUnion.2 ⟨i, rfl⟩) hsum_cost0
      have h2 : Synthesis interpretation
          (inputs (((k + k) + 1) + e) ∪ Set.range w0) {F₀} D.size :=
        (Synthesis.circuit (s := inputs (((k + k) + 1) + e) ∪ Set.range w0) D w0
          (fun i => Or.inr ⟨i, rfl⟩)).mono
          Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, rfl⟩) le_rfl
      exact (Synthesis.complexity_le (h1.trans h2)).trans (by omega)
    have hF₀_eval (u r : BitString k) (b : Bool) (ex : BitString e) :
        F₀ (Fin.append (Fin.append (Fin.append u r) (fun _ : Fin 1 => b)) ex) =
          D.eval interpretation (packVec (πP u) r ex (u ⬝ᵥ r) b) 0 := by
      dsimp only [F₀, w0]
      congr 2
      have hu : uOf (Fin.append (Fin.append (Fin.append u r) (fun _ : Fin 1 => b)) ex) = u := by
        funext j; dsimp only [uOf]; simp only [fin_append_val]; split_ifs <;> first | rfl | omega
      have hr : rOf (Fin.append (Fin.append (Fin.append u r) (fun _ : Fin 1 => b)) ex) = r := by
        funext j; dsimp only [rOf]; simp only [fin_append_val]
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
      have hb : b2Of (Fin.append (Fin.append (Fin.append u r) (fun _ : Fin 1 => b)) ex) = b := by
        dsimp only [b2Of]; simp only [fin_append_val]; split_ifs <;> first | rfl | omega
      have hex : exOf (Fin.append (Fin.append (Fin.append u r) (fun _ : Fin 1 => b)) ex) = ex := by
        funext j; dsimp only [exOf]; simp only [fin_append_val]
        split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))
      rw [hu, hr, hb, hex]
    have hdist0 : γ <
        |(#(univ.filter fun q : (BitString k × BitString k) × BitString e =>
            F₀ (Fin.append (Fin.append (Fin.append (πP q.1.1) q.1.2)
              (fun _ : Fin 1 => q.1.1 ⬝ᵥ q.1.2)) q.2) = true) : ℝ) / (2 : ℝ) ^ (k + k + e) -
          (#(univ.filter fun q : ((BitString k × BitString k) × Bool) × BitString e =>
            F₀ (Fin.append (Fin.append (Fin.append (πP q.1.1.1) q.1.1.2)
              (fun _ : Fin 1 => q.1.2)) q.2) = true) : ℝ) / (2 : ℝ) ^ (k + k + 1 + e)| := by
      simpa only [hF₀_eval] using h01
    exact exists_inverter_of_distinguish hγ πP F₀ hF₀_cc hdist0
  · -- Branch 2 (`|p₁ - p₂| > γ`): `F₁(u, r, b₁, (ex, b₂)) = D(u, r, ex, b₁, b₂)`
    let wire1 (i : Fin (n + 2)) : Fin (((k + k) + 1) + (e + 1)) :=
      if hi1 : i.val < k + k then ⟨i.val, by omega⟩
      else if hi2 : i.val < k + k + e then ⟨(k + k) + 1 + (i.val - (k + k)), by omega⟩
      else if i.val = k + k + e then ⟨k + k, by omega⟩
      else ⟨(k + k) + 1 + e, by omega⟩
    let F₁ : BooleanFunction (((k + k) + 1) + (e + 1)) :=
      fun v => D.eval interpretation (fun i => v (wire1 i)) 0
    have hF₁_cc : complexity interpretation (single F₁) ≤ sF₀ := by
      have hsyn := Synthesis.circuit (I := interpretation)
        (s := inputs (((k + k) + 1) + (e + 1))) D
        (fun i (v : BitString (((k + k) + 1) + (e + 1))) => v (wire1 i))
        (fun i => ⟨wire1 i, rfl⟩)
      exact (Synthesis.complexity_le (hsyn.mono Set.Subset.rfl
        (Set.singleton_subset_iff.2 ⟨0, rfl⟩) le_rfl)).trans (by omega)
    have hF₁_eval (u r : BitString k) (b₁ : Bool) (z : BitString (e + 1)) :
        F₁ (Fin.append (Fin.append (Fin.append u r) (fun _ : Fin 1 => b₁)) z) =
          D.eval interpretation
            (packVec u r (fun j => z (Fin.castAdd 1 j)) b₁ (z (Fin.natAdd e 0))) 0 := by
      dsimp only [F₁]
      congr 2
      funext i
      rw [packVec_get]
      dsimp only [wire1]
      split_ifs <;> simp only [fin_append_val] <;>
        split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp; omega))
    have hdist1 : γ <
        |(#(univ.filter fun q : (BitString k × BitString k) × BitString (e + 1) =>
            F₁ (Fin.append (Fin.append (Fin.append (πP q.1.1) q.1.2)
              (fun _ : Fin 1 => q.1.1 ⬝ᵥ q.1.2)) q.2) = true) : ℝ) /
              (2 : ℝ) ^ (k + k + (e + 1)) -
          (#(univ.filter fun q : ((BitString k × BitString k) × Bool) × BitString (e + 1) =>
            F₁ (Fin.append (Fin.append (Fin.append (πP q.1.1.1) q.1.1.2)
              (fun _ : Fin 1 => q.1.2)) q.2) = true) : ℝ) /
              (2 : ℝ) ^ (k + k + 1 + (e + 1))| := by
      rw [hp₁_alt] at h12
      simpa only [hF₁_eval] using h12
    exact exists_inverter_of_distinguish hγ πP F₁ hF₁_cc hdist1

/-! ### Quantitative contradiction with `IsCircuitSecureAt` -/

private lemma bmTag_two_pow_K_le {k n : ℕ} {B γ : ℝ} (hkn : k ≤ n + 1) (hB1 : (1 : ℝ) ≤ B)
    (hγ_eq : γ = 1 / (4 * B)) :
    let K := Nat.log 2 (⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ + 2) + 1
    ((2 : ℝ) ^ K) ≤ 70 * ((n + 1 : ℕ) : ℝ) * B ^ 2 := by
  intro K
  set M : ℕ := ⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ + 2
  have hB_pos : 0 < B := by positivity
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hpow_log : 2 ^ K ≤ 2 * M := by
    have h1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
    change 2 ^ (Nat.log 2 M + 1) ≤ 2 * M
    rw [pow_succ, mul_comm]; omega
  have hM_lt : (M : ℝ) ≤ (k : ℝ) / (2 * (γ / 2) ^ 2) + 3 := by
    have h1 : (⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ : ℝ) < (k : ℝ) / (2 * (γ / 2) ^ 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [M]; push_cast; linarith only [h1]
  have hdiv_eq : (k : ℝ) / (2 * (γ / 2) ^ 2) = 32 * (k : ℝ) * B ^ 2 := by
    rw [hγ_eq]; field_simp; ring
  have h2K_r : (2 : ℝ) ^ K ≤ 2 * (M : ℝ) := by exact_mod_cast hpow_log
  have hk_le : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hkn
  have h1_le_n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have h1_le_B2 : (1 : ℝ) ≤ B ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) hB1 2
  have h6_le : (6 : ℝ) ≤ 6 * ((n + 1 : ℕ) : ℝ) * B ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * B ^ 2 := by
      simpa only [one_mul] using mul_le_mul h1_le_n h1_le_B2 (by positivity) (by positivity)
    linarith only [h1]
  have h64_le : 64 * (k : ℝ) * B ^ 2 ≤ 64 * ((n + 1 : ℕ) : ℝ) * B ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by norm_num)) (by positivity)
  linarith only [h2K_r, hM_lt, hdiv_eq, h6_le, h64_le]

private lemma bmTag_sF0_le {cD dD cπ dπ n : ℕ} :
    let k := n / 2
    let D_s := max dD (dπ + 1) + 2
    let C_s := (cD + 2) + (cπ + 2) * 4 ^ dπ + 16
    let sF₀ := (cD * (n + 1) ^ dD + 2) + k * (cπ * (3 * k + 4) ^ dπ + 2) + (5 * k + 1)
    ((sF₀ + 6 + 9 : ℕ) : ℝ) ≤ (C_s : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D_s := by
  intro k D_s C_s sF₀
  have hnat : sF₀ + 6 + 9 ≤ C_s * (n + 1) ^ D_s := by
    have h3k : 3 * k + 4 ≤ 4 * (n + 1) := by omega
    have hpow_pi : (3 * k + 4) ^ dπ ≤ 4 ^ dπ * (n + 1) ^ dπ := by
      calc (3 * k + 4) ^ dπ ≤ (4 * (n + 1)) ^ dπ := Nat.pow_le_pow_left h3k dπ
        _ = 4 ^ dπ * (n + 1) ^ dπ := mul_pow _ _ _
    have h1_pow : 1 ≤ (n + 1) ^ dπ := Nat.one_le_pow _ _ (by omega)
    have h1_4pow : 1 ≤ 4 ^ dπ := Nat.one_le_pow _ _ (by norm_num)
    have hterm1 : cD * (n + 1) ^ dD + 2 ≤ (cD + 2) * (n + 1) ^ D_s := by
      have hp : (n + 1) ^ dD ≤ (n + 1) ^ D_s :=
        Nat.pow_le_pow_right (by omega) (by dsimp [D_s]; omega)
      have h1 : 1 ≤ (n + 1) ^ D_s := Nat.one_le_pow _ _ (by omega)
      have hm : cD * (n + 1) ^ dD ≤ cD * (n + 1) ^ D_s := Nat.mul_le_mul_left cD hp
      nlinarith
    have hterm2 : k * (cπ * (3 * k + 4) ^ dπ + 2) ≤ (cπ + 2) * 4 ^ dπ * (n + 1) ^ D_s := by
      have hA : cπ * (3 * k + 4) ^ dπ + 2 ≤ (cπ + 2) * 4 ^ dπ * (n + 1) ^ dπ := by
        have hmul : cπ * (3 * k + 4) ^ dπ ≤ cπ * (4 ^ dπ * (n + 1) ^ dπ) :=
          Nat.mul_le_mul_left cπ hpow_pi
        have h2le : 2 ≤ 2 * (4 ^ dπ * (n + 1) ^ dπ) := by nlinarith
        have hring : cπ * (4 ^ dπ * (n + 1) ^ dπ) + 2 * (4 ^ dπ * (n + 1) ^ dπ) =
            (cπ + 2) * 4 ^ dπ * (n + 1) ^ dπ := by ring
        omega
      have hk_le : k ≤ n + 1 := by omega
      calc k * (cπ * (3 * k + 4) ^ dπ + 2)
          ≤ (n + 1) * ((cπ + 2) * 4 ^ dπ * (n + 1) ^ dπ) := Nat.mul_le_mul hk_le hA
        _ = (cπ + 2) * 4 ^ dπ * (n + 1) ^ (dπ + 1) := by rw [pow_succ]; ring
        _ ≤ (cπ + 2) * 4 ^ dπ * (n + 1) ^ D_s :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [D_s]; omega))
    have hterm3 : 5 * k + 1 + 6 + 9 ≤ 16 * (n + 1) ^ D_s := by
      have hpow1 : n + 1 ≤ (n + 1) ^ D_s := Nat.le_self_pow (by dsimp [D_s]; omega) (n + 1)
      omega
    dsimp only [sF₀, C_s]
    have hring : (cD + 2) * (n + 1) ^ D_s + (cπ + 2) * 4 ^ dπ * (n + 1) ^ D_s +
        16 * (n + 1) ^ D_s = ((cD + 2) + (cπ + 2) * 4 ^ dπ + 16) * (n + 1) ^ D_s := by ring
    omega
  exact_mod_cast hnat

private lemma bmTag_gl_contradiction {π : List Bool → List Bool} {ε : ℝ}
    (hε : 0 < ε) (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length)
    {k n D_s C_s sF₀ K : ℕ} {γ B : ℝ}
    (hn16 : 16 ≤ n) (hk_eq : k = n / 2)
    (hB_eq : B = (2 : ℝ) ^ ((n : ℝ) ^ (ε / 2)))
    (hγ_eq : γ = 1 / (4 * B))
    (h2K_le : ((2 : ℝ) ^ K) ≤ 70 * ((n + 1 : ℕ) : ℝ) * B ^ 2)
    (hsF₀_le : ((sF₀ + 6 + 9 : ℕ) : ℝ) ≤ (C_s : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D_s)
    (hsec_k : IsCircuitSecureAt k k ((2 : ℝ) ^ ((k : ℝ) ^ ε))
      (fun x => BitString.ofList k (Function.invFun π (List.ofFn x))))
    (hsec_n : ((96 * 70 ^ 3 * C_s : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (D_s + 4) *
        (2 : ℝ) ^ (7 * (n : ℝ) ^ (ε / 2)) ≤ (2 : ℝ) ^ ((3 : ℝ) ^ (-ε) * (n : ℝ) ^ ε))
    (hinv_n : 3360 * ((n + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (3 * (n : ℝ) ^ (ε / 2)) ≤
      (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ) ^ (1 : ℝ)))
    (C : Circuit signature k k) (hC_size : C.size ≤ glCost k K (sF₀ + 6))
    (hC_inv : (γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k ≤
      (#(univ.filter fun y : BitString k =>
        C.eval interpretation y = (piPerm hbij hlen k).symm y) : ℝ)) : False := by
  classical
  have hB_ge1 : (1 : ℝ) ≤ B := by rw [hB_eq]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  set δ : ℝ := γ / (12 * (2 : ℝ) ^ K)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    have hγ_le : γ ≤ 1 / 4 := by
      rw [hγ_eq]
      have h4 : (4 : ℝ) ≤ 4 * B := by linarith only [hB_ge1]
      exact (one_div_le_one_div_of_le (by norm_num) h4).trans_eq (by norm_num)
    have h2K_ge : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hden : (12 : ℝ) ≤ 12 * (2 : ℝ) ^ K := by linarith only [h2K_ge]
    have h1 : δ ≤ (1 / 4) / 12 := div_le_div₀ (by norm_num) hγ_le (by norm_num) hden
    linarith only [h1]
  have hinv_δ : 1 / δ ≤ 3360 * ((n + 1 : ℕ) : ℝ) * B ^ 3 := by
    have h1 : 1 / δ = 48 * B * (2 : ℝ) ^ K := by
      dsimp only [δ]; rw [hγ_eq]; field_simp; ring
    rw [h1]
    calc 48 * B * (2 : ℝ) ^ K
        ≤ 48 * B * (70 * ((n + 1 : ℕ) : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left h2K_le (by positivity)
      _ = 3360 * ((n + 1 : ℕ) : ℝ) * B ^ 3 := by ring
  have hk_div : (n : ℝ) / 3 ≤ (k : ℝ) := by
    have h1 : n ≤ 3 * k := by omega
    have h2 : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2k_pow : (2 : ℝ) ^ ((3 : ℝ) ^ (-ε) * (n : ℝ) ^ ε) ≤ (2 : ℝ) ^ ((k : ℝ) ^ ε) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (3 : ℝ) ^ (-ε) * (n : ℝ) ^ ε = ((n : ℝ) / 3) ^ ε := by
      rw [Real.div_rpow hn_pos.le (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_eq_inv_mul]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hk_div hε.le
  have hB7 : B ^ 7 = (2 : ℝ) ^ (7 * (n : ℝ) ^ (ε / 2)) := by
    rw [hB_eq, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) ^ (ε / 2))) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    norm_num
  have hB3 : B ^ 3 = (2 : ℝ) ^ (3 * (n : ℝ) ^ (ε / 2)) := by
    rw [hB_eq, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) ^ (ε / 2))) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    norm_num
  have hgl_le_sec : (glCost k K (sF₀ + 6) : ℝ) ≤ δ * (2 : ℝ) ^ ((k : ℝ) ^ ε) := by
    have hgl := glCost_le_bound k K (sF₀ + 6)
    have hk2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 2 ≤ 2 * (n + 1))
    have hdiv_le : (glCost k K (sF₀ + 6) : ℝ) / δ ≤
        ((96 * 70 ^ 3 * C_s : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (D_s + 4) * B ^ 7 := by
      have hinv_eq : (glCost k K (sF₀ + 6) : ℝ) / δ =
          (glCost k K (sF₀ + 6) : ℝ) * (48 * B * (2 : ℝ) ^ K) := by
        dsimp only [δ]; rw [hγ_eq]; field_simp; ring
      rw [hinv_eq]
      have hstep1 : (glCost k K (sF₀ + 6) : ℝ) ≤
          (2 * ((n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ K) ^ 2 *
            ((C_s : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D_s) := by
        refine hgl.trans ?_
        have hA : ((k + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ K) ^ 2 ≤
            (2 * ((n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ K) ^ 2 :=
          mul_le_mul_of_nonneg_right hk2 (by positivity)
        exact mul_le_mul hA hsF₀_le (by positivity) (by positivity)
      have h2K3 : ((2 : ℝ) ^ K) ^ 3 ≤ (70 * ((n + 1 : ℕ) : ℝ) * B ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2K_le 3
      calc (glCost k K (sF₀ + 6) : ℝ) * (48 * B * (2 : ℝ) ^ K)
          ≤ ((2 * ((n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ K) ^ 2 *
              ((C_s : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D_s)) * (48 * B * (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = 96 * (C_s : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (D_s + 1) * B * ((2 : ℝ) ^ K) ^ 3 := by
            rw [pow_succ]; ring
        _ ≤ 96 * (C_s : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (D_s + 1) * B *
              (70 * ((n + 1 : ℕ) : ℝ) * B ^ 2) ^ 3 :=
            mul_le_mul_of_nonneg_left h2K3 (by positivity)
        _ = ((96 * 70 ^ 3 * C_s : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (D_s + 4) * B ^ 7 := by
            push_cast; rw [show D_s + 4 = (D_s + 1) + 3 by omega, pow_add]; ring
    rw [← div_le_iff₀' hδ_pos, div_eq_mul_inv, mul_comm, ← div_eq_inv_mul]
    exact hdiv_le.trans (by rw [hB7]; exact hsec_n.trans h2k_pow)
  have h2_inv_le_δ : ((2 : ℝ)⁻¹) ^ k ≤ δ := by
    have h2k_ge : (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ) ^ (1 : ℝ)) ≤ (2 : ℝ) ^ k := by
      rw [Real.rpow_one, ← Real.rpow_natCast (2 : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hk_div])
    have h1 : 1 / δ ≤ (2 : ℝ) ^ k := by
      refine hinv_δ.trans ?_
      rw [hB3]
      simpa only [pow_one] using hinv_n.trans h2k_ge
    rw [inv_pow, ← one_div]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans_eq (by rw [one_div_one_div])
  have hgl_pos : 1 ≤ glCost k K (sF₀ + 6) := by rw [glCost_eq]; omega
  have hsec_bound := hsec_k δ hδ_pos hδ_lt1 (glCost k K (sF₀ + 6)) hgl_pos hgl_le_sec C hC_size
  have hinv_eq_card :
      #(univ.filter fun y : BitString k =>
          C.eval interpretation y = BitString.ofList k (Function.invFun π (List.ofFn y))) =
      #(univ.filter fun y : BitString k =>
          C.eval interpretation y = (piPerm hbij hlen k).symm y) := by
    congr 1; ext y; simp only [mem_filter, mem_univ, true_and, piPerm_symm_apply]
  rw [hinv_eq_card] at hsec_bound
  have hdiv_inv : γ / (4 * (2 : ℝ) ^ K) ≤
      (#(univ.filter fun y : BitString k =>
        C.eval interpretation y = (piPerm hbij hlen k).symm y) : ℝ) / (2 : ℝ) ^ k :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).2 hC_inv
  have h2δ_lt : 2 * δ < γ / (4 * (2 : ℝ) ^ K) := by
    dsimp only [δ]
    have hpos : 0 < γ / (2 : ℝ) ^ K := by positivity
    have h1 : 2 * (γ / (12 * (2 : ℝ) ^ K)) = (1 / 6) * (γ / (2 : ℝ) ^ K) := by ring
    have h2 : γ / (4 * (2 : ℝ) ^ K) = (1 / 4) * (γ / (2 : ℝ) ^ K) := by ring
    linarith only [hpos, h1, h2]
  linarith only [hsec_bound, hdiv_inv, h2_inv_le_δ, h2δ_lt]

/-! ### Indistinguishability from uniform and between arbitrary tags -/

private lemma bmTag_indistinguishable_uniform {π : List Bool → List Bool} {ε : ℝ}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π)
    (cD dD : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ D : Circuit signature (n + 2) 1, D.size ≤ cD * (n + 1) ^ dD + 2 →
        |(#(univ.filter fun x : BitString n =>
            D.eval interpretation
              (BitString.ofList (n + 2) (bmTag π (false, false) (List.ofFn x))) 0 = true) : ℝ) /
              (2 : ℝ) ^ n -
          (#(univ.filter fun w : BitString (n + 2) =>
            D.eval interpretation w 0 = true) : ℝ) / (2 : ℝ) ^ (n + 2)| ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 2)) := by
  classical
  have hε1 : ε ≤ 1 := eps_le_one_of_owp hπ
  obtain ⟨hπ_poly, hbij, hlen, _, hsec⟩ := hπ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hsec
  let piBitFn (p : List Bool × List Bool) : Bool :=
    (π p.2).getD (Decoder.unary.decode p.1) false
  have hpiBit_poly : ComputableInPolyTime piBitFn (encPair encBits encBits) encBool := by
    have hi : ComputableInPolyTime (fun p : List Bool × List Bool => Decoder.unary.decode p.1)
        (encPair encBits encBits) encUnary :=
      (fst encBits encBits).trans Decoder.unary.computableInPolyTime
    have hy : ComputableInPolyTime (fun p : List Bool × List Bool => π p.2)
        (encPair encBits encBits) encBits :=
      (snd encBits encBits).trans hπ_poly
    exact bitsGetDWithInput hy hi false
  obtain ⟨L_pi, hL_pi_ppoly, hL_pi_iff⟩ := PPoly.exists_of_polyTime hpiBit_poly
  obtain ⟨cπ, dπ, hL_pi_poly⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL_pi_ppoly)
  have hpi_bit_cc (k : ℕ) (j : Fin k) :
      complexity interpretation (single fun y : BitString k => piPerm hbij hlen k y j) ≤
        cπ * (3 * k + 4) ^ dπ + 2 := by
    let pref : List Bool := frame (encUnary j.val)
    let prefVec : BitString pref.length := BitString.ofList pref.length pref
    have hpref_len : pref.length = 2 * j.val + 1 := by simp [pref, length_frame, encUnary_apply]
    have hsub := complexity_substitute_le (prependInputs prefVec) (L_pi.slice (pref.length + k))
    have heq : (fun y : BitString k =>
        L_pi.slice (pref.length + k) (substitute (prependInputs prefVec) y)) =
        fun y => piPerm hbij hlen k y j := by
      funext y
      rw [Language.slice, Bool.eq_iff_iff, decide_eq_true_eq, substitute_prependInputs,
        List.ofFn_fin_append, ofFn_ofList_eq_bm rfl]
      change encPair encBits encBits (encUnary j.val, List.ofFn y) ∈ L_pi ↔ _
      rw [← hL_pi_iff, piPerm_apply]
      dsimp only [piBitFn, BitString.ofList]
      rw [Decoder.unary.decode_enc]
    rw [heq] at hsub
    have hle : pref.length + k + 1 ≤ 3 * k + 4 := by have := j.isLt; omega
    have := hL_pi_poly (pref.length + k)
    have := Nat.mul_le_mul_left cπ (Nat.pow_le_pow_left hle dπ)
    omega
  let D_s : ℕ := max dD (dπ + 1) + 2
  let C_s : ℕ := (cD + 2) + (cπ + 2) * 4 ^ dπ + 16
  have hev_sec := eventually_poly_mul_two_pow_le (α := ε / 2) (β := ε)
    (by positivity) (by linarith) ((96 * 70 ^ 3 * C_s : ℕ) : ℝ) 7 (D_s + 4)
    ((3 : ℝ) ^ (-ε)) (by positivity)
  have hev_inv := eventually_poly_mul_two_pow_le (α := ε / 2) (β := 1)
    (by positivity) (by linarith) 3360 3 1 (1 / 3) (by norm_num)
  filter_upwards [hev_sec, hev_inv, eventually_ge_atTop (max (2 * k₀ + 2) 16)] with
      n hsec_n hinv_n hn_big
  intro D hD_size
  by_contra hgt
  push Not at hgt
  set γ : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 2))
  set B : ℝ := (2 : ℝ) ^ ((n : ℝ) ^ (ε / 2))
  have hγ_eq : γ = 1 / (4 * B) := by
    dsimp only [γ, B]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have h2γ : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 2)) = 2 * γ := by dsimp [γ]; ring
  rw [h2γ] at hgt
  obtain ⟨C, hC_size, hC_inv⟩ :=
    bmTag_hybrid_inverter hbij hlen (by positivity : 0 < γ) (hpi_bit_cc (n / 2)) D hD_size hgt
  have h2K_le := bmTag_two_pow_K_le (k := n / 2) (n := n) (by omega)
    (Real.one_le_rpow (by norm_num) (by positivity) : (1 : ℝ) ≤ B) hγ_eq
  have hsF₀_le := bmTag_sF0_le (cD := cD) (dD := dD) (cπ := cπ) (dπ := dπ) (n := n)
  exact bmTag_gl_contradiction hε hbij hlen (by omega) rfl rfl hγ_eq h2K_le hsF₀_le
    (hk₀ (n / 2) (by omega)) hsec_n hinv_n C hC_size hC_inv

/-- For a `2 ^ (n ^ ε)`-secure one-way permutation `π` (`0 < ε`), any polynomial-size family of
circuits distinguishes `bmTag π t₁` from `bmTag π t₂` with advantage at most `2 ^ (-n ^ (ε / 2))`
for all sufficiently large `n`. -/
theorem bmTag_indistinguishable {π : List Bool → List Bool} {ε : ℝ}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π)
    (cD dD : ℕ) (t₁ t₂ : Bool × Bool) :
    ∀ᶠ n : ℕ in atTop,
      ∀ D : Circuit signature (n + 2) 1, D.size ≤ cD * (n + 1) ^ dD →
        |(#(univ.filter fun x : BitString n =>
            D.eval interpretation (BitString.ofList (n + 2) (bmTag π t₁ (List.ofFn x))) 0 =
              true) : ℝ) / (2 : ℝ) ^ n -
          (#(univ.filter fun x : BitString n =>
            D.eval interpretation (BitString.ofList (n + 2) (bmTag π t₂ (List.ofFn x))) 0 =
              true) : ℝ) / (2 : ℝ) ^ n| ≤
          (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 2)) := by
  classical
  have hlen := hπ.2.2.1
  filter_upwards [bmTag_indistinguishable_uniform hε hπ cD dD] with n hn D hD_size
  obtain ⟨D₁, hD₁_sz, hD₁_ev⟩ := exists_circuit_flipTag t₁ D
  obtain ⟨D₂, hD₂_sz, hD₂_ev⟩ := exists_circuit_flipTag t₂ D
  have h1 := hn D₁ (by omega)
  have h2 := hn D₂ (by omega)
  have hcard_bm (t : Bool × Bool) (D' : Circuit signature (n + 2) 1)
      (hD' : ∀ w, D'.eval interpretation w 0 = D.eval interpretation (flipTag n t w) 0) :
      #(univ.filter fun x : BitString n =>
          D'.eval interpretation
            (BitString.ofList (n + 2) (bmTag π (false, false) (List.ofFn x))) 0 = true) =
      #(univ.filter fun x : BitString n =>
          D.eval interpretation (BitString.ofList (n + 2) (bmTag π t (List.ofFn x))) 0 = true) := by
    congr 1; ext x; simp [hD', ← flipTag_bmTag hlen]
  have hcard_unif (t : Bool × Bool) (D' : Circuit signature (n + 2) 1)
      (hD' : ∀ w, D'.eval interpretation w 0 = D.eval interpretation (flipTag n t w) 0) :
      #(univ.filter fun w : BitString (n + 2) => D'.eval interpretation w 0 = true) =
      #(univ.filter fun w : BitString (n + 2) => D.eval interpretation w 0 = true) := by
    let eFlip : Equiv.Perm (BitString (n + 2)) :=
      { toFun := flipTag n t
        invFun := flipTag n t
        left_inv := flipTag_involutive n t
        right_inv := flipTag_involutive n t }
    refine Finset.card_equiv eFlip fun w => ?_
    simp [eFlip, hD']
  rw [hcard_bm t₁ D₁ hD₁_ev, hcard_unif t₁ D₁ hD₁_ev] at h1
  rw [hcard_bm t₂ D₂ hD₂_ev, hcard_unif t₂ D₂ hD₂_ev] at h2
  set p1 : ℝ := (#(univ.filter fun x : BitString n =>
    D.eval interpretation (BitString.ofList (n + 2) (bmTag π t₁ (List.ofFn x))) 0 = true) : ℝ) /
      (2 : ℝ) ^ n
  set p2 : ℝ := (#(univ.filter fun x : BitString n =>
    D.eval interpretation (BitString.ofList (n + 2) (bmTag π t₂ (List.ofFn x))) 0 = true) : ℝ) /
      (2 : ℝ) ^ n
  set pu : ℝ := (#(univ.filter fun w : BitString (n + 2) =>
    D.eval interpretation w 0 = true) : ℝ) / (2 : ℝ) ^ (n + 2)
  have htri : |p1 - p2| ≤ |p1 - pu| + |p2 - pu| := by
    have := abs_sub_le p1 pu p2
    rw [abs_sub_comm pu p2] at this
    exact this
  linarith

end Papers.arxiv_1001_0117
