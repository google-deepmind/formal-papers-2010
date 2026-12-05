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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mod-4 Boolean Quadratic Gauss-Sum Elimination Core

Defines the constant-width `ℤ/4ℤ` representation `Z4 := Bool × Bool` (with fourth-root periodicity
`i_pow_eq_of_mod_four`), the Boolean quadratic form `quadExp` / `quadSum`, the `O(n³)`
variable-elimination step `gaussStep` and driver `gaussElim`, and proves exact evaluation soundness
(`gaussElim_spec`).
-/

public section

namespace Papers.arxiv_1001_0464

open Turing.MultiTapeTM

/-! ### Constant-Width `ℤ/4ℤ` Arithmetic on `Bool × Bool` -/

/-- Element of `ℤ/4ℤ` encoded as `(lo, hi) : Bool × Bool` with value `lo + 2 * hi`. -/
abbrev Z4 : Type := Bool × Bool

/-- Integer value in `{0, 1, 2, 3}` of a `Z4` element. -/
@[expose] def z4Val (z : Z4) : ℕ :=
  (if z.1 then 1 else 0) + (if z.2 then 2 else 0)

@[simp] theorem z4Val_ff : z4Val (false, false) = 0 := rfl
@[simp] theorem z4Val_tf : z4Val (true, false) = 1 := rfl
@[simp] theorem z4Val_ft : z4Val (false, true) = 2 := rfl
@[simp] theorem z4Val_tt : z4Val (true, true) = 3 := rfl

/-- Addition modulo `4` on `Z4`. -/
@[expose] def add4 (a b : Z4) : Z4 :=
  (a.1 ^^ b.1, (a.2 ^^ b.2) ^^ (a.1 && b.1))

/-- Multiplication modulo `4` on `Z4`. -/
@[expose] def mul4 (a b : Z4) : Z4 :=
  (a.1 && b.1, (a.1 && b.2) ^^ (a.2 && b.1))

/-- Encoding of `Z4`. -/
abbrev encZ4 : Z4 ↪ List Bool := encPair encBool encBool

theorem z4Val_add4 (a b : Z4) : z4Val (add4 a b) % 4 = (z4Val a + z4Val b) % 4 := by
  revert a b; decide

private theorem z4Val_mul4 (a b : Z4) : z4Val (mul4 a b) % 4 = (z4Val a * z4Val b) % 4 := by
  revert a b; decide

private theorem z4Val_lt (z : Z4) : z4Val z < 4 := by
  revert z; decide

theorem i_pow_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul]
  have h4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
  rw [h4, one_pow, one_mul]

theorem i_pow_eq_of_mod_four {a b : ℕ} (h : a % 4 = b % 4) :
    Complex.I ^ a = Complex.I ^ b := by
  rw [i_pow_mod_four a, i_pow_mod_four b, h]

private theorem nat_sq_mod_four (n : ℕ) : (n * n) % 4 = n % 2 := by
  have h := Nat.mod_lt n (by decide : 0 < 4)
  have h1 : (n * n) % 4 = ((n % 4) * (n % 4)) % 4 := by simp [Nat.mul_mod]
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [h1, h2]
  generalize n % 4 = r at h ⊢
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem sum_ind_sq {m : ℕ} (f : Fin m → Bool) :
    (∑ k : Fin m, if f k then (1 : ℕ) else 0) * (∑ k : Fin m, if f k then 1 else 0) =
      (∑ k : Fin m, if f k then 1 else 0) +
      2 * (∑ j : Fin m, ∑ k : Fin m, if j.val < k.val ∧ f j ∧ f k then 1 else 0) := by
  let g (k : Fin m) : ℕ := if f k then 1 else 0
  change (∑ j : Fin m, g j) * (∑ k : Fin m, g k) =
    (∑ k : Fin m, g k) + 2 * (∑ j : Fin m, ∑ k : Fin m,
      if j.val < k.val ∧ f j ∧ f k then 1 else 0)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ j k : Fin m,
      g j * g k = (if j = k then g j else 0) +
        (if j.val < k.val then g j * g k else 0) +
        (if k.val < j.val then g j * g k else 0) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; cases f j <;> simp [g]
    · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hjk, hlt, Nat.not_lt.mpr (le_of_lt hlt)]
      · simp [hjk, hgt, Nat.not_lt.mpr (le_of_lt hgt)]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hsplit j k]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin m, ∑ k : Fin m, if j = k then g j else 0) = ∑ k : Fin m, g k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hsym : (∑ j : Fin m, ∑ k : Fin m, if k.val < j.val then g j * g k else 0) =
      ∑ j : Fin m, ∑ k : Fin m, if j.val < k.val then g j * g k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : j.val < k.val <;> simp [h, mul_comm]
  have hupper : (∑ j : Fin m, ∑ k : Fin m, if j.val < k.val then g j * g k else 0) =
      ∑ j : Fin m, ∑ k : Fin m, if j.val < k.val ∧ f j ∧ f k then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : j.val < k.val <;> cases hj : f j <;> cases hk : f k <;> simp [g, h, hj, hk]
  rw [hdiag, hsym, hupper]
  simp_rw [← Finset.mul_sum]
  omega

/-! ### List Element Deletion (`dropAt`) and Matrix Structural Invariant -/

/-- Delete the element at index `p` from list `xs` via `zipIdx` + `filter`. -/
@[expose] def dropAt {α : Type*} (p : ℕ) (xs : List α) : List α :=
  (xs.zipIdx.filter fun x => decide (x.2 ≠ p)).map Prod.fst

/-- Monotone index map skipping `p`. -/
@[expose] def skipP (p k : ℕ) : ℕ :=
  if k < p then k else k + 1

private theorem skipP_strictMono (p : ℕ) {a b : ℕ} (h : a < b) : skipP p a < skipP p b := by
  unfold skipP; split_ifs <;> omega
private theorem skipP_lt_iff (p a b : ℕ) : skipP p a < skipP p b ↔ a < b := by
  unfold skipP; split_ifs <;> omega
private theorem skipP_ne (p k : ℕ) : skipP p k ≠ p := by unfold skipP; split_ifs <;> omega
private theorem skipP_lt_of_lt {m p k : ℕ} (hp : p < m) (hk : k < m - 1) : skipP p k < m := by
  unfold skipP; split_ifs <;> omega

theorem dropAt_eq_eraseIdx {α : Type*} (p : ℕ) (xs : List α) :
    dropAt p xs = xs.eraseIdx p := by
  have hgen : ∀ (l : List α) (s : ℕ),
      ((l.zipIdx s).filter fun x => decide (x.2 ≠ p)).map Prod.fst =
        if s ≤ p then l.eraseIdx (p - s) else l := by
    intro l
    induction l with
    | nil => intro s; split_ifs <;> simp
    | cons a l ih =>
        intro s
        simp only [List.zipIdx_cons, List.filter_cons]
        by_cases hsp : s ≤ p
        · by_cases heq : s = p
          · subst heq
            have hnot : ¬ (s + 1 ≤ s) := by omega
            have hfalse : decide (s ≠ s) = false := decide_eq_false (not_not.mpr rfl)
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            rw [ih (s + 1), ite_eq_right hnot, ite_eq_left hsp, Nat.sub_self, List.eraseIdx_zero,
              List.tail_cons]
          · have hlt : s + 1 ≤ p := by omega
            have hne : decide (s ≠ p) = true := decide_eq_true heq
            have hsub : p - s = (p - (s + 1)) + 1 := by omega
            simp only [hne, List.map_cons, ih (s + 1), hlt, ↓reduceIte, hsp, hsub,
              List.eraseIdx_cons_succ]
        · have hne : decide (s ≠ p) = true := decide_eq_true (by omega)
          have hnot : ¬ (s + 1 ≤ p) := by omega
          simp only [hne, ↓reduceIte, List.map_cons, ih (s + 1), hnot, hsp]
  simpa [dropAt] using hgen xs 0

theorem length_dropAt {α : Type*} (p : ℕ) (xs : List α) :
    (dropAt p xs).length = if p < xs.length then xs.length - 1 else xs.length := by
  rw [dropAt_eq_eraseIdx, List.length_eraseIdx]

private theorem getElem_dropAt {α : Type*} {p : ℕ} {xs : List α} (hp : p < xs.length)
    {k : ℕ} (hk : k < (dropAt p xs).length) :
    (dropAt p xs)[k] =
      xs[skipP p k]'(by rw [length_dropAt, ite_eq_left hp] at hk; exact skipP_lt_of_lt hp hk) := by
  have hk' : k < xs.length - 1 := by rwa [length_dropAt, ite_eq_left hp] at hk
  simp only [dropAt_eq_eraseIdx, List.getElem_eraseIdx, skipP]
  split_ifs <;> rfl

private theorem getD_dropAt {α : Type*} {p : ℕ} {xs : List α} (hp : p < xs.length)
    {k : ℕ} (hk : k < xs.length - 1) (d : α) :
    (dropAt p xs).getD k d = xs.getD (skipP p k) d := by
  have hk1 : k < (dropAt p xs).length := by rw [length_dropAt, ite_eq_left hp]; exact hk
  rw [List.getD_eq_getElem _ _ hk1, getElem_dropAt hp hk1,
    List.getD_eq_getElem _ _ (skipP_lt_of_lt hp hk)]

/-- Valid symmetric zero-diagonal `m × m` Boolean quadratic matrix matching `l.length`. -/
@[expose] def ValidQuad (l : List Z4) (A : List (List Bool)) : Prop :=
  A.length = l.length ∧
    (∀ i < l.length, (A.getD i []).length = l.length) ∧
    (∀ i < l.length, ∀ j < l.length,
      (A.getD i []).getD j false = (A.getD j []).getD i false) ∧
    (∀ i < l.length, (A.getD i []).getD i false = false)

/-- Exponent modulo `4` of the Boolean quadratic form `(c, l, A)` on assignment `σ`. -/
@[expose] def quadExp (c : Z4) (l : List Z4) (A : List (List Bool))
    (σ : Fin l.length → Bool) : ℕ :=
  z4Val c +
    (∑ i : Fin l.length, if σ i then z4Val l[i.val] else 0) +
    2 * (∑ i : Fin l.length, ∑ j : Fin l.length,
      if i.val < j.val ∧ σ i ∧ σ j ∧ (A.getD i.val []).getD j.val false then 1 else 0)

theorem quadExp_eq (c : Z4) (l : List Z4) (A : List (List Bool)) (σ : Fin l.length → Bool) :
    quadExp c l A σ = z4Val c + (∑ i : Fin l.length, if σ i then z4Val l[i.val] else 0) +
      2 * (∑ i : Fin l.length, ∑ j : Fin l.length,
        if i.val < j.val ∧ σ i ∧ σ j ∧ (A.getD i.val []).getD j.val false then 1 else 0) := rfl

/-- Exact complex value of the mod-4 quadratic Gauss sum `∑_σ i^{quadExp c l A σ}`. -/
@[expose] def quadSum (c : Z4) (l : List Z4) (A : List (List Bool)) : ℂ :=
  ∑ σ : Fin l.length → Bool, Complex.I ^ (quadExp c l A σ)

theorem quadSum_eq (c : Z4) (l : List Z4) (A : List (List Bool)) :
    quadSum c l A = ∑ σ : Fin l.length → Bool, Complex.I ^ (quadExp c l A σ) := rfl

/-! ### Variable-Elimination Step and Exact Value Invariant -/

/-- State of the Gauss-sum elimination algorithm:
`(killed, (c, (l, (A, factors))))`, where each entry of `factors : List Z4` encodes a scalar
multiplier from `{2, 1 + i, 1 - i}` (`(true, false) ↦ 2`, `(false, true) ↦ 1 + i`,
`(true, true) ↦ 1 - i`). -/
abbrev GaussState : Type := Bool × (Z4 × (List Z4 × (List (List Bool) × List Z4)))

/-- Encoding of `GaussState` (with growing `factors` on the rightmost weight-1 position). -/
abbrev encGaussState : GaussState ↪ List Bool :=
  encPair encBool (encPair encZ4 (encPair (encList encZ4)
    (encPair (encList (encList encBool)) (encList encZ4))))

/-- Decode a factor tag in `Z4` to its complex value (`2`, `1 + i`, `1 - i`, or `0`). -/
@[expose] def factorVal (z : Z4) : ℂ :=
  match z with
  | (false, false) => 0
  | (true, false) => 2
  | (false, true) => 1 + Complex.I
  | (true, true) => 1 - Complex.I

/-- Decode a factor tag in `Z4` to an index in `[0, 2, 1 + i, 1 - i, i]`. -/
@[expose] def factorIdx (z : Z4) : ℕ :=
  match z with
  | (false, false) => 0
  | (true, false) => 1
  | (false, true) => 2
  | (true, true) => 3

/-- Constant table `[0, 2, 1 + i, 1 - i, i]` used with `BSSPolyTime.of_polyTime_const_prod`. -/
@[expose] def gaussConsts : List ℂ :=
  [0, 2, 1 + Complex.I, 1 - Complex.I, Complex.I]

@[simp] theorem gaussConsts_length : gaussConsts.length = 5 := rfl

theorem factorIdx_lt_gaussConsts_length (z : Z4) : factorIdx z < gaussConsts.length := by
  rcases z with ⟨x, y⟩; cases x <;> cases y <;> decide

private theorem gaussConsts_getD_factorIdx (z : Z4) :
    gaussConsts.getD (factorIdx z) 0 = factorVal z := by
  cases z with | mk a b => cases a <;> cases b <;> rfl

/-- Update linear vector `l'` in Case 1 (odd `l₀`). -/
@[expose] def updateLCase1 (w : Z4) (r₀ : List Bool) (l' : List Z4) : List Z4 :=
  l'.zipIdx.map fun q => if r₀.getD q.2 false then add4 q.1 w else q.1

@[simp] theorem updateLCase1_length (w : Z4) (r₀ : List Bool) (l' : List Z4) :
    (updateLCase1 w r₀ l').length = l'.length := by simp [updateLCase1]

/-- Update quadratic matrix `A'` in Case 1 (odd `l₀`). -/
@[expose] def updateACase1 (r₀ : List Bool) (A' : List (List Bool)) : List (List Bool) :=
  A'.zipIdx.map fun row =>
    let rj := r₀.getD row.2 false
    row.1.zipIdx.map fun cell =>
      cell.1 ^^ (decide (row.2 ≠ cell.2) && rj && r₀.getD cell.2 false)

@[simp] theorem updateACase1_length (r₀ : List Bool) (A' : List (List Bool)) :
    (updateACase1 r₀ A').length = A'.length := by simp [updateACase1]

theorem updateACase1_getElem_length (r₀ : List Bool) (A' : List (List Bool))
    {i : ℕ} (hi : i < (updateACase1 r₀ A').length) :
    ((updateACase1 r₀ A')[i]'hi).length = (A'[i]'(by simpa using hi)).length := by
  simp [updateACase1]

/-- Update linear vector `l''` in Case 2b (even `l₀`, pivot `p < m`). -/
@[expose] def updateLCase2 (b₀ : Bool) (vp : Z4) (r₀' rp : List Bool) (l'' : List Z4) : List Z4 :=
  let vpB := mul4 vp (true, b₀)
  l''.zipIdx.map fun q =>
    let rk := r₀'.getD q.2 false
    let rpk := rp.getD q.2 false
    let t1 := if rk then add4 q.1 vpB else q.1
    add4 t1 (false, (b₀ && rpk) ^^ (rk && rpk))

@[simp] theorem updateLCase2_length (b₀ : Bool) (vp : Z4) (r₀' rp : List Bool) (l'' : List Z4) :
    (updateLCase2 b₀ vp r₀' rp l'').length = l''.length := by simp [updateLCase2]

/-- Update quadratic matrix `A''` in Case 2b (even `l₀`, pivot `p < m`). -/
@[expose] def updateACase2 (vp1 : Bool) (r₀' rp : List Bool)
    (A'' : List (List Bool)) : List (List Bool) :=
  A''.zipIdx.map fun row =>
    let r0j := r₀'.getD row.2 false
    let rpj := rp.getD row.2 false
    row.1.zipIdx.map fun cell =>
      let r0k := r₀'.getD cell.2 false
      let rpk := rp.getD cell.2 false
      let delta := (vp1 && r0j && r0k) ^^ ((r0j && rpk) ^^ (rpj && r0k))
      cell.1 ^^ (decide (row.2 ≠ cell.2) && delta)

@[simp] theorem updateACase2_length (vp1 : Bool) (r₀' rp : List Bool) (A'' : List (List Bool)) :
    (updateACase2 vp1 r₀' rp A'').length = A''.length := by simp [updateACase2]

theorem updateACase2_getElem_length (vp1 : Bool) (r₀' rp : List Bool) (A'' : List (List Bool))
    {i : ℕ} (hi : i < (updateACase2 vp1 r₀' rp A'').length) :
    ((updateACase2 vp1 r₀' rp A'')[i]'hi).length = (A''[i]'(by simpa using hi)).length := by
  simp [updateACase2]

/-- One elimination step reducing the number of variables by `1` or `2`. -/
@[expose] def gaussStep (st : GaussState) : GaussState :=
  let killed := st.1
  let c := st.2.1
  let l := st.2.2.1
  let A := st.2.2.2.1
  let facs := st.2.2.2.2
  if killed then st
  else
    match l with
    | [] => st
    | l₀ :: lTail =>
        let r₀ := (A.getD 0 []).tail
        let A' := A.tail.map List.tail
        if l₀.1 then
          let w : Z4 := (true, !l₀.2)
          let fac : Z4 := if l₀.2 then (true, true) else (false, true)
          (false, (c, (updateLCase1 w r₀ lTail, (updateACase1 r₀ A', fac :: facs))))
        else
          let b₀ := l₀.2
          let p := r₀.findIdx id
          if p < lTail.length then
            let vp := lTail.getD p (false, false)
            let r₀' := dropAt p r₀
            let rp := dropAt p (A'.getD p [])
            let l'' := dropAt p lTail
            let A'' := (dropAt p A').map (dropAt p)
            let c' := if b₀ then add4 c vp else c
            (false, (c', (updateLCase2 b₀ vp r₀' rp l'',
              (updateACase2 vp.1 r₀' rp A'', (true, false) :: facs))))
          else if b₀ then
            (true, (c, ([], ([], facs))))
          else
            (false, (c, (lTail, (A', (true, false) :: facs))))

@[simp] theorem gaussStep_true (x : Z4 × (List Z4 × (List (List Bool) × List Z4))) :
    gaussStep (true, x) = (true, x) := rfl

@[simp] theorem gaussStep_nil (c : Z4) (A : List (List Bool)) (facs : List Z4) :
    gaussStep (false, (c, ([], (A, facs)))) = (false, (c, ([], (A, facs)))) := rfl

theorem gaussStep_cons_odd {c l₀ : Z4} {lTail : List Z4} {A : List (List Bool)} {facs : List Z4}
    (hodd : l₀.1 = true) :
    gaussStep (false, (c, (l₀ :: lTail, (A, facs)))) =
      (false, (c, (updateLCase1 (true, !l₀.2) (A.getD 0 []).tail lTail,
        (updateACase1 (A.getD 0 []).tail (A.tail.map List.tail),
          (if l₀.2 then (true, true) else (false, true)) :: facs)))) := by
  simp [gaussStep, hodd]

theorem gaussStep_cons_even {c l₀ : Z4} {lTail : List Z4} {A : List (List Bool)} {facs : List Z4}
    (heven : l₀.1 = false) :
    gaussStep (false, (c, (l₀ :: lTail, (A, facs)))) =
      let r₀ := (A.getD 0 []).tail
      let A' := A.tail.map List.tail
      let p := r₀.findIdx id
      if p < lTail.length then
        let vp := lTail.getD p (false, false)
        let r₀' := dropAt p r₀; let rp := dropAt p (A'.getD p [])
        (false, ((if l₀.2 then add4 c vp else c),
          (updateLCase2 l₀.2 vp r₀' rp (dropAt p lTail),
            (updateACase2 vp.1 r₀' rp ((dropAt p A').map (dropAt p)), (true, false) :: facs))))
      else if l₀.2 then (true, (c, ([], ([], facs))))
      else (false, (c, (lTail, (A', (true, false) :: facs)))) := by
  simp [gaussStep, heven]

/-- Product of accumulated factors times `quadSum` (or `0` when killed). -/
@[expose] def gaussStateVal (st : GaussState) : ℂ :=
  if st.1 then 0
  else (st.2.2.2.2.map factorVal).prod * quadSum st.2.1 st.2.2.1 st.2.2.2.1

private theorem validQuad_tail {l₀ : Z4} {lTail : List Z4} {A : List (List Bool)}
    (hV : ValidQuad (l₀ :: lTail) A) :
    ValidQuad lTail (A.tail.map List.tail) := by
  rcases hV with ⟨hAlen, hRowLen, hSym, hDiag⟩
  have hget : ∀ i < lTail.length, ∀ j < lTail.length,
      ((A.tail.map List.tail).getD i []).getD j false =
        (A.getD (i + 1) []).getD (j + 1) false := by
    intro i hi j hj
    have hi1 : i + 1 < A.length := by rw [hAlen, List.length_cons]; omega
    have hiA : i < (A.tail.map List.tail).length := by simp [hAlen]; omega
    have hrow : (A.tail.map List.tail).getD i [] = (A.getD (i + 1) []).tail := by
      rw [List.getD_eq_getElem _ _ hiA, List.getElem_map, List.getElem_tail,
        List.getD_eq_getElem _ _ hi1]
    rw [hrow]
    have hlen1 : (A.getD (i + 1) []).length = lTail.length + 1 := hRowLen (i + 1) (by simp; omega)
    rw [List.getD_eq_getElem (A.getD (i + 1) []).tail false
        (by rw [List.length_tail, hlen1]; omega),
      List.getElem_tail, List.getD_eq_getElem (A.getD (i + 1) []) false (by omega)]
  refine ⟨by simp [hAlen], fun i hi => ?_, fun i hi j hj => ?_, fun i hi => ?_⟩
  · have hi1 : i + 1 < A.length := by rw [hAlen, List.length_cons]; omega
    have hiA : i < (A.tail.map List.tail).length := by simp [hAlen]; omega
    rw [List.getD_eq_getElem _ _ hiA, List.getElem_map, List.getElem_tail, List.length_tail]
    have hlen1 : (A[i + 1]'hi1).length = lTail.length + 1 := by
      rw [← List.getD_eq_getElem A [] hi1]; exact hRowLen (i + 1) (by simp; omega)
    omega
  · rw [hget i hi j hj, hget j hj i hi]
    exact hSym (i + 1) (by simp; omega) (j + 1) (by simp; omega)
  · rw [hget i hi i hi]
    exact hDiag (i + 1) (by simp; omega)

private theorem validQuad_updateCase1 {r₀ : List Bool} {l' : List Z4} {A' : List (List Bool)}
    (w : Z4) (hV : ValidQuad l' A') :
    ValidQuad (updateLCase1 w r₀ l') (updateACase1 r₀ A') := by
  rcases hV with ⟨hAlen, hRowLen, hSym, hDiag⟩
  have hLlen : (updateLCase1 w r₀ l').length = l'.length := by simp [updateLCase1]
  have hget : ∀ i < l'.length, ∀ j < l'.length,
      ((updateACase1 r₀ A').getD i []).getD j false =
        ((A'.getD i []).getD j false ^^
          (decide (i ≠ j) && r₀.getD i false && r₀.getD j false)) := by
    intro i hi j hj
    have hiA : i < (updateACase1 r₀ A').length := by simp [updateACase1, hAlen, hi]
    have hrow : (updateACase1 r₀ A').getD i [] =
        (A'.getD i []).zipIdx.map fun cell =>
          cell.1 ^^ (decide (i ≠ cell.2) && r₀.getD i false && r₀.getD cell.2 false) := by
      rw [List.getD_eq_getElem _ _ hiA]
      simp only [updateACase1, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      rw [List.getD_eq_getElem A' [] (by rw [hAlen]; exact hi)]
    rw [hrow]
    have hjR : j < (A'.getD i []).length := by rw [hRowLen i hi]; exact hj
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_zipIdx]; exact hjR),
      List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem (A'.getD i []) false
      hjR]
  refine ⟨by simp [updateACase1, updateLCase1, hAlen], fun i hi => ?_,
    fun i hi j hj => ?_, fun i hi => ?_⟩
  · rw [hLlen] at hi ⊢
    have hiA : i < (updateACase1 r₀ A').length := by simp [updateACase1, hAlen, hi]
    rw [List.getD_eq_getElem _ _ hiA]
    simp only [updateACase1, List.getElem_map, List.getElem_zipIdx, List.length_map,
      List.length_zipIdx]
    rw [← List.getD_eq_getElem A' [] (by rw [hAlen]; exact hi)]
    exact hRowLen i hi
  · rw [hLlen] at hi hj
    rw [hget i hi j hj, hget j hj i hi, hSym i hi j hj]
    by_cases h : i = j
    · subst h; simp
    · have h1 : decide (i ≠ j) = true := decide_eq_true h
      have h2 : decide (j ≠ i) = true := decide_eq_true (Ne.symm h)
      rw [h1, h2]; congr 1; cases r₀.getD i false <;> cases r₀.getD j false <;> decide
  · rw [hLlen] at hi
    rw [hget i hi i hi, hDiag i hi]; simp

private theorem validQuad_dropAt {l' : List Z4} {A' : List (List Bool)} {p : ℕ}
    (hp : p < l'.length) (hV : ValidQuad l' A') :
    ValidQuad (dropAt p l') ((dropAt p A').map (dropAt p)) := by
  rcases hV with ⟨hAlen, hRowLen, hSym, hDiag⟩
  have hLlen : (dropAt p l').length = l'.length - 1 := by rw [length_dropAt, ite_eq_left hp]
  have hAlen' : ((dropAt p A').map (dropAt p)).length = l'.length - 1 := by
    simp [length_dropAt, hAlen, hp]
  have hpA : p < A'.length := by rw [hAlen]; exact hp
  have hget : ∀ i < l'.length - 1, ∀ j < l'.length - 1,
      (((dropAt p A').map (dropAt p)).getD i []).getD j false =
        (A'.getD (skipP p i) []).getD (skipP p j) false := by
    intro i hi j hj
    have hiM : i < ((dropAt p A').map (dropAt p)).length := by rw [hAlen']; exact hi
    have hiD : i < (dropAt p A').length := by rw [length_dropAt, ite_eq_left hpA, hAlen]; exact hi
    have hrow : ((dropAt p A').map (dropAt p)).getD i [] = dropAt p (A'.getD (skipP p i) []) := by
      rw [List.getD_eq_getElem _ _ hiM, List.getElem_map, getElem_dropAt hpA hiD,
        List.getD_eq_getElem A' [] (by rw [hAlen]; exact skipP_lt_of_lt hp hi)]
    rw [hrow]
    have hlenR : (A'.getD (skipP p i) []).length = l'.length := hRowLen _ (skipP_lt_of_lt hp hi)
    exact getD_dropAt (by omega) (by omega) false
  refine ⟨by rw [hLlen, hAlen'], fun i hi => ?_, fun i hi j hj => ?_, fun i hi => ?_⟩
  · rw [hLlen] at hi ⊢
    have hiM : i < ((dropAt p A').map (dropAt p)).length := by rw [hAlen']; exact hi
    have hiD : i < (dropAt p A').length := by rw [length_dropAt, ite_eq_left hpA, hAlen]; exact hi
    rw [List.getD_eq_getElem _ _ hiM, List.getElem_map, getElem_dropAt hpA hiD, length_dropAt]
    have hlenR : (A'[skipP p i]'(by rw [hAlen]; exact skipP_lt_of_lt hp hi)).length =
        l'.length := by
      rw [← List.getD_eq_getElem A' [] (by rw [hAlen]; exact skipP_lt_of_lt hp hi)]
      exact hRowLen _ (skipP_lt_of_lt hp hi)
    rw [hlenR, ite_eq_left hp]
  · rw [hLlen] at hi hj
    rw [hget i hi j hj, hget j hj i hi]
    exact hSym _ (skipP_lt_of_lt hp hi) _ (skipP_lt_of_lt hp hj)
  · rw [hLlen] at hi
    rw [hget i hi i hi]
    exact hDiag _ (skipP_lt_of_lt hp hi)

private theorem validQuad_updateCase2 (b₀ : Bool) (vp : Z4) (r₀' rp : List Bool)
    {l'' : List Z4} {A'' : List (List Bool)} (hV : ValidQuad l'' A'') :
    ValidQuad (updateLCase2 b₀ vp r₀' rp l'') (updateACase2 vp.1 r₀' rp A'') := by
  rcases hV with ⟨hAlen, hRowLen, hSym, hDiag⟩
  have hLlen : (updateLCase2 b₀ vp r₀' rp l'').length = l''.length := by simp [updateLCase2]
  have hget : ∀ i < l''.length, ∀ j < l''.length,
      ((updateACase2 vp.1 r₀' rp A'').getD i []).getD j false =
        ((A''.getD i []).getD j false ^^ (decide (i ≠ j) &&
          ((vp.1 && r₀'.getD i false && r₀'.getD j false) ^^
            ((r₀'.getD i false && rp.getD j false) ^^
              (rp.getD i false && r₀'.getD j false))))) := by
    intro i hi j hj
    have hiA : i < (updateACase2 vp.1 r₀' rp A'').length := by simp [updateACase2, hAlen, hi]
    have hrow : (updateACase2 vp.1 r₀' rp A'').getD i [] =
        (A''.getD i []).zipIdx.map fun cell =>
          cell.1 ^^ (decide (i ≠ cell.2) &&
            ((vp.1 && r₀'.getD i false && r₀'.getD cell.2 false) ^^
              ((r₀'.getD i false && rp.getD cell.2 false) ^^
                (rp.getD i false && r₀'.getD cell.2 false)))) := by
      rw [List.getD_eq_getElem _ _ hiA]
      simp only [updateACase2, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      rw [List.getD_eq_getElem A'' [] (by rw [hAlen]; exact hi)]
    rw [hrow]
    have hjR : j < (A''.getD i []).length := by rw [hRowLen i hi]; exact hj
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_zipIdx]; exact hjR),
      List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      List.getD_eq_getElem (A''.getD i []) false hjR]
  refine ⟨by simp [updateACase2, updateLCase2, hAlen], fun i hi => ?_,
    fun i hi j hj => ?_, fun i hi => ?_⟩
  · rw [hLlen] at hi ⊢
    have hiA : i < (updateACase2 vp.1 r₀' rp A'').length := by simp [updateACase2, hAlen, hi]
    rw [List.getD_eq_getElem _ _ hiA]
    simp only [updateACase2, List.getElem_map, List.getElem_zipIdx, List.length_map,
      List.length_zipIdx]
    rw [← List.getD_eq_getElem A'' [] (by rw [hAlen]; exact hi)]
    exact hRowLen i hi
  · rw [hLlen] at hi hj
    rw [hget i hi j hj, hget j hj i hi, hSym i hi j hj]
    by_cases h : i = j
    · subst h; simp
    · have h1 : decide (i ≠ j) = true := decide_eq_true h
      have h2 : decide (j ≠ i) = true := decide_eq_true (Ne.symm h)
      rw [h1, h2]
      congr 1
      cases vp.1 <;> cases r₀'.getD i false <;> cases r₀'.getD j false <;>
        cases rp.getD i false <;> cases rp.getD j false <;> decide
  · rw [hLlen] at hi
    rw [hget i hi i hi, hDiag i hi]; simp

/-- Split `quadExp` on `l₀ :: lTail` into the `σ 0 = false` part plus the `σ 0 = true` terms. -/
private theorem quadExp_cons {c l₀ : Z4} {lTail : List Z4} {A : List (List Bool)}
    (hV : ValidQuad (l₀ :: lTail) A) (x₀ : Bool) (σ₁ : Fin lTail.length → Bool) :
    let σ : Fin (l₀ :: lTail).length → Bool := Fin.cons x₀ σ₁
    quadExp c (l₀ :: lTail) A σ =
      quadExp c lTail (A.tail.map List.tail) σ₁ +
        if x₀ then
          z4Val l₀ + 2 * (∑ k : Fin lTail.length,
            if σ₁ k ∧ (A.getD 0 []).tail.getD k.val false then 1 else 0)
        else 0 := by
  rcases hV with ⟨hAlen, hRowLen, _, _⟩
  intro σ
  unfold quadExp
  have hlin : (∑ i : Fin (l₀ :: lTail).length, if σ i then z4Val (l₀ :: lTail)[i.val] else 0) =
      (if x₀ then z4Val l₀ else 0) +
        ∑ k : Fin lTail.length, if σ₁ k then z4Val lTail[k.val] else 0 := by
    change (∑ i : Fin (lTail.length + 1), if σ i then z4Val (l₀ :: lTail)[i.val] else 0) = _
    rw [Fin.sum_univ_succ]; rfl
  have hr0 : ∀ k : Fin lTail.length,
      (A.getD 0 []).getD (k.val + 1) false = (A.getD 0 []).tail.getD k.val false := by
    intro k
    have hlen0 : (A.getD 0 []).length = lTail.length + 1 := hRowLen 0 (by simp)
    rw [List.getD_eq_getElem (A.getD 0 []) false (by omega),
      List.getD_eq_getElem (A.getD 0 []).tail false (by rw [List.length_tail, hlen0]; omega),
      List.getElem_tail]
  have hA' : ∀ j k : Fin lTail.length,
      (A.getD (j.val + 1) []).getD (k.val + 1) false =
        ((A.tail.map List.tail).getD j.val []).getD k.val false := by
    intro j k
    have hj1 : j.val + 1 < A.length := by rw [hAlen, List.length_cons]; omega
    have hjA : j.val < (A.tail.map List.tail).length := by simp [hAlen]
    have hrow : (A.tail.map List.tail).getD j.val [] = (A.getD (j.val + 1) []).tail := by
      rw [List.getD_eq_getElem _ _ hjA, List.getElem_map, List.getElem_tail,
        List.getD_eq_getElem A [] hj1]
    rw [hrow]
    have hlen1 : (A.getD (j.val + 1) []).length = lTail.length + 1 :=
      hRowLen (j.val + 1) (by simp)
    rw [List.getD_eq_getElem (A.getD (j.val + 1) []) false (by omega),
      List.getD_eq_getElem (A.getD (j.val + 1) []).tail false
        (by rw [List.length_tail, hlen1]; omega), List.getElem_tail]
  have hquad :
      (∑ i : Fin (l₀ :: lTail).length, ∑ j : Fin (l₀ :: lTail).length,
        if i.val < j.val ∧ σ i ∧ σ j ∧ (A.getD i.val []).getD j.val false then 1 else 0) =
      (if x₀ then ∑ k : Fin lTail.length,
          if σ₁ k ∧ (A.getD 0 []).tail.getD k.val false then 1 else 0 else 0) +
      (∑ j : Fin lTail.length, ∑ k : Fin lTail.length,
        if j.val < k.val ∧ σ₁ j ∧ σ₁ k ∧
            ((A.tail.map List.tail).getD j.val []).getD k.val false then 1 else 0) := by
    change (∑ i : Fin (lTail.length + 1), ∑ j : Fin (lTail.length + 1),
        if i.val < j.val ∧ σ i ∧ σ j ∧ (A.getD i.val []).getD j.val false then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_add, σ,
        Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Nat.zero_lt_succ, true_and]
      cases x₀
      · simp
      · simp only [true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hr0 k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, false_and, ↓reduceIte, zero_add,
        Nat.add_lt_add_iff_right, σ, Fin.cons_succ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hA' j k]
  rw [hlin, hquad]
  cases x₀
  · simp
  · simp; omega

/-- Equivalence splitting `Fin (m + 1) → Bool` into `Bool × (Fin m → Bool)`. -/
private def splitFinSucc (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun σ := (σ 0, fun k => σ k.succ)
  left_inv p := by ext <;> simp
  right_inv σ := by ext i; refine Fin.cases ?_ ?_ i <;> simp

/-- Equivalence splitting `Fin m → Bool` at coordinate `p < m` into
`Bool × (Fin (m - 1) → Bool)`. -/
private def splitFinAt {m p : ℕ} (hp : p < m) :
    (Bool × (Fin (m - 1) → Bool)) ≃ (Fin m → Bool) where
  toFun q i :=
    if h0 : i.val = p then q.1
    else if h : i.val < p then q.2 ⟨i.val, by omega⟩
    else q.2 ⟨i.val - 1, by have := i.isLt; omega⟩
  invFun σ := (σ ⟨p, hp⟩, fun k => σ ⟨skipP p k.val, skipP_lt_of_lt hp k.isLt⟩)
  left_inv q := by
    ext
    · simp
    · rename_i k
      simp only [skipP]
      by_cases hk : k.val < p
      · have hne : k.val ≠ p := by omega
        simp [hk, hne]
      · have hne : k.val + 1 ≠ p := by omega
        have hnot : ¬ (k.val + 1 < p) := by omega
        simp [hk, hne, hnot]
  right_inv σ := by
    ext i
    by_cases h1 : i.val = p
    · have hi : i = ⟨p, hp⟩ := Fin.ext h1
      simp [hi]
    · by_cases h2 : i.val < p
      · simp [h1, h2, skipP]
      · have hnot : ¬ (i.val - 1 < p) := by omega
        have hsub : i.val - 1 + 1 = i.val := by omega
        simp [h1, h2, skipP, hnot, hsub]

private theorem arrowCongr_finCongr_apply {n m : ℕ} (h : m = n) (σ : Fin n → Bool) (k : Fin n) :
    (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool) σ) (finCongr h.symm k) = σ k := by
  subst h; rfl

private theorem quadSum_cons_split {c l₀ : Z4} {lTail : List Z4} {A : List (List Bool)}
    (hV : ValidQuad (l₀ :: lTail) A) :
    quadSum c (l₀ :: lTail) A =
      ∑ σ₁ : Fin lTail.length → Bool,
        Complex.I ^ (quadExp c lTail (A.tail.map List.tail) σ₁) *
          (1 + Complex.I ^ (z4Val l₀ +
            2 * ∑ k : Fin lTail.length,
              if σ₁ k ∧ (A.getD 0 []).tail.getD k.val false then 1 else 0)) := by
  unfold quadSum
  change (∑ σ : Fin (lTail.length + 1) → Bool, Complex.I ^ quadExp c (l₀ :: lTail) A σ) = _
  rw [← Equiv.sum_comp (splitFinSucc lTail.length), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  rw [Fintype.sum_bool, add_comm]
  have hF := quadExp_cons (c := c) hV false σ₁
  have hT := quadExp_cons (c := c) hV true σ₁
  simp only [splitFinSucc, Equiv.coe_fn_mk, hF, hT, Bool.false_eq_true, ↓reduceIte,
    add_zero, pow_add]
  ring

/-- Case 1 (odd `l₀`) value preservation for `gaussStep`. -/
private theorem gaussStep_spec_case1 {c l₀ : Z4} {lTail : List Z4} {A : List (List Bool)}
    (hV : ValidQuad (l₀ :: lTail) A) (hodd : l₀.1 = true) :
    let r₀ := (A.getD 0 []).tail
    let A' := A.tail.map List.tail
    let w : Z4 := (true, !l₀.2)
    let fac : Z4 := if l₀.2 then (true, true) else (false, true)
    factorVal fac * quadSum c (updateLCase1 w r₀ lTail) (updateACase1 r₀ A') =
      quadSum c (l₀ :: lTail) A := by
  intro r₀ A' w fac
  have hV' : ValidQuad lTail A' := validQuad_tail hV
  rw [quadSum_cons_split hV]
  have hLlen : (updateLCase1 w r₀ lTail).length = lTail.length := by simp [updateLCase1]
  unfold quadSum
  rw [← Equiv.sum_comp (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  let T := ∑ k : Fin lTail.length, if σ₁ k ∧ r₀.getD k.val false then 1 else 0
  have hfac_eq : 1 + Complex.I ^ (z4Val l₀ + 2 * T) =
      factorVal fac * Complex.I ^ (z4Val w * (T % 2)) := by
    have hT2 : (z4Val l₀ + 2 * T) % 4 = (z4Val l₀ + 2 * (T % 2)) % 4 := by omega
    rw [i_pow_eq_of_mod_four hT2]
    rcases l₀ with ⟨l01, l02⟩
    dsimp only at hodd; subst hodd
    have hTm := Nat.mod_lt T (by decide : 0 < 2)
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    have hI5 : Complex.I ^ 5 = Complex.I := by
      calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    cases l02 <;> rcases (show T % 2 = 0 ∨ T % 2 = 1 by omega) with h | h
    · simp [fac, factorVal, w, z4Val, h]
    · simp only [fac, factorVal, w, z4Val, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Nat.reduceAdd, Nat.reduceMul, hI3]
      linear_combination Complex.I_sq
    · simp only [fac, factorVal, w, z4Val, h, ↓reduceIte, Bool.not_true, Nat.reduceAdd,
        Nat.reduceMul, hI3]
      ring
    · simp only [fac, factorVal, w, z4Val, h, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        Nat.reduceAdd, Nat.reduceMul, hI5]
      linear_combination Complex.I_sq
  rw [hfac_eq]
  have hexp_eq : (quadExp c (updateLCase1 w r₀ lTail) (updateACase1 r₀ A')
        (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁)) % 4 =
      (quadExp c lTail A' σ₁ + z4Val w * (T % 2)) % 4 := by
    have hsq : T % 2 = (T * T) % 4 := (nat_sq_mod_four T).symm
    have hTsq := sum_ind_sq (fun k : Fin lTail.length => σ₁ k && r₀.getD k.val false)
    have hTeq : (∑ k : Fin lTail.length,
        if (σ₁ k && r₀.getD k.val false) = true then 1 else 0) = T :=
      Finset.sum_congr rfl fun k _ => by cases σ₁ k <;> cases r₀.getD k.val false <;> rfl
    rw [hTeq] at hTsq
    have hlinU : (∑ k : Fin (updateLCase1 w r₀ lTail).length,
        if (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) k then
          z4Val (updateLCase1 w r₀ lTail)[k.val] else 0) % 4 =
        ((∑ k : Fin lTail.length, if σ₁ k then z4Val lTail[k.val] else 0) +
          z4Val w * T) % 4 := by
      rw [← Equiv.sum_comp (finCongr hLlen.symm)]
      have hterm : ∀ k : Fin lTail.length,
          (if σ₁ k then z4Val ((updateLCase1 w r₀ lTail)[k.val]'(by omega)) else 0) % 4 =
          ((if σ₁ k then z4Val lTail[k.val] else 0) +
            z4Val w * (if σ₁ k ∧ r₀.getD k.val false then 1 else 0)) % 4 := by
        intro k
        have hu : (updateLCase1 w r₀ lTail)[k.val]'(by omega) =
            if r₀.getD k.val false then add4 lTail[k.val] w else lTail[k.val] := by
          simp [updateLCase1]
        rw [hu]
        cases σ₁ k <;> cases r₀.getD k.val false
        · simp
        · simp
        · simp
        · simp [z4Val_add4]
      have hsumMod : ∀ (s : Finset (Fin lTail.length)) (f g : Fin lTail.length → ℕ),
          (∀ k ∈ s, f k % 4 = g k % 4) → (∑ k ∈ s, f k) % 4 = (∑ k ∈ s, g k) % 4 := by
        intro s f g hfg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
              hfg a (Finset.mem_insert_self a s),
              ih (fun k hk => hfg k (Finset.mem_insert_of_mem hk)), ← Nat.add_mod]
      have h1 := hsumMod Finset.univ _ _ (fun k _ => hterm k)
      have hmulT : z4Val w * T =
          ∑ k : Fin lTail.length, z4Val w * (if σ₁ k ∧ r₀.getD k.val false then 1 else 0) :=
        Finset.mul_sum ..
      rw [hmulT, ← Finset.sum_add_distrib]
      have hlhs : (∑ k : Fin lTail.length,
          if (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) (finCongr hLlen.symm k)
          then z4Val (updateLCase1 w r₀ lTail)[(finCongr hLlen.symm k).val] else 0) =
          ∑ k : Fin lTail.length,
            if σ₁ k then z4Val ((updateLCase1 w r₀ lTail)[k.val]'(by omega)) else 0 :=
        Finset.sum_congr rfl fun k _ => by rw [arrowCongr_finCongr_apply hLlen]; rfl
      rw [hlhs]; exact h1
    have hquadU : (2 * ∑ j : Fin (updateLCase1 w r₀ lTail).length,
        ∑ k : Fin (updateLCase1 w r₀ lTail).length,
          if j.val < k.val ∧
              (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) j ∧
              (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) k ∧
              ((updateACase1 r₀ A').getD j.val []).getD k.val false then 1 else 0) % 4 =
        (2 * (∑ j : Fin lTail.length, ∑ k : Fin lTail.length,
            if j.val < k.val ∧ σ₁ j ∧ σ₁ k ∧ (A'.getD j.val []).getD k.val false
            then 1 else 0) +
          2 * (∑ j : Fin lTail.length, ∑ k : Fin lTail.length,
            if j.val < k.val ∧ (σ₁ j && r₀.getD j.val false) ∧ (σ₁ k && r₀.getD k.val false)
            then 1 else 0)) % 4 := by
      rw [← Equiv.sum_comp (finCongr hLlen.symm)]
      simp_rw [← Equiv.sum_comp (finCongr hLlen.symm)]
      have hAget : ∀ j k : Fin lTail.length, j.val < k.val →
          ((updateACase1 r₀ A').getD j.val []).getD k.val false =
            ((A'.getD j.val []).getD k.val false ^^
              (r₀.getD j.val false && r₀.getD k.val false)) := by
        intro j k hjk
        have hjA : j.val < (updateACase1 r₀ A').length := by
          simp [updateACase1, hV'.1, j.isLt]
        have hj' : j.val < A'.length := by rw [hV'.1]; exact j.isLt
        have hkR : k.val < (A'.getD j.val []).length := by
          rw [hV'.2.1 j.val j.isLt]; exact k.isLt
        rw [List.getD_eq_getElem _ _ hjA]
        simp only [updateACase1, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        rw [← List.getD_eq_getElem A' [] hj']
        have hkR' : k.val < ((A'.getD j.val []).zipIdx.map fun cell =>
            cell.1 ^^ (decide (j.val ≠ cell.2) && r₀.getD j.val false &&
              r₀.getD cell.2 false)).length := by
          simp only [List.length_map, List.length_zipIdx]; exact hkR
        rw [List.getD_eq_getElem _ _ hkR']
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          decide_eq_true (ne_of_lt hjk), Bool.true_and,
          ← List.getD_eq_getElem (A'.getD j.val []) false hkR]
      have hsum2 : ∀ (s : Finset (Fin lTail.length)) (f g : Fin lTail.length → ℕ),
          (∀ x ∈ s, (2 * f x) % 4 = (2 * g x) % 4) →
          (2 * ∑ x ∈ s, f x) % 4 = (2 * ∑ x ∈ s, g x) % 4 := by
        intro s f g hfg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, mul_add, Nat.add_mod,
              hfg a (Finset.mem_insert_self a s),
              ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx)), ← Nat.add_mod]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine hsum2 Finset.univ _ _ fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine hsum2 Finset.univ _ _ fun k _ => ?_
      rw [arrowCongr_finCongr_apply hLlen, arrowCongr_finCongr_apply hLlen]
      simp only [finCongr_apply, Fin.val_cast]
      by_cases hjk : j.val < k.val
      · rw [hAget j k hjk]
        cases σ₁ j <;> cases σ₁ k <;> cases r₀.getD j.val false <;>
          cases r₀.getD k.val false <;> cases (A'.getD j.val []).getD k.val false <;>
          simp [hjk]
      · simp [hjk]
    have hwOdd : z4Val w % 2 = 1 := by dsimp only [w]; cases l₀.2 <;> decide
    have hmul2 : ∀ x : ℕ, (z4Val w * (2 * x)) % 4 = (2 * x) % 4 := fun x => by
      have hlt := z4Val_lt w
      rcases (show z4Val w = 1 ∨ z4Val w = 3 by omega) with h | h <;> (rw [h]; omega)
    unfold quadExp
    have h1 : (z4Val c +
        (∑ i : Fin (updateLCase1 w r₀ lTail).length,
          if (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) i then
            z4Val (updateLCase1 w r₀ lTail)[i.val] else 0) +
        2 * ∑ j : Fin (updateLCase1 w r₀ lTail).length,
          ∑ k : Fin (updateLCase1 w r₀ lTail).length,
            if j.val < k.val ∧
              (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) j ∧
              (Equiv.arrowCongr (finCongr hLlen.symm) (Equiv.refl Bool) σ₁) k ∧
              ((updateACase1 r₀ A').getD j.val []).getD k.val false then 1 else 0) % 4 =
        (z4Val c +
          ((∑ k : Fin lTail.length, if σ₁ k then z4Val lTail[k.val] else 0) + z4Val w * T) +
          (2 * (∑ j : Fin lTail.length, ∑ k : Fin lTail.length,
              if j.val < k.val ∧ σ₁ j ∧ σ₁ k ∧ (A'.getD j.val []).getD k.val false
              then 1 else 0) +
            2 * (∑ j : Fin lTail.length, ∑ k : Fin lTail.length,
              if j.val < k.val ∧ (σ₁ j && r₀.getD j.val false) ∧
                (σ₁ k && r₀.getD k.val false) then 1 else 0))) % 4 := by
      rw [Nat.add_mod, Nat.add_mod (z4Val c), hlinU, hquadU, ← Nat.add_mod (z4Val c),
        ← Nat.add_mod]
    rw [h1]
    have h2 : (z4Val w * (T % 2)) % 4 =
        (z4Val w * T + 2 * ∑ j : Fin lTail.length, ∑ k : Fin lTail.length,
          if j.val < k.val ∧ (σ₁ j && r₀.getD j.val false) ∧
            (σ₁ k && r₀.getD k.val false) then 1 else 0) % 4 := by
      rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hTsq, mul_add, Nat.add_mod,
        hmul2, ← Nat.add_mod]
    rw [Nat.add_mod _ (z4Val w * (T % 2)), h2]
    omega
  rw [i_pow_eq_of_mod_four hexp_eq, pow_add]
  ring

private theorem gauss_even_factor {l₀ : Z4} (hl0f : l₀.1 = false) (T : ℕ) :
    1 + Complex.I ^ (z4Val l₀ + 2 * T) =
      if T % 2 = (if l₀.2 then 1 else 0) then 2 else 0 := by
  have hT2 : (z4Val l₀ + 2 * T) % 4 = (z4Val l₀ + 2 * (T % 2)) % 4 := by omega
  rw [i_pow_eq_of_mod_four hT2]
  rcases l₀ with ⟨l01, l02⟩
  dsimp only at hl0f; subst hl0f
  have hTm := Nat.mod_lt T (by decide : 0 < 2)
  cases l02 <;> rcases (show T % 2 = 0 ∨ T % 2 = 1 by omega) with h | h
  · simp [z4Val, h]; norm_num
  · simp [z4Val, h]
  · simp [z4Val, h]
  · simp [z4Val, h]; norm_num

private theorem gauss_case2_quad_bit (r0j r0k rpj rpk ajk : Bool) (vp : Z4) :
    (2 * (if (ajk ^^ ((vp.1 && r0j && r0k) ^^ ((r0j && rpk) ^^ (rpj && r0k)))) = true
      then 1 else 0)) % 4 =
    (2 * ((if ajk = true then 1 else 0) +
      z4Val vp * (if r0j = true ∧ r0k = true then 1 else 0) +
      (if r0j = true ∧ rpk = true then 1 else 0) +
      (if rpj = true ∧ r0k = true then 1 else 0))) % 4 := by
  rcases vp with ⟨v1, v2⟩
  cases r0j <;> cases r0k <;> cases rpj <;> cases rpk <;> cases ajk <;>
    cases v1 <;> cases v2 <;> decide

/-- Case 2b (even `l₀`, pivot `p < lTail.length`) value preservation for `gaussStep`. -/
private theorem gaussStep_spec_case2b {c l₀ : Z4} {lTail : List Z4} {A : List (List Bool)}
    (hV : ValidQuad (l₀ :: lTail) A) (hl0f : l₀.1 = false)
    (hp : (A.getD 0 []).tail.findIdx id < lTail.length) :
    let r₀ := (A.getD 0 []).tail
    let A' := A.tail.map List.tail
    let b₀ := l₀.2
    let p := r₀.findIdx id
    let vp := lTail.getD p (false, false)
    let r₀' := dropAt p r₀
    let rp := dropAt p (A'.getD p [])
    let l'' := dropAt p lTail
    let A'' := (dropAt p A').map (dropAt p)
    let c' := if b₀ then add4 c vp else c
    factorVal (true, false) *
        quadSum c' (updateLCase2 b₀ vp r₀' rp l'') (updateACase2 vp.1 r₀' rp A'') =
      quadSum c (l₀ :: lTail) A := by
  intro r₀ A' b₀ p vp r₀' rp l'' A'' c'
  change p < lTail.length at hp
  have hV' : ValidQuad lTail A' := validQuad_tail hV
  have hV'' : ValidQuad l'' A'' := validQuad_dropAt hp hV'
  have hL''len : l''.length = lTail.length - 1 := by rw [length_dropAt, ite_eq_left hp]
  have hUlen : (updateLCase2 b₀ vp r₀' rp l'').length = lTail.length - 1 := by
    simp [updateLCase2, hL''len]
  have hr₀_len : r₀.length = lTail.length := by
    have h0 := hV.2.1 0 (by simp)
    simp only [r₀, List.length_tail, h0, List.length_cons, Nat.add_sub_cancel]
  have hr₀_p : r₀.getD p false = true := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.findIdx_getElem (w := by rw [hr₀_len]; exact hp)
  rw [quadSum_cons_split hV]
  simp_rw [gauss_even_factor hl0f]
  rw [← Equiv.sum_comp (splitFinAt hp), Fintype.sum_prod_type_right]
  unfold quadSum
  rw [← Equiv.sum_comp (Equiv.arrowCongr (finCongr hUlen.symm) (Equiv.refl Bool)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ => ?_
  let U := ∑ k : Fin (lTail.length - 1), if σ₂ k ∧ r₀'.getD k.val false then 1 else 0
  let S := (if b₀ then 1 else 0) + U
  let xp : Bool := decide (S % 2 = 1)
  let emb : Fin (lTail.length - 1) ↪ Fin lTail.length :=
    ⟨fun k => ⟨skipP p k.val, skipP_lt_of_lt hp k.isLt⟩, fun a b h => by
      have := congrArg Fin.val h
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (skipP_strictMono p hlt) this
      · exact ne_of_gt (skipP_strictMono p hgt) this⟩
  let pF : Fin lTail.length := ⟨p, hp⟩
  have himg : Finset.univ.map emb = Finset.univ.erase pF := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩; exact fun h => skipP_ne p k.val (congrArg Fin.val h)
    · intro hne
      have hne' : i.val ≠ p := fun h => hne (Fin.ext h)
      by_cases hlt : i.val < p
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        dsimp only [emb]; exact Fin.ext (by simp [skipP, hlt])
      · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        dsimp only [emb]; exact Fin.ext (by simp [skipP, show ¬ (i.val - 1 < p) by omega]; omega)
  have hval_p : ∀ x : Bool, splitFinAt hp (x, σ₂) pF = x := fun x => by
    dsimp only [splitFinAt, pF]; simp
  have hval_k : ∀ (x : Bool) (k : Fin (lTail.length - 1)),
      splitFinAt hp (x, σ₂) (emb k) = σ₂ k := fun x k => by
    have := (splitFinAt hp).left_inv (x, σ₂)
    exact congrFun (congrArg Prod.snd this) k
  have hT_split : ∀ x : Bool,
      (∑ k : Fin lTail.length,
        if splitFinAt hp (x, σ₂) k ∧ r₀.getD k.val false then 1 else 0) =
      (if x then 1 else 0) + U := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF), ← himg, Finset.sum_map]
    congr 1
    · rw [hval_p x, hr₀_p]; simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hval_k x k]
      have hr : r₀.getD (skipP p k.val) false = r₀'.getD k.val false :=
        (getD_dropAt (by omega) (by omega) false).symm
      rw [show (emb k).val = skipP p k.val from rfl, hr]
  have hsurv : ∀ x : Bool,
      (((if x then 1 else 0) + U) % 2 = if b₀ then 1 else 0) ↔ x = xp := by
    intro x
    change (((if x then 1 else 0) + U) % 2 = if b₀ then 1 else 0) ↔
      x = decide (((if b₀ then 1 else 0) + U) % 2 = 1)
    cases x <;> cases b₀ <;> simp <;> omega
  have hsum_xp :
      (∑ x : Bool, Complex.I ^ (quadExp c lTail A' (splitFinAt hp (x, σ₂))) *
        if (∑ k : Fin lTail.length,
            if splitFinAt hp (x, σ₂) k ∧ r₀.getD k.val false then 1 else 0) % 2 =
            (if b₀ then 1 else 0) then (2 : ℂ) else 0) =
      2 * Complex.I ^ (quadExp c lTail A' (splitFinAt hp (xp, σ₂))) := by
    simp_rw [hT_split]
    rw [Finset.sum_eq_single xp]
    · simp [(hsurv xp).mpr rfl]; ring
    · intro y _ hne
      have hnf : ¬ (((if y then 1 else 0) + U) % 2 = if b₀ then 1 else 0) :=
        fun h => hne ((hsurv y).mp h)
      simp [hnf]
    · intro h; exact (h (Finset.mem_univ xp)).elim
  rw [hsum_xp]
  change factorVal (true, false) *
    Complex.I ^ (quadExp c' (updateLCase2 b₀ vp r₀' rp l'')
      (updateACase2 vp.1 r₀' rp A'')
      (Equiv.arrowCongr (finCongr hUlen.symm) (Equiv.refl Bool) σ₂)) = _
  simp only [factorVal]
  congr 1
  have hquad_split :
      quadExp c lTail A' (splitFinAt hp (xp, σ₂)) =
        quadExp c l'' A'' (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) +
        if xp then
          z4Val vp + 2 * (∑ k : Fin (lTail.length - 1),
            if σ₂ k ∧ rp.getD k.val false then 1 else 0)
        else 0 := by
    have hlin_sp :
        (∑ i : Fin lTail.length,
          if splitFinAt hp (xp, σ₂) i then z4Val lTail[i.val] else 0) =
        (if xp then z4Val vp else 0) +
        ∑ k : Fin l''.length,
          if (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) k then
            z4Val l''[k.val] else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF), ← himg, Finset.sum_map,
        ← Equiv.sum_comp (finCongr hL''len.symm)]
      congr 1
      · dsimp only [vp, pF]; rw [hval_p xp, List.getD_eq_getElem lTail _ hp]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk'' : k.val < l''.length := by rw [hL''len]; exact k.isLt
        have hl''k : l''[k.val]'hk'' =
            lTail[skipP p k.val]'(skipP_lt_of_lt hp k.isLt) :=
          getElem_dropAt hp hk''
        rw [hval_k xp k, arrowCongr_finCongr_apply hL''len]
        simp only [finCongr_apply, Fin.val_cast, hl''k]; rfl
    have hquad_sp :
        (∑ i : Fin lTail.length, ∑ j : Fin lTail.length,
          if i.val < j.val ∧ splitFinAt hp (xp, σ₂) i ∧ splitFinAt hp (xp, σ₂) j ∧
              (A'.getD i.val []).getD j.val false then 1 else 0) =
        (if xp then ∑ k : Fin (lTail.length - 1),
            if σ₂ k ∧ rp.getD k.val false then 1 else 0 else 0) +
        (∑ j : Fin l''.length, ∑ k : Fin l''.length,
          if j.val < k.val ∧
            (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) j ∧
            (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) k ∧
            (A''.getD j.val []).getD k.val false then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF), ← himg, Finset.sum_map]
      have hinner : ∀ a : Fin (lTail.length - 1),
          (∑ j : Fin lTail.length,
            if (emb a).val < j.val ∧ splitFinAt hp (xp, σ₂) (emb a) ∧
                splitFinAt hp (xp, σ₂) j ∧
                (A'.getD (emb a).val []).getD j.val false then 1 else 0) =
          (if (emb a).val < p ∧ σ₂ a ∧ xp ∧ (A'.getD (emb a).val []).getD p false
            then 1 else 0) +
          (∑ b : Fin (lTail.length - 1),
            if a.val < b.val ∧ σ₂ a ∧ σ₂ b ∧
                (A''.getD a.val []).getD b.val false then 1 else 0) := by
        intro a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF), ← himg, Finset.sum_map]
        congr 1
        · rw [hval_p xp, hval_k xp a]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have hlt_iff : (emb a).val < (emb b).val ↔ a.val < b.val :=
            skipP_lt_iff p a.val b.val
          have hA''get : (A''.getD a.val []).getD b.val false =
              (A'.getD (skipP p a.val) []).getD (skipP p b.val) false := by
            have haM : a.val < A''.length := by simp [A'', length_dropAt, hV'.1, hp]
            have haD : a.val < (dropAt p A').length := by
              rw [length_dropAt, ite_eq_left (by rw [hV'.1]; exact hp), hV'.1]; exact a.isLt
            have hrow : A''.getD a.val [] = dropAt p (A'.getD (skipP p a.val) []) := by
              rw [List.getD_eq_getElem _ _ haM]
              simp only [A'', List.getElem_map]
              rw [getElem_dropAt (by rw [hV'.1]; exact hp) haD,
                List.getD_eq_getElem _ _ (by rw [hV'.1]; exact skipP_lt_of_lt hp a.isLt)]
            rw [hrow]
            exact getD_dropAt (by rw [hV'.2.1 _ (skipP_lt_of_lt hp a.isLt)]; exact hp)
              (by rw [hV'.2.1 _ (skipP_lt_of_lt hp a.isLt)]; exact b.isLt) false
          rw [hval_k xp a, hval_k xp b, hA''get]
          exact if_congr (and_congr hlt_iff Iff.rfl) rfl rfl
      simp_rw [hinner, Finset.sum_add_distrib]
      rw [← add_assoc]
      congr 1
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF), ← himg, Finset.sum_map]
        simp only [pF, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
        rw [← Finset.sum_add_distrib]
        cases xp
        · rw [ite_eq_right (by decide)]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hval_p false]; simp
        · simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hval_p true, hval_k true k]
          have hrpk : rp.getD k.val false = (A'.getD p []).getD (skipP p k.val) false :=
            getD_dropAt (by rw [hV'.2.1 p hp]; exact hp)
              (by rw [hV'.2.1 p hp]; exact k.isLt) false
          have hsym_k : (A'.getD (skipP p k.val) []).getD p false =
              (A'.getD p []).getD (skipP p k.val) false :=
            hV'.2.2.1 _ (skipP_lt_of_lt hp k.isLt) p hp
          rw [hrpk]
          have hemb_k : (emb k).val = skipP p k.val := rfl
          rw [hemb_k]
          by_cases hlt : k.val < p
          · have h1 : ¬ (p < skipP p k.val) := by simp [skipP, hlt]; omega
            have h2 : skipP p k.val < p := by simp [skipP, hlt]
            rw [hsym_k]; simp [h1, h2]
          · have h1 : p < skipP p k.val := by simp [skipP, hlt]; omega
            have h2 : ¬ (skipP p k.val < p) := by simp [skipP, hlt]; omega
            simp [h1, h2]
      · rw [← Equiv.sum_comp (finCongr hL''len.symm)]
        simp_rw [← Equiv.sum_comp (finCongr hL''len.symm), arrowCongr_finCongr_apply hL''len]
        rfl
    unfold quadExp
    rw [hlin_sp, hquad_sp]
    cases xp
    · simp
    · simp; omega
  apply i_pow_eq_of_mod_four
  rw [hquad_split]
  have hxp_val : (if xp then 1 else 0) = S % 2 := by
    have hSm := Nat.mod_lt S (by decide : 0 < 2)
    rcases (show S % 2 = 0 ∨ S % 2 = 1 by omega) with h | h <;> simp [xp, h]
  have hU_sq := sum_ind_sq (fun k : Fin (lTail.length - 1) => σ₂ k && r₀'.getD k.val false)
  have hUeq : (∑ k : Fin (lTail.length - 1),
      if (σ₂ k && r₀'.getD k.val false) = true then 1 else 0) = U :=
    Finset.sum_congr rfl fun k _ => by cases σ₂ k <;> cases r₀'.getD k.val false <;> rfl
  rw [hUeq] at hU_sq
  let Qr₀ := ∑ j : Fin (lTail.length - 1), ∑ k : Fin (lTail.length - 1),
    if j.val < k.val ∧ (σ₂ j && r₀'.getD j.val false) ∧ (σ₂ k && r₀'.getD k.val false)
    then 1 else 0
  have hS_sq : S * S =
      (if b₀ then 1 else 0) + (1 + 2 * if b₀ then 1 else 0) * U + 2 * Qr₀ := by
    have h1 : S * S = (if b₀ then 1 else 0) * (if b₀ then 1 else 0) +
        2 * (if b₀ then 1 else 0) * U + U * U := by dsimp only [S]; ring
    rw [h1, hU_sq]
    cases b₀ <;> simp [Qr₀]; ring
  let Rp := ∑ k : Fin (lTail.length - 1), if σ₂ k ∧ rp.getD k.val false then 1 else 0
  have hURp : U * Rp =
      (∑ k : Fin (lTail.length - 1),
        if σ₂ k ∧ r₀'.getD k.val false ∧ rp.getD k.val false then 1 else 0) +
      (∑ j : Fin (lTail.length - 1), ∑ k : Fin (lTail.length - 1),
        if j.val < k.val ∧ σ₂ j ∧ σ₂ k ∧ r₀'.getD j.val false ∧ rp.getD k.val false
        then 1 else 0) +
      (∑ j : Fin (lTail.length - 1), ∑ k : Fin (lTail.length - 1),
        if j.val < k.val ∧ σ₂ j ∧ σ₂ k ∧ rp.getD j.val false ∧ r₀'.getD k.val false
        then 1 else 0) := by
    let f1 (j : Fin (lTail.length - 1)) : ℕ := if σ₂ j ∧ r₀'.getD j.val false then 1 else 0
    let f2 (k : Fin (lTail.length - 1)) : ℕ := if σ₂ k ∧ rp.getD k.val false then 1 else 0
    change (∑ j, f1 j) * (∑ k, f2 k) = _
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsp : ∀ j k : Fin (lTail.length - 1),
        f1 j * f2 k = (if j = k then f1 j * f2 k else 0) +
          (if j.val < k.val then f1 j * f2 k else 0) +
          (if k.val < j.val then f1 j * f2 k else 0) := by
      intro j k
      by_cases hjk : j = k
      · subst hjk; simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · simp [hjk, hlt, Nat.not_lt.mpr (le_of_lt hlt)]
        · simp [hjk, hgt, Nat.not_lt.mpr (le_of_lt hgt)]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hsp j k]
    simp only [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, f1, f2]
          cases σ₂ j <;> cases r₀'.getD j.val false <;> cases rp.getD j.val false <;> decide
        · intro k _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        dsimp only [f1, f2]
        by_cases h : j.val < k.val <;> cases hj : σ₂ j <;> cases hk : σ₂ k <;>
          cases h1 : r₀'.getD j.val false <;> cases h2 : rp.getD k.val false <;> simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f1, f2]
      by_cases h : j.val < k.val <;> cases hj : σ₂ j <;> cases hk : σ₂ k <;>
        cases h1 : rp.getD j.val false <;> cases h2 : r₀'.getD k.val false <;> simp [h]
  have hsumMod : ∀ (s : Finset (Fin (lTail.length - 1)))
      (f g : Fin (lTail.length - 1) → ℕ),
      (∀ k ∈ s, f k % 4 = g k % 4) → (∑ k ∈ s, f k) % 4 = (∑ k ∈ s, g k) % 4 := by
    intro s f g hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
          hfg a (Finset.mem_insert_self a s),
          ih (fun k hk => hfg k (Finset.mem_insert_of_mem hk)), ← Nat.add_mod]
  have hsum2 : ∀ (s : Finset (Fin (lTail.length - 1)))
      (f g : Fin (lTail.length - 1) → ℕ),
      (∀ k ∈ s, (2 * f k) % 4 = (2 * g k) % 4) →
      (2 * ∑ k ∈ s, f k) % 4 = (2 * ∑ k ∈ s, g k) % 4 := by
    intro s f g hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, mul_add, Nat.add_mod,
          hfg a (Finset.mem_insert_self a s),
          ih (fun k hk => hfg k (Finset.mem_insert_of_mem hk)), ← Nat.add_mod]
  have hc_mod : z4Val c' % 4 = (z4Val c + if b₀ then z4Val vp else 0) % 4 := by
    dsimp only [c']; cases b₀ <;> simp [z4Val_add4]
  have hlin_mod :
      (∑ k : Fin (updateLCase2 b₀ vp r₀' rp l'').length,
        if (Equiv.arrowCongr (finCongr hUlen.symm) (Equiv.refl Bool) σ₂) k then
          z4Val (updateLCase2 b₀ vp r₀' rp l'')[k.val] else 0) % 4 =
      ((∑ k : Fin l''.length,
          if (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) k then
            z4Val l''[k.val] else 0) +
        z4Val vp * (1 + 2 * if b₀ then 1 else 0) * U +
        2 * (if b₀ then Rp else 0) +
        2 * ∑ k : Fin (lTail.length - 1),
          if σ₂ k ∧ r₀'.getD k.val false ∧ rp.getD k.val false then 1 else 0) % 4 := by
    rw [← Equiv.sum_comp (finCongr hUlen.symm), ← Equiv.sum_comp (finCongr hL''len.symm)]
    have hterm : ∀ k : Fin (lTail.length - 1),
        (if σ₂ k then z4Val ((updateLCase2 b₀ vp r₀' rp l'')[k.val]'(by omega)) else 0) % 4 =
        ((if σ₂ k then z4Val (l''[k.val]'(by omega)) else 0) +
          z4Val vp * (1 + 2 * if b₀ then 1 else 0) *
            (if σ₂ k ∧ r₀'.getD k.val false then 1 else 0) +
          2 * (if b₀ then (if σ₂ k ∧ rp.getD k.val false then 1 else 0) else 0) +
          2 * (if σ₂ k ∧ r₀'.getD k.val false ∧ rp.getD k.val false then 1 else 0)) % 4 := by
      intro k
      have hu : (updateLCase2 b₀ vp r₀' rp l'')[k.val]'(by omega) =
          add4 (if r₀'.getD k.val false then
              add4 (l''[k.val]'(by omega)) (mul4 vp (true, b₀))
            else l''[k.val]'(by omega))
            (false, (b₀ && rp.getD k.val false) ^^
              (r₀'.getD k.val false && rp.getD k.val false)) := by
        simp [updateLCase2]
      rw [hu]
      cases σ₂ k
      · simp
      · cases b₀ <;> cases r₀'.getD k.val false <;> cases rp.getD k.val false <;>
          cases l''[k.val]'(by omega) with
          | mk a1 a2 => cases vp with
            | mk v1 v2 => cases a1 <;> cases a2 <;> cases v1 <;> cases v2 <;> decide
    have h1 := hsumMod Finset.univ _ _ (fun k _ => hterm k)
    have hRp : (if b₀ then Rp else 0) =
        ∑ k : Fin (lTail.length - 1),
          if b₀ then (if σ₂ k ∧ rp.getD k.val false then 1 else 0) else 0 := by
      cases b₀ <;> simp [Rp]
    have hlhs : (∑ k : Fin (lTail.length - 1),
        if (Equiv.arrowCongr (finCongr hUlen.symm) (Equiv.refl Bool) σ₂) (finCongr hUlen.symm k)
        then z4Val (updateLCase2 b₀ vp r₀' rp l'')[(finCongr hUlen.symm k).val] else 0) =
        ∑ k : Fin (lTail.length - 1),
          if σ₂ k then z4Val ((updateLCase2 b₀ vp r₀' rp l'')[k.val]'(by omega)) else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [arrowCongr_finCongr_apply hUlen]; rfl
    have hrhs1 : (∑ k : Fin (lTail.length - 1),
        if (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) (finCongr hL''len.symm k)
        then z4Val l''[(finCongr hL''len.symm k).val] else 0) =
        ∑ k : Fin (lTail.length - 1),
          if σ₂ k then z4Val (l''[k.val]'(by omega)) else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [arrowCongr_finCongr_apply hL''len]; rfl
    rw [hlhs, hrhs1, hRp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact h1
  have hquad_mod :
      (2 * ∑ j : Fin (updateLCase2 b₀ vp r₀' rp l'').length,
        ∑ k : Fin (updateLCase2 b₀ vp r₀' rp l'').length,
          if j.val < k.val ∧
            (Equiv.arrowCongr (finCongr hUlen.symm) (Equiv.refl Bool) σ₂) j ∧
            (Equiv.arrowCongr (finCongr hUlen.symm) (Equiv.refl Bool) σ₂) k ∧
            ((updateACase2 vp.1 r₀' rp A'').getD j.val []).getD k.val false
          then 1 else 0) % 4 =
      (2 * (∑ j : Fin l''.length, ∑ k : Fin l''.length,
          if j.val < k.val ∧
            (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) j ∧
            (Equiv.arrowCongr (finCongr hL''len.symm) (Equiv.refl Bool) σ₂) k ∧
            (A''.getD j.val []).getD k.val false then 1 else 0) +
        2 * (z4Val vp * Qr₀) +
        2 * (∑ j : Fin (lTail.length - 1), ∑ k : Fin (lTail.length - 1),
          if j.val < k.val ∧ σ₂ j ∧ σ₂ k ∧ r₀'.getD j.val false ∧ rp.getD k.val false
          then 1 else 0) +
        2 * (∑ j : Fin (lTail.length - 1), ∑ k : Fin (lTail.length - 1),
          if j.val < k.val ∧ σ₂ j ∧ σ₂ k ∧ rp.getD j.val false ∧ r₀'.getD k.val false
          then 1 else 0)) % 4 := by
    rw [← Equiv.sum_comp (finCongr hUlen.symm), ← Equiv.sum_comp (finCongr hL''len.symm)]
    simp_rw [← Equiv.sum_comp (finCongr hUlen.symm), ← Equiv.sum_comp (finCongr hL''len.symm)]
    have hAget : ∀ j k : Fin (lTail.length - 1), j.val < k.val →
        ((updateACase2 vp.1 r₀' rp A'').getD j.val []).getD k.val false =
          ((A''.getD j.val []).getD k.val false ^^
            ((vp.1 && r₀'.getD j.val false && r₀'.getD k.val false) ^^
              ((r₀'.getD j.val false && rp.getD k.val false) ^^
                (rp.getD j.val false && r₀'.getD k.val false)))) := by
      intro j k hjk
      have hjA : j.val < (updateACase2 vp.1 r₀' rp A'').length := by
        simp [updateACase2, hV''.1, hL''len, j.isLt]
      have hj' : j.val < A''.length := by rw [hV''.1, hL''len]; exact j.isLt
      have hkR : k.val < (A''.getD j.val []).length := by
        rw [hV''.2.1 j.val (by omega), hL''len]; exact k.isLt
      rw [List.getD_eq_getElem _ _ hjA]
      simp only [updateACase2, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      rw [← List.getD_eq_getElem A'' [] hj']
      have hkR' : k.val < ((A''.getD j.val []).zipIdx.map fun cell =>
          cell.1 ^^ (decide (j.val ≠ cell.2) &&
            ((vp.1 && r₀'.getD j.val false && r₀'.getD cell.2 false) ^^
              ((r₀'.getD j.val false && rp.getD cell.2 false) ^^
                (rp.getD j.val false && r₀'.getD cell.2 false))))).length := by
        simp only [List.length_map, List.length_zipIdx]; exact hkR
      rw [List.getD_eq_getElem _ _ hkR']
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        decide_eq_true (ne_of_lt hjk), Bool.true_and,
        ← List.getD_eq_getElem (A''.getD j.val []) false hkR]
    have hmulQ : z4Val vp * Qr₀ =
        ∑ j : Fin (lTail.length - 1), ∑ k : Fin (lTail.length - 1),
          z4Val vp * (if j.val < k.val ∧ (σ₂ j && r₀'.getD j.val false) ∧
            (σ₂ k && r₀'.getD k.val false) then 1 else 0) := by
      dsimp only [Qr₀]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [hmulQ, ← mul_add, ← mul_add, ← mul_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine hsum2 Finset.univ _ _ fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine hsum2 Finset.univ _ _ fun k _ => ?_
    rw [arrowCongr_finCongr_apply hUlen, arrowCongr_finCongr_apply hUlen,
      arrowCongr_finCongr_apply hL''len, arrowCongr_finCongr_apply hL''len]
    simp only [finCongr_apply, Fin.val_cast]
    by_cases hjk : j.val < k.val
    · rw [hAget j k hjk]
      cases hσj : σ₂ j
      · simp [hjk]
      · cases hσk : σ₂ k
        · simp [hjk]
        · simp only [hjk, true_and, Bool.true_and]
          exact gauss_case2_quad_bit (r₀'.getD j.val false) (r₀'.getD k.val false)
            (rp.getD j.val false) (rp.getD k.val false) ((A''.getD j.val []).getD k.val false) vp
    · simp [hjk]
  have hxp_sub : (if xp then z4Val vp + 2 * Rp else 0) % 4 =
      (z4Val vp * (S * S) + 2 * S * Rp) % 4 := by
    have h1 : (if xp then z4Val vp + 2 * Rp else 0) =
        z4Val vp * (if xp then 1 else 0) + 2 * (if xp then 1 else 0) * Rp := by
      cases xp <;> simp
    rw [h1, hxp_val]
    have hsq : S % 2 = (S * S) % 4 := (nat_sq_mod_four S).symm
    have h2s : (2 * (S % 2) * Rp) % 4 = (2 * S * Rp) % 4 := by
      have : (2 * (S % 2)) % 4 = (2 * S) % 4 := by omega
      rw [Nat.mul_mod (2 * (S % 2)), this, ← Nat.mul_mod]
    rw [Nat.add_mod, h2s, Nat.mul_mod (z4Val vp), hsq, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hS_Rp : 2 * S * Rp = 2 * (if b₀ then Rp else 0) + 2 * (U * Rp) := by
    dsimp only [S]; cases b₀ <;> simp <;> ring
  unfold quadExp
  rw [Nat.add_mod, Nat.add_mod (z4Val c'), hc_mod, hlin_mod, hquad_mod,
    ← Nat.add_mod (z4Val c + if b₀ then z4Val vp else 0), ← Nat.add_mod]
  rw [Nat.add_mod _ (if xp then z4Val vp + 2 * Rp else 0), hxp_sub, hS_sq, hS_Rp, hURp,
    ← Nat.add_mod]
  congr 1
  cases b₀ <;> simp <;> ring

/-- Soundness of one elimination step: `gaussStep` preserves `ValidQuad`, preserves `gaussStateVal`,
and decreases `l.length` whenever `¬ killed ∧ l ≠ []`. -/
private theorem gaussStep_spec (st : GaussState) (hV : ValidQuad st.2.2.1 st.2.2.2.1) :
    ValidQuad (gaussStep st).2.2.1 (gaussStep st).2.2.2.1 ∧
      gaussStateVal (gaussStep st) = gaussStateVal st ∧
      ((gaussStep st).1 = true ∨ (gaussStep st).2.2.1 = [] ∨
        (gaussStep st).2.2.1.length < st.2.2.1.length) := by
  rcases st with ⟨killed, c, l, A, facs⟩
  by_cases hk : killed = true
  · subst hk; exact ⟨hV, rfl, Or.inl rfl⟩
  have hkf : killed = false := Bool.eq_false_iff.mpr hk
  subst hkf
  cases l with
  | nil => exact ⟨hV, rfl, Or.inr (Or.inl rfl)⟩
  | cons l₀ lTail =>
      let r₀ := (A.getD 0 []).tail
      let A' := A.tail.map List.tail
      have hV' : ValidQuad lTail A' := validQuad_tail hV
      by_cases hodd : l₀.1 = true
      · let w : Z4 := (true, !l₀.2); let fac : Z4 := if l₀.2 then (true, true) else (false, true)
        rw [gaussStep_cons_odd hodd]
        refine ⟨validQuad_updateCase1 w hV', ?_, Or.inr (Or.inr (by simp))⟩
        simp only [gaussStateVal, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons,
          mul_assoc]
        rw [mul_left_comm (factorVal fac)]
        exact congrArg (_ * ·) (gaussStep_spec_case1 hV hodd)
      · have hl0f : l₀.1 = false := Bool.eq_false_iff.mpr hodd
        let b₀ := l₀.2; let p := r₀.findIdx id
        by_cases hp : p < lTail.length
        · let vp := lTail.getD p (false, false); let r₀' := dropAt p r₀
          let rp := dropAt p (A'.getD p []); let l'' := dropAt p lTail
          let A'' := (dropAt p A').map (dropAt p); let c' := if b₀ then add4 c vp else c
          rw [gaussStep_cons_even hl0f]
          dsimp only; rw [ite_eq_left hp]
          refine ⟨validQuad_updateCase2 b₀ vp r₀' rp (validQuad_dropAt hp hV'), ?_,
            Or.inr (Or.inr (by
              rw [List.length_cons, updateLCase2_length, length_dropAt, ite_eq_left hp]; omega))⟩
          simp only [gaussStateVal, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons,
            mul_assoc]
          rw [mul_left_comm (factorVal (true, false))]
          exact congrArg (_ * ·) (gaussStep_spec_case2b hV hl0f hp)
        · have hr₀_len : r₀.length = lTail.length := by
            have h0 := hV.2.1 0 (by simp)
            simp only [r₀, List.length_tail, h0, List.length_cons, Nat.add_sub_cancel]
          have hr₀_false : ∀ k : Fin lTail.length, r₀.getD k.val false = false := fun k => by
            have hnf := List.not_of_lt_findIdx (by omega : k.val < p)
            rw [List.getD_eq_getElem _ _ (by omega)]; simpa [p] using hnf
          have hT0 : ∀ σ₁ : Fin lTail.length → Bool,
              (∑ k : Fin lTail.length, if σ₁ k ∧ r₀.getD k.val false then 1 else 0) = 0 := fun σ₁ =>
            Finset.sum_eq_zero fun k _ => by rw [hr₀_false k]; simp
          by_cases hb₀ : b₀ = true
          · rw [gaussStep_cons_even hl0f]; dsimp only; rw [ite_eq_right hp, ite_eq_left hb₀]
            refine ⟨⟨rfl, by simp, by simp, by simp⟩, ?_, Or.inl rfl⟩
            simp only [gaussStateVal, ↓reduceIte, Bool.false_eq_true]
            rw [quadSum_cons_split hV]; symm; rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun σ₁ _ => ?_
            dsimp only [b₀] at hb₀; rw [hT0 σ₁, gauss_even_factor hl0f 0, hb₀]; simp
          · have hb₀f : b₀ = false := Bool.eq_false_iff.mpr hb₀
            rw [gaussStep_cons_even hl0f]; dsimp only; rw [ite_eq_right hp, ite_eq_right hb₀]
            refine ⟨hV', ?_, Or.inr (Or.inr (by simp))⟩
            simp only [gaussStateVal, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.prod_cons, mul_assoc, factorVal]
            rw [mul_left_comm (2 : ℂ)]; congr 1
            rw [quadSum_cons_split hV, quadSum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ₁ _ => ?_
            dsimp only [b₀] at hb₀f; rw [hT0 σ₁, gauss_even_factor hl0f 0, hb₀f]
            simp only [List.map_tail, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]; ring

/-- Run `l.length` steps of `gaussStep`, guaranteed to terminate with `killed = true` or
`l = []`. -/
@[expose] def gaussElim (c : Z4) (l : List Z4) (A : List (List Bool)) : GaussState :=
  gaussStep^[l.length] (false, (c, (l, (A, []))))

theorem gaussElim_eq (c : Z4) (l : List Z4) (A : List (List Bool)) :
    gaussElim c l A = gaussStep^[l.length] (false, (c, (l, (A, [])))) := rfl

/-- Exact evaluation theorem for `gaussElim`: produces a Boolean flag and factor list whose
product in `gaussConsts` equals `quadSum c l A`. -/
theorem gaussElim_spec {c : Z4} {l : List Z4} {A : List (List Bool)} (hV : ValidQuad l A) :
    let st := gaussElim c l A
    quadSum c l A =
      if !st.1 then
        (st.2.2.2.2.map factorIdx ++ List.replicate (z4Val st.2.1) 4).foldl
          (fun acc i => acc * gaussConsts.getD i 0) 1
      else 0 := by
  have hiter : ∀ k,
      let st := gaussStep^[k] (false, (c, (l, (A, []))))
      ValidQuad st.2.2.1 st.2.2.2.1 ∧
        gaussStateVal st = quadSum c l A ∧
        (st.1 = true ∨ st.2.2.1 = [] ∨ st.2.2.1.length + k ≤ l.length) := by
    intro k
    induction k with
    | zero => exact ⟨hV, by simp [gaussStateVal], Or.inr (Or.inr (by simp))⟩
    | succ k ih =>
        obtain ⟨hVk, hvalk, hlenk⟩ := ih
        rw [Function.iterate_succ_apply']
        obtain ⟨hV', hval', hdec⟩ := gaussStep_spec _ hVk
        refine ⟨hV', hval'.trans hvalk, ?_⟩
        set s := gaussStep^[k] (false, (c, (l, (A, []))))
        rcases hlenk with hk | hk | hk
        · left; cases hst : s with | mk b rest =>
            rw [hst] at hk; dsimp only at hk; subst hk; exact rfl
        · right; left; rcases hst : s with ⟨b, c', l', A', f'⟩
          rw [hst] at hk; dsimp only at hk; subst hk; cases b <;> rfl
        · rcases hdec with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by omega))
  obtain ⟨_, hval, hdone⟩ := hiter l.length
  dsimp only [gaussElim]
  set st := gaussStep^[l.length] (false, (c, (l, (A, []))))
  have hfold_prod : ∀ (cs : List ℂ) (idxs : List ℕ) (init : ℂ),
      idxs.foldl (fun acc i => acc * cs.getD i 0) init =
        init * (idxs.map fun i => cs.getD i 0).prod := by
    intro cs idxs; induction idxs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  cases hst1 : st.1
  · have hlen0 : st.2.2.1.length = 0 := by
      rcases hdone with h | h | h
      · exact absurd (hst1.symm.trans h) (by decide)
      · simp [h]
      · omega
    have hq0 : quadSum st.2.1 st.2.2.1 st.2.2.2.1 = Complex.I ^ (z4Val st.2.1) := by
      unfold quadSum quadExp
      have hno : ∀ i : Fin st.2.2.1.length, False := fun i => Nat.not_lt_zero i.val (hlen0 ▸ i.isLt)
      let σ0 : Fin st.2.2.1.length → Bool := fun i => (hno i).elim
      rw [Finset.sum_eq_single σ0]
      · have hs1 : (∑ i : Fin st.2.2.1.length, if σ0 i then z4Val st.2.2.1[i.val] else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => (hno i).elim
        have hs2 : (∑ i : Fin st.2.2.1.length, ∑ j : Fin st.2.2.1.length,
            if i.val < j.val ∧ σ0 i ∧ σ0 j ∧ (st.2.2.2.1.getD i.val []).getD j.val false
            then 1 else 0) = 0 := Finset.sum_eq_zero fun i _ => (hno i).elim
        rw [hs1, hs2]; simp
      · intro σ _ hne; exact (hne (funext fun i => (hno i).elim)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hval, gaussStateVal, hst1]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hq0, hfold_prod, one_mul,
      List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate]
    rw [show (st.2.2.2.2.map ((fun i => gaussConsts.getD i 0) ∘ factorIdx)) =
        st.2.2.2.2.map factorVal from List.map_congr_left fun z _ => gaussConsts_getD_factorIdx z]
    rfl
  · rw [← hval, gaussStateVal, hst1]; simp

end Papers.arxiv_1001_0464
