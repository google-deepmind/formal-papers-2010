module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Wun-Tat Chan, Francis Y. L. Chin,
   Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang, "Deterministic Online Call Control in
   Cellular Networks and Triangle-Free Cellular Networks", arXiv:1009.2322,
   https://arxiv.org/abs/1009.2322. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2322.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Algorithm CACO2 and 9/4-Competitiveness in Triangle-Free Cellular Networks

Formalization of Algorithm **CACO2** and its `9/4`-competitiveness theorem in Section 3 of
*Deterministic Online Call Control in Cellular Networks and Triangle-Free Cellular Networks*
(`arXiv:1009.2322`, `main.tex:531-858`).

## Main definitions

- `caco2Offset`, `caco2Cap`, `caco2NthFreq`, `caco2Step`, `caco2Alg`: Algorithm **CACO2**
  (`main.tex:576-634`), partitioning frequencies into three equal sets `F_R, F_G, F_B` of size
  `⌊ω / 3⌋` and assigning primary/secondary frequencies in bottom-to-top or top-to-bottom order
  according to each cell's local `NeighborConfig`.
- `caco2Beta`, `caco2Transfer`, `caco2Charge`: charging transfer `H_{ij}` and amortized charge
  `B_i` (`main.tex:651-730`).

## Main results

- `caco2_sum_charge_le`: `∑_i B_i ≤ ∑_i A_i` (`main.tex:731-744`).
- `caco2_charge_ge`: pointwise amortized lower bound `β * O_i ≤ B_i` for every cell
  (`main.tex:746-855`).
- `caco2_competitive_general`, `caco2_competitive_mul_three`, `caco2_asymptoticCompetitiveRatio_le`,
  `caco2_asymptoticCompetitiveRatio_le_general`: Theorem 7 (`main.tex:636-858`) — CACO2 has
  competitive ratio at most `9/4` (exact when `3 ∣ ω`, and `3ω / (4 ⌊ω / 3⌋)` in general).
-/

public section

namespace Papers.arxiv_1009_2322

open scoped BigOperators ENNReal

section CACO2Definition

/-- Starting index of frequency pool `F_c` of size `k` inside `Fin ω`:
`F_R = [0, k)`, `F_G = [k, 2k)`, `F_B = [2k, 3k)` (`main.tex:579-582`). -/
def caco2Offset (k : ℕ) : CellColor → ℕ
  | .R => 0
  | .G => k
  | .B => 2 * k

/-- Distinct colors have disjoint frequency intervals of length `k`. -/
theorem caco2Offset_add_ne {k : ℕ} {c₁ c₂ : CellColor} (hc : c₁ ≠ c₂) {a b : ℕ}
    (ha : a < k) (hb : b < k) :
    caco2Offset k c₁ + a ≠ caco2Offset k c₂ + b := by
  cases c₁ <;> cases c₂ <;> simp_all [caco2Offset] <;> omega

/-- Every index within a color pool of size `ω / 3` is strictly less than `ω`. -/
theorem caco2Offset_add_lt {ω : ℕ} (c : CellColor) {r : ℕ} (hr : r < ω / 3) :
    caco2Offset (ω / 3) c + r < ω := by
  cases c <;> simp only [caco2Offset] <;> omega

/-- Maximum number of frequencies CACO2 can ever assign at cell `v`:
`ω` if `v` is isolated, and `2 * (ω / 3)` otherwise. -/
noncomputable def caco2Cap (S : Set (ℤ × ℤ)) (ω : ℕ) (v : S) : ℕ :=
  match neighborConfig S v with
  | .isolated => ω
  | _ => 2 * (ω / 3)

/-- An isolated cell has CACO2 capacity `ω`. -/
theorem caco2Cap_of_isolated {S : Set (ℤ × ℤ)} {ω : ℕ} {v : S}
    (h : neighborConfig S v = .isolated) : caco2Cap S ω v = ω := by
  unfold caco2Cap; rw [h]

/-- Every non-isolated cell has CACO2 capacity `2 * (ω / 3)`. -/
theorem caco2Cap_of_ne_isolated {S : Set (ℤ × ℤ)} {ω : ℕ} {v : S}
    (h : neighborConfig S v ≠ .isolated) : caco2Cap S ω v = 2 * (ω / 3) := by
  unfold caco2Cap
  cases hcfg : neighborConfig S v with
  | isolated => exact absurd hcfg h
  | structureANext => rfl
  | structureAPrev => rfl
  | structureB => rfl

/-- The `j`-th candidate frequency (`0`-indexed) that Algorithm **CACO2** attempts to assign at
cell `v` (`main.tex:599-634`):
- Case 1 (`isolated`): `0, 1, ..., ω - 1` bottom-to-top.
- Case 2 (`structureANext`, neighbors of color `X.next`, third color `X.prev`):
  `F_X` bottom-to-top, then `F_{X.prev}` bottom-to-top.
- Case 2 (`structureAPrev`, neighbors of color `X.prev`, third color `X.next`):
  `F_X` bottom-to-top, then `F_{X.next}` top-to-bottom.
- Case 3 (`structureB`, neighbors of colors `X.next` and `X.prev`):
  `F_X` bottom-to-top, then `F_{X.next}` top-to-bottom. -/
noncomputable def caco2NthFreq (S : Set (ℤ × ℤ)) (ω : ℕ) (v : S) (j : ℕ) : Option (Fin ω) :=
  let k := ω / 3
  let X := triColor v.1
  match neighborConfig S v with
  | .isolated =>
    if h : j < ω then some ⟨j, h⟩ else none
  | .structureANext =>
    if h1 : j < k then
      some ⟨caco2Offset k X + j, caco2Offset_add_lt X h1⟩
    else if h2 : j < 2 * k then
      some ⟨caco2Offset k X.prev + (j - k), caco2Offset_add_lt X.prev (by omega)⟩
    else
      none
  | .structureAPrev =>
    if h1 : j < k then
      some ⟨caco2Offset k X + j, caco2Offset_add_lt X h1⟩
    else if h2 : j < 2 * k then
      some ⟨caco2Offset k X.next + (k - 1 - (j - k)), caco2Offset_add_lt X.next (by omega)⟩
    else
      none
  | .structureB =>
    if h1 : j < k then
      some ⟨caco2Offset k X + j, caco2Offset_add_lt X h1⟩
    else if h2 : j < 2 * k then
      some ⟨caco2Offset k X.next + (k - 1 - (j - k)), caco2Offset_add_lt X.next (by omega)⟩
    else
      none

/-- `caco2NthFreq S ω v j` returns `some _` iff `j < caco2Cap S ω v`. -/
theorem caco2NthFreq_isSome_iff (S : Set (ℤ × ℤ)) (ω : ℕ) (v : S) (j : ℕ) :
    (caco2NthFreq S ω v j).isSome ↔ j < caco2Cap S ω v := by
  unfold caco2NthFreq caco2Cap
  cases neighborConfig S v <;> dsimp only
  · by_cases h : j < ω <;> simp [h]
  · by_cases h1 : j < ω / 3
    · have h2 : j < 2 * (ω / 3) := by omega
      simp [h1, h2]
    · by_cases h2 : j < 2 * (ω / 3) <;> simp [h1, h2]
  · by_cases h1 : j < ω / 3
    · have h2 : j < 2 * (ω / 3) := by omega
      simp [h1, h2]
    · by_cases h2 : j < 2 * (ω / 3) <;> simp [h1, h2]
  · by_cases h1 : j < ω / 3
    · have h2 : j < 2 * (ω / 3) := by omega
      simp [h1, h2]
    · by_cases h2 : j < 2 * (ω / 3) <;> simp [h1, h2]

/-- `caco2NthFreq S ω v` is injective on valid indices `j < caco2Cap S ω v`. -/
theorem caco2NthFreq_inj (S : Set (ℤ × ℤ)) (ω : ℕ) (v : S) {j₁ j₂ : ℕ} {f : Fin ω}
    (h₁ : caco2NthFreq S ω v j₁ = some f) (h₂ : caco2NthFreq S ω v j₂ = some f) :
    j₁ = j₂ := by
  unfold caco2NthFreq at h₁ h₂
  cases hcfg : neighborConfig S v <;> rw [hcfg] at h₁ h₂ <;> dsimp only at h₁ h₂
  · split_ifs at h₁ with ha
    split_ifs at h₂ with hb
    exact congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
  · split_ifs at h₁ with ha1 ha2 <;> split_ifs at h₂ with hb1 hb2
    · have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval; omega
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval
      exact caco2Offset_add_ne (CellColor.prev_ne (triColor v.1)).symm ha1 (by omega) hval
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval
      exact caco2Offset_add_ne (CellColor.prev_ne (triColor v.1)) (by omega) hb1 hval
    · have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval; omega
  · split_ifs at h₁ with ha1 ha2 <;> split_ifs at h₂ with hb1 hb2
    · have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval; omega
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval
      exact caco2Offset_add_ne (CellColor.next_ne (triColor v.1)).symm ha1 (by omega) hval
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval
      exact caco2Offset_add_ne (CellColor.next_ne (triColor v.1)) (by omega) hb1 hval
    · have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval; omega
  · split_ifs at h₁ with ha1 ha2 <;> split_ifs at h₂ with hb1 hb2
    · have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval; omega
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval
      exact caco2Offset_add_ne (CellColor.next_ne (triColor v.1)).symm ha1 (by omega) hval
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval
      exact caco2Offset_add_ne (CellColor.next_ne (triColor v.1)) (by omega) hb1 hval
    · have hval := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp only at hval; omega

/-- Stateful step function of Algorithm **CACO2** (`main.tex:599-634`): given current accepted
history `st` and arriving request at `v`, attempt to assign the next frequency in `v`'s
prescribed order if interference-free, otherwise reject. -/
noncomputable def caco2Step (S : Set (ℤ × ℤ)) (ω : ℕ) (st : List (S × Fin ω)) (v : S) :
    Option (Fin ω) :=
  let cnt := ((Finset.univ : Finset (Fin ω)).filter fun c ↦ (v, c) ∈ st).card
  match caco2NthFreq S ω v cnt with
  | none => none
  | some f => if isAvailable (triGrid.induce S) st v f then some f else none

/-- `caco2Step` only assigns interference-free frequencies. -/
theorem caco2Step_available (S : Set (ℤ × ℤ)) (ω : ℕ) (st : List (S × Fin ω)) (v : S) (c : Fin ω)
    (hc : caco2Step S ω st v = some c) :
    isAvailable (triGrid.induce S) st v c := by
  unfold caco2Step at hc
  dsimp only at hc
  cases hnth : caco2NthFreq S ω v
      ((Finset.univ : Finset (Fin ω)).filter fun f ↦ (v, f) ∈ st).card with
  | none => rw [hnth] at hc; simp at hc
  | some f =>
    rw [hnth] at hc
    by_cases hav : isAvailable (triGrid.induce S) st v f
    · simp only [hav, ↓reduceIte, Option.some.injEq] at hc
      exact hc ▸ hav
    · simp only [hav, ↓reduceIte] at hc
      exact False.elim (Option.some_ne_none _ hc.symm)

/-- Algorithm **CACO2** for triangle-free cellular networks (`main.tex:599-634`). -/
noncomputable def caco2Alg (S : Set (ℤ × ℤ)) (ω : ℕ) : OnlineAlg (triGrid.induce S) ω :=
  OnlineAlg.ofStateful (triGrid.induce S) ω (caco2Step S ω) (caco2Step_available S ω)

/-- Exact prefix invariant of CACO2: at any point, the frequencies held by cell `v` are precisely
`{ caco2NthFreq S ω v j | j < A_v }`, and `A_v ≤ caco2Cap S ω v`. -/
theorem caco2_cellFreqs_iff (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S) :
    (caco2Alg S ω).cellAccepted σ v ≤ caco2Cap S ω v ∧
    ∀ f : Fin ω,
      f ∈ (caco2Alg S ω).cellFreqs σ v ↔
        ∃ j < (caco2Alg S ω).cellAccepted σ v, caco2NthFreq S ω v j = some f := by
  induction σ using List.reverseRecOn with
  | nil =>
    have h0 : (caco2Alg S ω).cellAccepted [] v = 0 :=
      (caco2Alg S ω).cellAccepted_eq_zero_of_notMem (by simp)
    have hcard : ((caco2Alg S ω).cellFreqs [] v).card = 0 := by
      rw [(caco2Alg S ω).card_cellFreqs_eq_cellAccepted [] v, h0]
    have hempty : (caco2Alg S ω).cellFreqs [] v = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨by omega, fun f ↦ ?_⟩
    simp [h0, hempty]
  | append_singleton l a ih =>
    rcases ih with ⟨ih_le, ih_iff⟩
    let st := runState (caco2Step S ω) l
    have hfilt_eq :
        ((Finset.univ : Finset (Fin ω)).filter fun c ↦ (v, c) ∈ st) =
          (caco2Alg S ω).cellFreqs l v := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, st, caco2Alg,
        OnlineAlg.mem_cellFreqs_ofStateful_iff]
    have hcnt_eq :
        ((Finset.univ : Finset (Fin ω)).filter fun c ↦ (v, c) ∈ st).card =
          (caco2Alg S ω).cellAccepted l v := by
      rw [hfilt_eq, (caco2Alg S ω).card_cellFreqs_eq_cellAccepted l v]
    by_cases hav : a = v
    · subst hav
      cases hstep : caco2Step S ω st a with
      | none =>
        have hfreqs : (caco2Alg S ω).cellFreqs (l ++ [a]) a = (caco2Alg S ω).cellFreqs l a := by
          ext f
          rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
            show runState (caco2Step S ω) l = st from rfl, hstep,
            ← OnlineAlg.mem_cellFreqs_ofStateful_iff (caco2Step S ω) (caco2Step_available S ω)]
        have hacc : (caco2Alg S ω).cellAccepted (l ++ [a]) a = (caco2Alg S ω).cellAccepted l a := by
          rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs,
            (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
        rw [hacc, hfreqs]
        exact ⟨ih_le, ih_iff⟩
      | some f₀ =>
        have hstep_copy := hstep
        unfold caco2Step at hstep_copy
        dsimp only at hstep_copy
        rw [hcnt_eq] at hstep_copy
        have hnth_f₀ : caco2NthFreq S ω a ((caco2Alg S ω).cellAccepted l a) = some f₀ := by
          cases hnth : caco2NthFreq S ω a ((caco2Alg S ω).cellAccepted l a) with
          | none => rw [hnth] at hstep_copy; simp at hstep_copy
          | some g =>
            rw [hnth] at hstep_copy
            by_cases ha : isAvailable (triGrid.induce S) st a g
            · simp only [ha, ↓reduceIte, Option.some.injEq] at hstep_copy
              rw [hstep_copy]
            · simp only [ha, ↓reduceIte] at hstep_copy
              exact False.elim (Option.some_ne_none _ hstep_copy.symm)
        have hlt_cap : (caco2Alg S ω).cellAccepted l a < caco2Cap S ω a :=
          (caco2NthFreq_isSome_iff S ω a _).mp (by simp [hnth_f₀])
        have hf₀_not : f₀ ∉ (caco2Alg S ω).cellFreqs l a := by
          intro hmem
          rcases (ih_iff f₀).mp hmem with ⟨j, hj, hnj⟩
          have := caco2NthFreq_inj S ω a hnj hnth_f₀
          omega
        have hfreqs :
            (caco2Alg S ω).cellFreqs (l ++ [a]) a = insert f₀ ((caco2Alg S ω).cellFreqs l a) := by
          ext f
          rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
            show runState (caco2Step S ω) l = st from rfl, hstep, List.mem_cons,
            Finset.mem_insert, Prod.mk.injEq,
            OnlineAlg.mem_cellFreqs_ofStateful_iff]
          constructor
          · rintro (⟨_, rfl⟩ | hmem)
            · exact Or.inl rfl
            · exact Or.inr hmem
          · rintro (rfl | hmem)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr hmem
        have hacc :
            (caco2Alg S ω).cellAccepted (l ++ [a]) a = (caco2Alg S ω).cellAccepted l a + 1 := by
          rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs,
            Finset.card_insert_of_notMem hf₀_not, (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
        rw [hacc, hfreqs]
        refine ⟨by omega, fun f ↦ ?_⟩
        rw [Finset.mem_insert, ih_iff f]
        constructor
        · rintro (rfl | ⟨j, hj, hnj⟩)
          · exact ⟨(caco2Alg S ω).cellAccepted l a, Nat.lt_succ_self _, hnth_f₀⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, hnj⟩
        · rintro ⟨j, hj, hnj⟩
          by_cases hlt : j < (caco2Alg S ω).cellAccepted l a
          · exact Or.inr ⟨j, hlt, hnj⟩
          · have hjeq : j = (caco2Alg S ω).cellAccepted l a := by omega
            subst hjeq
            exact Or.inl (Option.some.inj (hnj.symm.trans hnth_f₀))
    · have hfreqs : (caco2Alg S ω).cellFreqs (l ++ [a]) v = (caco2Alg S ω).cellFreqs l v := by
        ext f
        rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
          show runState (caco2Step S ω) l = st from rfl,
          OnlineAlg.mem_cellFreqs_ofStateful_iff]
        cases caco2Step S ω st a with
        | none => rfl
        | some c =>
          simp only [List.mem_cons, Prod.mk.injEq]
          exact ⟨fun h ↦ h.elim (fun hpair ↦ False.elim (hav hpair.1.symm)) id, Or.inr⟩
      have hacc : (caco2Alg S ω).cellAccepted (l ++ [a]) v = (caco2Alg S ω).cellAccepted l v := by
        rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs,
          (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
      rw [hacc, hfreqs]
      exact ⟨ih_le, ih_iff⟩

/-- Rejection witness for CACO2: if cell `v` rejected at least one request in `σ` and has not
reached `caco2Cap S ω v`, then its next candidate frequency `caco2NthFreq S ω v A_v` is occupied
by some neighbor `w` of `v`. -/
theorem caco2_rejected_spec (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S)
    (hrej : (caco2Alg S ω).cellAccepted σ v < cellRequestCount σ v)
    (hlt_cap : (caco2Alg S ω).cellAccepted σ v < caco2Cap S ω v) :
    ∃ (f : Fin ω) (w : S),
      (triGrid.induce S).Adj v w ∧
      caco2NthFreq S ω v ((caco2Alg S ω).cellAccepted σ v) = some f ∧
      f ∈ (caco2Alg S ω).cellFreqs σ w := by
  -- Prove by snoc-induction that once `v` rejects (while below cap), its next frequency stays
  -- permanently blocked by some neighbor and `A_v` never increases further.
  have hmain : ∀ τ : List S,
      (caco2Alg S ω).cellAccepted τ v < cellRequestCount τ v →
      (caco2Alg S ω).cellAccepted τ v < caco2Cap S ω v →
      ∃ (f : Fin ω) (w : S),
        (triGrid.induce S).Adj v w ∧
        caco2NthFreq S ω v ((caco2Alg S ω).cellAccepted τ v) = some f ∧
        f ∈ (caco2Alg S ω).cellFreqs τ w := by
    intro τ
    induction τ using List.reverseRecOn with
    | nil =>
      intro hlt
      simp at hlt
    | append_singleton l a ih =>
      intro hrej_la hcap_la
      let st := runState (caco2Step S ω) l
      have hfilt_eq :
          ((Finset.univ : Finset (Fin ω)).filter fun c ↦ (v, c) ∈ st) =
            (caco2Alg S ω).cellFreqs l v := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, st, caco2Alg,
          OnlineAlg.mem_cellFreqs_ofStateful_iff]
      have hcnt_eq :
          ((Finset.univ : Finset (Fin ω)).filter fun c ↦ (v, c) ∈ st).card =
            (caco2Alg S ω).cellAccepted l v := by
        rw [hfilt_eq, (caco2Alg S ω).card_cellFreqs_eq_cellAccepted l v]
      have hacc_mono : (caco2Alg S ω).cellAccepted l v ≤ (caco2Alg S ω).cellAccepted (l ++ [a]) v :=
        (caco2Alg S ω).cellAccepted_le_append l [a] v
      have hcap_l : (caco2Alg S ω).cellAccepted l v < caco2Cap S ω v :=
        lt_of_le_of_lt hacc_mono hcap_la
      by_cases hav : a = v
      · subst hav
        have hrc : cellRequestCount (l ++ [a]) a = cellRequestCount l a + 1 := by
          rw [cellRequestCount_append, cellRequestCount_singleton]; simp
        by_cases hprev : (caco2Alg S ω).cellAccepted l a < cellRequestCount l a
        · rcases ih hprev hcap_l with ⟨f, w, hvw, hnth, hfw⟩
          have hnot_av : ¬ isAvailable (triGrid.induce S) st a f := by
            rw [isAvailable_iff]
            push Not
            exact ⟨(w, f), (OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mp hfw, Or.inr hvw.symm, rfl⟩
          have hstep_none : caco2Step S ω st a = none := by
            unfold caco2Step
            dsimp only
            rw [hcnt_eq, hnth]
            simp [hnot_av]
          have hfreqs_a : (caco2Alg S ω).cellFreqs (l ++ [a]) a = (caco2Alg S ω).cellFreqs l a := by
            ext c
            rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
              show runState (caco2Step S ω) l = st from rfl, hstep_none,
              OnlineAlg.mem_cellFreqs_ofStateful_iff]
          have hacc_eq :
              (caco2Alg S ω).cellAccepted (l ++ [a]) a = (caco2Alg S ω).cellAccepted l a := by
            rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs_a,
              (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
          rw [hacc_eq]
          exact ⟨f, w, hvw, hnth, (caco2Alg S ω).cellFreqs_subset_append l [a] w hfw⟩
        · have hle_l := (caco2Alg S ω).cellAccepted_le_requestCount l a
          have heq_l : (caco2Alg S ω).cellAccepted l a = cellRequestCount l a := by omega
          -- Since `A_a(l) = R_a(l)` and `A_a(l ++ [a]) < R_a(l) + 1`, the new request MUST reject!
          have hstep_none : caco2Step S ω st a = none := by
            by_contra hne
            cases hst_a : caco2Step S ω st a with
            | none => exact hne hst_a
            | some f₀ =>
              have hstep_copy := hst_a
              unfold caco2Step at hstep_copy
              dsimp only at hstep_copy
              rw [hcnt_eq] at hstep_copy
              have hnth_f₀ : caco2NthFreq S ω a ((caco2Alg S ω).cellAccepted l a) = some f₀ := by
                cases hnth : caco2NthFreq S ω a ((caco2Alg S ω).cellAccepted l a) with
                | none => rw [hnth] at hstep_copy; simp at hstep_copy
                | some g =>
                  rw [hnth] at hstep_copy
                  by_cases ha : isAvailable (triGrid.induce S) st a g
                  · simp only [ha, ↓reduceIte, Option.some.injEq] at hstep_copy; rw [hstep_copy]
                  · simp only [ha, ↓reduceIte] at hstep_copy
                    exact False.elim (Option.some_ne_none _ hstep_copy.symm)
              have hf₀_not : f₀ ∉ (caco2Alg S ω).cellFreqs l a := by
                intro hmem
                rcases ((caco2_cellFreqs_iff S ω l a).2 f₀).mp hmem with ⟨j, hj, hnj⟩
                have := caco2NthFreq_inj S ω a hnj hnth_f₀
                omega
              have hfreqs_a : (caco2Alg S ω).cellFreqs (l ++ [a]) a =
                  insert f₀ ((caco2Alg S ω).cellFreqs l a) := by
                ext c
                rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
                  show runState (caco2Step S ω) l = st from rfl, hst_a, List.mem_cons,
                  Finset.mem_insert, Prod.mk.injEq, OnlineAlg.mem_cellFreqs_ofStateful_iff]
                exact ⟨fun h ↦ h.elim (fun p ↦ Or.inl p.2) Or.inr,
                  fun h ↦ h.elim (fun e ↦ Or.inl ⟨rfl, e⟩) Or.inr⟩
              have hacc_inc : (caco2Alg S ω).cellAccepted (l ++ [a]) a =
                  (caco2Alg S ω).cellAccepted l a + 1 := by
                rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs_a,
                  Finset.card_insert_of_notMem hf₀_not,
                  (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
              omega
          have hfreqs_a : (caco2Alg S ω).cellFreqs (l ++ [a]) a = (caco2Alg S ω).cellFreqs l a := by
            ext c
            rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
              show runState (caco2Step S ω) l = st from rfl, hstep_none,
              OnlineAlg.mem_cellFreqs_ofStateful_iff]
          have hacc_eq :
              (caco2Alg S ω).cellAccepted (l ++ [a]) a = (caco2Alg S ω).cellAccepted l a := by
            rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs_a,
              (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
          have hsome : (caco2NthFreq S ω a ((caco2Alg S ω).cellAccepted l a)).isSome :=
            (caco2NthFreq_isSome_iff S ω a _).mpr hcap_l
          rcases Option.isSome_iff_exists.mp hsome with ⟨f, hnth⟩
          have hnot_av : ¬ isAvailable (triGrid.induce S) st a f := by
            intro hav_f
            unfold caco2Step at hstep_none
            dsimp only at hstep_none
            rw [hcnt_eq, hnth] at hstep_none
            simp [hav_f] at hstep_none
          rw [isAvailable_iff] at hnot_av
          push Not at hnot_av
          rcases hnot_av with ⟨⟨w, g⟩, hmem_wg, hrel, rfl⟩
          dsimp only at hrel
          have hfw : g ∈ (caco2Alg S ω).cellFreqs l w :=
            (OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mpr hmem_wg
          rcases hrel with rfl | hadj
          · exfalso
            rcases ((caco2_cellFreqs_iff S ω l w).2 g).mp hfw with ⟨j, hj, hnj⟩
            have := caco2NthFreq_inj S ω w hnj hnth
            omega
          · rw [hacc_eq]
            exact ⟨g, w, hadj.symm, hnth, (caco2Alg S ω).cellFreqs_subset_append l [a] w hfw⟩
      · have hrc : cellRequestCount (l ++ [a]) v = cellRequestCount l v := by
          rw [cellRequestCount_append, cellRequestCount_singleton]; simp [hav]
        have hfreqs_v : (caco2Alg S ω).cellFreqs (l ++ [a]) v = (caco2Alg S ω).cellFreqs l v := by
          ext c
          rw [caco2Alg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
            show runState (caco2Step S ω) l = st from rfl, OnlineAlg.mem_cellFreqs_ofStateful_iff]
          cases caco2Step S ω st a with
          | none => rfl
          | some g =>
            simp only [List.mem_cons, Prod.mk.injEq]
            exact ⟨fun h ↦ h.elim (fun p ↦ False.elim (hav p.1.symm)) id, Or.inr⟩
        have hacc_eq :
            (caco2Alg S ω).cellAccepted (l ++ [a]) v = (caco2Alg S ω).cellAccepted l v := by
          rw [← (caco2Alg S ω).card_cellFreqs_eq_cellAccepted, hfreqs_v,
            (caco2Alg S ω).card_cellFreqs_eq_cellAccepted]
        rw [hacc_eq, hrc] at hrej_la
        rcases ih hrej_la hcap_l with ⟨f, w, hvw, hnth, hfw⟩
        rw [hacc_eq]
        exact ⟨f, w, hvw, hnth, (caco2Alg S ω).cellFreqs_subset_append l [a] w hfw⟩
  exact hmain σ hrej hlt_cap

/-- An isolated cell accepts `min (R_v) ω` requests under CACO2. -/
theorem caco2_isolated_accepted (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S)
    (hiso : neighborConfig S v = .isolated) :
    min (cellRequestCount σ v) ω ≤ (caco2Alg S ω).cellAccepted σ v := by
  by_contra hlt
  have h1 : (caco2Alg S ω).cellAccepted σ v < cellRequestCount σ v := by omega
  have h2 : (caco2Alg S ω).cellAccepted σ v < caco2Cap S ω v := by
    unfold caco2Cap; rw [hiso]; dsimp only; omega
  rcases caco2_rejected_spec S ω σ v h1 h2 with ⟨_, w, hvw, _, _⟩
  exact not_adj_of_neighborConfig_isolated hiso hvw

end CACO2Definition

section CACO2BlockingCases

/-- **Subcase 2(a) blocking lemma (`main.tex:753-760`)**: if cell `v` rejects with `A_v < ω / 3`,
then `v` has a `structureB` neighbor `w` of color `(triColor v).prev` satisfying
`2 * (ω / 3) ≤ A_v + A_w`. -/
theorem caco2_blocking_lt_third (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S)
    (hrej : (caco2Alg S ω).cellAccepted σ v < cellRequestCount σ v)
    (hnoniso : neighborConfig S v ≠ .isolated)
    (hlt : (caco2Alg S ω).cellAccepted σ v < ω / 3) :
    ∃ w : S,
      (triGrid.induce S).Adj v w ∧
      neighborConfig S w = .structureB ∧
      triColor w.1 = (triColor v.1).prev ∧
      2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ v + (caco2Alg S ω).cellAccepted σ w := by
  have hlt_cap : (caco2Alg S ω).cellAccepted σ v < caco2Cap S ω v := by
    unfold caco2Cap
    cases hcfg : neighborConfig S v
    · exact False.elim (hnoniso hcfg)
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
  rcases caco2_rejected_spec S ω σ v hrej hlt_cap with ⟨f, w, hvw, hnth_v, hfw⟩
  have hf_val : f.val = caco2Offset (ω / 3) (triColor v.1) + (caco2Alg S ω).cellAccepted σ v := by
    unfold caco2NthFreq at hnth_v
    cases hcfg : neighborConfig S v
    · exact False.elim (hnoniso hcfg)
    · rw [hcfg] at hnth_v; dsimp only at hnth_v; simp only [hlt, ↓reduceDIte] at hnth_v
      exact (congrArg Fin.val (Option.some.inj hnth_v)).symm
    · rw [hcfg] at hnth_v; dsimp only at hnth_v; simp only [hlt, ↓reduceDIte] at hnth_v
      exact (congrArg Fin.val (Option.some.inj hnth_v)).symm
    · rw [hcfg] at hnth_v; dsimp only at hnth_v; simp only [hlt, ↓reduceDIte] at hnth_v
      exact (congrArg Fin.val (Option.some.inj hnth_v)).symm
  rcases ((caco2_cellFreqs_iff S ω σ w).2 f).mp hfw with ⟨j, hj_lt, hnth_w⟩
  have hcol_ne : triColor w.1 ≠ triColor v.1 := (triColor.valid hvw).symm
  have hw_noniso : neighborConfig S w ≠ .isolated := by
    intro hiso; exact not_adj_of_neighborConfig_isolated hiso hvw.symm
  unfold caco2NthFreq at hnth_w
  cases hcfgw : neighborConfig S w with
  | isolated => exact False.elim (hw_noniso hcfgw)
  | structureANext =>
    exfalso
    rw [hcfgw] at hnth_w; dsimp only at hnth_w
    have hcw : triColor v.1 = (triColor w.1).next := color_of_adj_structureANext hcfgw hvw.symm
    split_ifs at hnth_w with hj1 hj2
    · have hval := congrArg Fin.val (Option.some.inj hnth_w)
      exact caco2Offset_add_ne hcol_ne hj1 hlt (hval.trans hf_val)
    · have hval := congrArg Fin.val (Option.some.inj hnth_w)
      have hne : (triColor w.1).prev ≠ triColor v.1 := by
        rw [hcw]; exact (CellColor.next_ne_prev _).symm
      exact caco2Offset_add_ne hne (by omega) hlt (hval.trans hf_val)
  | structureAPrev =>
    exfalso
    rw [hcfgw] at hnth_w; dsimp only at hnth_w
    have hcw : triColor v.1 = (triColor w.1).prev := color_of_adj_structureAPrev hcfgw hvw.symm
    split_ifs at hnth_w with hj1 hj2
    · have hval := congrArg Fin.val (Option.some.inj hnth_w)
      exact caco2Offset_add_ne hcol_ne hj1 hlt (hval.trans hf_val)
    · have hval := congrArg Fin.val (Option.some.inj hnth_w)
      have hne : (triColor w.1).next ≠ triColor v.1 := by
        rw [hcw]; exact CellColor.next_ne_prev _
      exact caco2Offset_add_ne hne (by omega) hlt (hval.trans hf_val)
  | structureB =>
    rw [hcfgw] at hnth_w; dsimp only at hnth_w
    split_ifs at hnth_w with hj1 hj2
    · exfalso
      have hval := congrArg Fin.val (Option.some.inj hnth_w)
      exact caco2Offset_add_ne hcol_ne hj1 hlt (hval.trans hf_val)
    · have hval := congrArg Fin.val (Option.some.inj hnth_w)
      have hcol_eq : (triColor w.1).next = triColor v.1 := by
        by_contra hne
        exact caco2Offset_add_ne hne (by omega) hlt (hval.trans hf_val)
      have hcw_prev : triColor w.1 = (triColor v.1).prev := by
        rw [← hcol_eq, CellColor.prev_next]
      have heq_idx : caco2Offset (ω / 3) (triColor w.1).next +
          (ω / 3 - 1 - (j - ω / 3)) =
          caco2Offset (ω / 3) (triColor v.1) + (caco2Alg S ω).cellAccepted σ v :=
        hval.trans hf_val
      rw [hcol_eq] at heq_idx
      exact ⟨w, hvw, hcfgw, hcw_prev, by omega⟩

/-- **Subcase 2(b) blocking lemma (`main.tex:766-775`)**: if a `structureB` cell `v` rejects with
`ω / 3 ≤ A_v < 2 * (ω / 3)`, then either its neighbor `w` of color `X.next` satisfies
`2 * (ω / 3) ≤ A_v + A_w`, or a `structureANext` neighbor `w` of color `X.prev` satisfies
`3 * (ω / 3) ≤ A_v + A_w`. -/
theorem caco2_blocking_structureB (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S)
    (hcfg : neighborConfig S v = .structureB)
    (hrej : (caco2Alg S ω).cellAccepted σ v < cellRequestCount σ v)
    (hge : ω / 3 ≤ (caco2Alg S ω).cellAccepted σ v)
    (hlt : (caco2Alg S ω).cellAccepted σ v < 2 * (ω / 3)) :
    (∃ w : S, (triGrid.induce S).Adj v w ∧ triColor w.1 = (triColor v.1).next ∧
      2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ v + (caco2Alg S ω).cellAccepted σ w) ∨
    (∃ w : S, (triGrid.induce S).Adj v w ∧ neighborConfig S w = .structureANext ∧
      3 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ v + (caco2Alg S ω).cellAccepted σ w) := by
  have hlt_cap : (caco2Alg S ω).cellAccepted σ v < caco2Cap S ω v := by
    unfold caco2Cap; rw [hcfg]; exact hlt
  rcases caco2_rejected_spec S ω σ v hrej hlt_cap with ⟨f, w, hvw, hnth_v, hfw⟩
  have hf_val :
      f.val = caco2Offset (ω / 3) (triColor v.1).next +
        (ω / 3 - 1 - ((caco2Alg S ω).cellAccepted σ v - ω / 3)) := by
    unfold caco2NthFreq at hnth_v
    rw [hcfg] at hnth_v; dsimp only at hnth_v
    have hnot : ¬ (caco2Alg S ω).cellAccepted σ v < ω / 3 := by omega
    simp only [hnot, hlt, ↓reduceDIte] at hnth_v
    exact (congrArg Fin.val (Option.some.inj hnth_v)).symm
  rcases ((caco2_cellFreqs_iff S ω σ w).2 f).mp hfw with ⟨j, hj_lt, hnth_w⟩
  have hw_noniso : neighborConfig S w ≠ .isolated := by
    intro hiso; exact not_adj_of_neighborConfig_isolated hiso hvw.symm
  have hcw_ne : triColor w.1 ≠ triColor v.1 := by
    have := (inducedColor S).valid hvw
    simpa [inducedColor_apply] using this.symm
  rcases CellColor.eq_next_or_prev_of_ne hcw_ne with hcw | hcw
  · -- Neighbor `w` has color `X.next`: `f` lies in `w`'s primary set `F_{X.next}`.
    left
    refine ⟨w, hvw, hcw, ?_⟩
    unfold caco2NthFreq at hnth_w
    cases hcfgw : neighborConfig S w with
    | isolated => exact False.elim (hw_noniso hcfgw)
    | structureANext =>
      exfalso
      have := color_of_adj_structureANext hcfgw hvw.symm
      rw [hcw, CellColor.next_next] at this
      exact (CellColor.prev_ne _).symm this
    | structureAPrev =>
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval; omega
      · exfalso
        have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne _) (by omega) (by omega) hval
    | structureB =>
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval; omega
      · exfalso
        have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne _) (by omega) (by omega) hval
  · -- Neighbor `w` has color `X.prev`: only `structureANext` uses `F_{X.next}` (bottom-to-top).
    right
    unfold caco2NthFreq at hnth_w
    cases hcfgw : neighborConfig S w with
    | isolated => exact False.elim (hw_noniso hcfgw)
    | structureAPrev =>
      exfalso
      have := color_of_adj_structureAPrev hcfgw hvw.symm
      rw [hcw, CellColor.prev_prev] at this
      exact (CellColor.next_ne _).symm this
    | structureB =>
      exfalso
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne_prev _).symm hj1 (by omega) hval
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw, CellColor.next_prev] at hval
        exact caco2Offset_add_ne (CellColor.next_ne _).symm (by omega) (by omega) hval
    | structureANext =>
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · exfalso
        have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne_prev _).symm hj1 (by omega) hval
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw, CellColor.prev_prev] at hval
        exact ⟨w, hvw, hcfgw, by omega⟩

/-- **Subcase 2(c) blocking lemma (`main.tex:814-825`)**: if a Structure-A cell `v`
(`structureANext` or `structureAPrev`) rejects with `ω / 3 ≤ A_v < 2 * (ω / 3)`, then it has a
neighbor `w` with `3 * (ω / 3) ≤ A_v + A_w` such that either `w` is Structure A, or `w` is
Structure B with `triColor v = (triColor w).prev`. -/
theorem caco2_blocking_structureA (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S)
    (hcfg : neighborConfig S v = .structureANext ∨ neighborConfig S v = .structureAPrev)
    (hrej : (caco2Alg S ω).cellAccepted σ v < cellRequestCount σ v)
    (hge : ω / 3 ≤ (caco2Alg S ω).cellAccepted σ v)
    (hlt : (caco2Alg S ω).cellAccepted σ v < 2 * (ω / 3)) :
    ∃ w : S,
      (triGrid.induce S).Adj v w ∧
      3 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ v + (caco2Alg S ω).cellAccepted σ w ∧
      (neighborConfig S w = .structureANext ∨
        neighborConfig S w = .structureAPrev ∨
        (neighborConfig S w = .structureB ∧ triColor v.1 = (triColor w.1).prev)) := by
  have hlt_cap : (caco2Alg S ω).cellAccepted σ v < caco2Cap S ω v := by
    unfold caco2Cap
    rcases hcfg with h | h <;> rw [h] <;> exact hlt
  rcases caco2_rejected_spec S ω σ v hrej hlt_cap with ⟨f, w, hvw, hnth_v, hfw⟩
  rcases ((caco2_cellFreqs_iff S ω σ w).2 f).mp hfw with ⟨j, hj_lt, hnth_w⟩
  have hw_noniso : neighborConfig S w ≠ .isolated := by
    intro hiso; exact not_adj_of_neighborConfig_isolated hiso hvw.symm
  have hnot : ¬ (caco2Alg S ω).cellAccepted σ v < ω / 3 := by omega
  rcases hcfg with hcfgA | hcfgA
  · -- `v` is `structureANext`: neighbor `w` has color `X.next`, secondary `F_{X.prev}` (t2b).
    have hcw : triColor w.1 = (triColor v.1).next := color_of_adj_structureANext hcfgA hvw
    have hf_val :
        f.val = caco2Offset (ω / 3) (triColor v.1).prev +
          ((caco2Alg S ω).cellAccepted σ v - ω / 3) := by
      unfold caco2NthFreq at hnth_v
      rw [hcfgA] at hnth_v; dsimp only at hnth_v
      simp only [hnot, hlt, ↓reduceDIte] at hnth_v
      exact (congrArg Fin.val (Option.some.inj hnth_v)).symm
    unfold caco2NthFreq at hnth_w
    cases hcfgw : neighborConfig S w with
    | isolated => exact False.elim (hw_noniso hcfgw)
    | structureANext =>
      exfalso
      have := color_of_adj_structureANext hcfgw hvw.symm
      rw [hcw, CellColor.next_next] at this
      exact (CellColor.prev_ne _).symm this
    | structureAPrev =>
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · exfalso
        have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne_prev _) hj1 (by omega) hval
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw, CellColor.next_next] at hval
        exact ⟨w, hvw, by omega, Or.inr (Or.inl hcfgw)⟩
    | structureB =>
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · exfalso
        have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne_prev _) hj1 (by omega) hval
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw, CellColor.next_next] at hval
        have hv_prev : triColor v.1 = (triColor w.1).prev := by
          rw [hcw, CellColor.prev_next]
        exact ⟨w, hvw, by omega, Or.inr (Or.inr ⟨hcfgw, hv_prev⟩)⟩
  · -- `v` is `structureAPrev`: neighbor `w` has color `X.prev`, must be `structureANext`.
    have hcw : triColor w.1 = (triColor v.1).prev := color_of_adj_structureAPrev hcfgA hvw
    have hf_val :
        f.val = caco2Offset (ω / 3) (triColor v.1).next +
          (ω / 3 - 1 - ((caco2Alg S ω).cellAccepted σ v - ω / 3)) := by
      unfold caco2NthFreq at hnth_v
      rw [hcfgA] at hnth_v; dsimp only at hnth_v
      simp only [hnot, hlt, ↓reduceDIte] at hnth_v
      exact (congrArg Fin.val (Option.some.inj hnth_v)).symm
    unfold caco2NthFreq at hnth_w
    cases hcfgw : neighborConfig S w with
    | isolated => exact False.elim (hw_noniso hcfgw)
    | structureAPrev =>
      exfalso
      have := color_of_adj_structureAPrev hcfgw hvw.symm
      rw [hcw, CellColor.prev_prev] at this
      exact (CellColor.next_ne _).symm this
    | structureB =>
      exfalso
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne_prev _).symm hj1 (by omega) hval
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw, CellColor.next_prev] at hval
        exact caco2Offset_add_ne (CellColor.next_ne _).symm (by omega) (by omega) hval
    | structureANext =>
      rw [hcfgw] at hnth_w; dsimp only at hnth_w
      split_ifs at hnth_w with hj1 hj2
      · exfalso
        have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw] at hval
        exact caco2Offset_add_ne (CellColor.next_ne_prev _).symm hj1 (by omega) hval
      · have hval := (congrArg Fin.val (Option.some.inj hnth_w)).trans hf_val
        dsimp only at hval
        rw [hcw, CellColor.prev_prev] at hval
        exact ⟨w, hvw, by omega, Or.inl hcfgw⟩

end CACO2BlockingCases

section CACO2Charging

/-- Scaling constant `β = 4 * ⌊ω / 3⌋ / (3 * ω)` in `ℚ` (equals `4/9` whenever `3 ∣ ω` and
`ω > 0`). -/
def caco2Beta (ω : ℕ) : ℚ :=
  (4 * (ω / 3 : ℕ) : ℚ) / (3 * (ω : ℕ) : ℚ)

/-- Predicate stating that cell `u` has a rich surplus (`A_u ≥ β * O_u`). -/
def Caco2Rich (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (u : S) : Prop :=
  caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) ≤ ((caco2Alg S ω).cellAccepted σ u : ℚ)

/-- Characterization of `Caco2Rich`. -/
theorem caco2Rich_iff (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (u : S) :
    Caco2Rich S ω σ opt u ↔
      caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) ≤ ((caco2Alg S ω).cellAccepted σ u : ℚ) := by
  unfold Caco2Rich
  rfl

private noncomputable def decIte {α : Type*} (P : Prop) (a b : α) : α :=
  match Classical.propDecidable P with
  | isTrue _ => a
  | isFalse _ => b

private theorem decIte_eq_ite {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    decIte P a b = if P then a else b := by
  unfold decIte
  cases Classical.propDecidable P with
  | isTrue hp => simp [hp]
  | isFalse hnp => simp [hnp]

/-- Transfer `H_{u, v}` from cell `u` to cell `v` in the charging analysis of Theorem 7
(`main.tex:656-720`). -/
noncomputable def caco2Transfer (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (u v : S) : ℚ :=
  decIte ((triGrid.induce S).Adj u v ∧ Caco2Rich S ω σ opt u ∧ ¬ Caco2Rich S ω σ opt v)
    (match neighborConfig S u with
    | .isolated => 0
    | .structureANext =>
      (((caco2Alg S ω).cellAccepted σ u : ℚ) -
        caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3
    | .structureAPrev =>
      (((caco2Alg S ω).cellAccepted σ u : ℚ) -
        caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3
    | .structureB =>
      if triColor v.1 = (triColor u.1).next then
        if ω / 3 < (caco2Alg S ω).cellAccepted σ u ∧
            2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ u + (caco2Alg S ω).cellAccepted σ v then
          caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) - ((caco2Alg S ω).cellAccepted σ v : ℚ)
        else
          0
      else if ω / 3 < (caco2Alg S ω).cellAccepted σ u then
        decIte (∃ w ∈ inducedNeighbors S u,
            triColor w.1 = (triColor u.1).next ∧
            ¬ Caco2Rich S ω σ opt w ∧
            2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ u + (caco2Alg S ω).cellAccepted σ w)
          (((ω / 3 : ℕ) : ℚ) / 3)
          (((caco2Alg S ω).cellAccepted σ u : ℚ) - caco2Beta ω * (cellAcceptedCount σ opt u : ℚ))
      else
        ((caco2Alg S ω).cellAccepted σ u : ℚ) - caco2Beta ω * (cellAcceptedCount σ opt u : ℚ))
    0

/-- Amortized charge `B_v` for CACO2 (`main.tex:724-729`):
`B_v = β * O_v` if `A_v ≥ β * O_v`, and `B_v = A_v + ∑_{u ∈ N(v)} H_{u, v}` otherwise. -/
noncomputable def caco2Charge (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (v : S) : ℚ :=
  decIte (Caco2Rich S ω σ opt v)
    (caco2Beta ω * (cellAcceptedCount σ opt v : ℚ))
    (((caco2Alg S ω).cellAccepted σ v : ℚ) +
      ∑ u ∈ inducedNeighbors S v, caco2Transfer S ω σ opt u v)

/-- Every charging transfer `H_{u, v}` is nonnegative. -/
theorem caco2Transfer_nonneg (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (u v : S) :
    0 ≤ caco2Transfer S ω σ opt u v := by
  classical
  unfold caco2Transfer
  simp only [decIte_eq_ite]
  by_cases hcond : (triGrid.induce S).Adj u v ∧ Caco2Rich S ω σ opt u ∧ ¬ Caco2Rich S ω σ opt v
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨_, hru, hnv⟩
    unfold Caco2Rich at hru hnv
    cases neighborConfig S u with
    | isolated => exact le_rfl
    | structureANext => linarith
    | structureAPrev => linarith
    | structureB =>
      dsimp only
      split_ifs
      · linarith
      · exact le_rfl
      · positivity
      · linarith
      · linarith
  · rw [ite_eq_right hcond]

/-- Cells not appearing in `σ` are rich (`A = O = 0`) and neither send nor receive transfers. -/
theorem caco2Transfer_eq_zero_of_notMem_left (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) {u : S} (hu : u ∉ σ) (v : S) :
    caco2Transfer S ω σ opt u v = 0 := by
  classical
  have hA0 : (caco2Alg S ω).cellAccepted σ u = 0 :=
    (caco2Alg S ω).cellAccepted_eq_zero_of_notMem hu
  have hO0 : cellAcceptedCount σ opt u = 0 := cellAcceptedCount_eq_zero_of_notMem hu
  unfold caco2Transfer
  simp only [decIte_eq_ite]
  by_cases hcond : (triGrid.induce S).Adj u v ∧ Caco2Rich S ω σ opt u ∧ ¬ Caco2Rich S ω σ opt v
  · rw [ite_eq_left hcond]
    cases neighborConfig S u with
    | isolated => rfl
    | structureANext => simp [hA0, hO0]
    | structureAPrev => simp [hA0, hO0]
    | structureB =>
      dsimp only
      split_ifs
      · exfalso; omega
      · rfl
      · exfalso; omega
      · exfalso; omega
      · simp [hA0, hO0]
  · rw [ite_eq_right hcond]

/-- Cells not appearing in `σ` receive zero transfer. -/
theorem caco2Transfer_eq_zero_of_notMem_right (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (u : S) {v : S} (hv : v ∉ σ) :
    caco2Transfer S ω σ opt u v = 0 := by
  classical
  have hO0 : cellAcceptedCount σ opt v = 0 := cellAcceptedCount_eq_zero_of_notMem hv
  have hrv : Caco2Rich S ω σ opt v := by
    unfold Caco2Rich
    simp [hO0]
  unfold caco2Transfer
  simp [decIte_eq_ite, hrv]

/-- Sender budget bound (`main.tex:731-732`): for every rich cell `u` in a triangle-free cellular
network, `β * O_u + ∑_{v ∈ N(u)} H_{u, v} ≤ A_u`. -/
theorem caco2_sender_budget {S : Set (ℤ × ℤ)} (hTF : (triGrid.induce S).CliqueFree 3)
    {ω : ℕ} (hω : 0 < ω) (σ : List S)
    {opt : Fin σ.length → Option (Fin ω)} (hopt : IsValidAssignment (triGrid.induce S) ω σ opt)
    (u : S) (hru : Caco2Rich S ω σ opt u) :
    caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) +
      ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v ≤
        ((caco2Alg S ω).cellAccepted σ u : ℚ) := by
  classical
  have hωq : (0 : ℚ) < (ω : ℚ) := Nat.cast_pos.mpr hω
  have hβ_ω : caco2Beta ω * (ω : ℚ) = 4 * ((ω / 3 : ℕ) : ℚ) / 3 := by
    unfold caco2Beta
    field_simp [ne_of_gt hωq]
  have hru' : caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) ≤
      ((caco2Alg S ω).cellAccepted σ u : ℚ) := hru
  cases hcfg : neighborConfig S u with
  | isolated =>
    have hzero : ∀ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v = 0 := by
      intro v hv
      exact False.elim (not_adj_of_neighborConfig_isolated hcfg
        ((mem_inducedNeighbors_iff S u v).mp hv))
    rw [Finset.sum_eq_zero hzero]
    linarith
  | structureANext =>
    have hle_each : ∀ v ∈ inducedNeighbors S u,
        caco2Transfer S ω σ opt u v ≤
          (((caco2Alg S ω).cellAccepted σ u : ℚ) -
            caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3 := by
      intro v _
      unfold caco2Transfer
      simp only [decIte_eq_ite, hcfg]
      split_ifs <;> linarith
    have hcard : (inducedNeighbors S u).card ≤ 3 :=
      triangleFree_card_inducedNeighbors_le_three hTF u
    have hcard_q : ((inducedNeighbors S u).card : ℚ) ≤ 3 := by exact_mod_cast hcard
    have hsum : ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v ≤
        ((inducedNeighbors S u).card : ℚ) *
          ((((caco2Alg S ω).cellAccepted σ u : ℚ) -
            caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3) := by
      calc
        _ ≤ ∑ _v ∈ inducedNeighbors S u,
              ((((caco2Alg S ω).cellAccepted σ u : ℚ) -
                caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3) :=
          Finset.sum_le_sum hle_each
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith
  | structureAPrev =>
    have hle_each : ∀ v ∈ inducedNeighbors S u,
        caco2Transfer S ω σ opt u v ≤
          (((caco2Alg S ω).cellAccepted σ u : ℚ) -
            caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3 := by
      intro v _
      unfold caco2Transfer
      simp only [decIte_eq_ite, hcfg]
      split_ifs <;> linarith
    have hcard : (inducedNeighbors S u).card ≤ 3 :=
      triangleFree_card_inducedNeighbors_le_three hTF u
    have hcard_q : ((inducedNeighbors S u).card : ℚ) ≤ 3 := by exact_mod_cast hcard
    have hsum : ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v ≤
        ((inducedNeighbors S u).card : ℚ) *
          ((((caco2Alg S ω).cellAccepted σ u : ℚ) -
            caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3) := by
      calc
        _ ≤ ∑ _v ∈ inducedNeighbors S u,
              ((((caco2Alg S ω).cellAccepted σ u : ℚ) -
                caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3) :=
          Finset.sum_le_sum hle_each
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith
  | structureB =>
    rcases triangleFree_structureB_card_two hTF hcfg with
      ⟨vn, vp, hvn, hvp, hcvn, hcvp, hne, hnbrs⟩
    rw [hnbrs, Finset.sum_pair hne]
    have hcvp_ne : triColor vp.1 ≠ (triColor u.1).next := by
      rw [hcvp]; exact (CellColor.next_ne_prev _).symm
    by_cases hgt : ω / 3 < (caco2Alg S ω).cellAccepted σ u
    · by_cases htrig : ¬ Caco2Rich S ω σ opt vn ∧
          2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ u + (caco2Alg S ω).cellAccepted σ vn
      · -- Triggered case: `H_{u, vn} = β O_{vn} - A_{vn}` and `H_{u, vp} ≤ k / 3`.
        have hHn : caco2Transfer S ω σ opt u vn =
            caco2Beta ω * (cellAcceptedCount σ opt vn : ℚ) -
              ((caco2Alg S ω).cellAccepted σ vn : ℚ) := by
          unfold caco2Transfer
          simp only [decIte_eq_ite, hvn, hru, htrig.1, not_false_eq_true, and_self, ↓reduceIte,
            hcfg, hcvn, hgt, htrig.2]
        have hex_w : ∃ w ∈ inducedNeighbors S u,
            triColor w.1 = (triColor u.1).next ∧
            ¬ Caco2Rich S ω σ opt w ∧
            2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ u + (caco2Alg S ω).cellAccepted σ w :=
          ⟨vn, (mem_inducedNeighbors_iff S u vn).mpr hvn, hcvn, htrig.1, htrig.2⟩
        have hHp : caco2Transfer S ω σ opt u vp ≤ ((ω / 3 : ℕ) : ℚ) / 3 := by
          unfold caco2Transfer
          by_cases hrp : Caco2Rich S ω σ opt vp
          · simp only [decIte_eq_ite, hrp, not_true_eq_false, and_false, ↓reduceIte]; positivity
          · simp only [decIte_eq_ite, hvp, hru, hrp, not_false_eq_true, and_self, ↓reduceIte,
              hcfg, hcvp_ne, hgt, hex_w]
            exact le_rfl
        have hO_sum : cellAcceptedCount σ opt u + cellAcceptedCount σ opt vn ≤ ω :=
          cellAcceptedCount_add_le_bandwidth_of_adj hopt hvn
        have hO_q :
            (cellAcceptedCount σ opt u : ℚ) + (cellAcceptedCount σ opt vn : ℚ) ≤ (ω : ℚ) := by
          exact_mod_cast hO_sum
        have hA_sum_q : (2 * (ω / 3 : ℕ) : ℚ) ≤
            ((caco2Alg S ω).cellAccepted σ u : ℚ) + ((caco2Alg S ω).cellAccepted σ vn : ℚ) := by
          exact_mod_cast htrig.2
        have hβ_nn : 0 ≤ caco2Beta ω := by unfold caco2Beta; positivity
        have hβ_sum : caco2Beta ω * ((cellAcceptedCount σ opt u : ℚ) +
            (cellAcceptedCount σ opt vn : ℚ)) ≤ 4 * ((ω / 3 : ℕ) : ℚ) / 3 := by
          calc
            _ ≤ caco2Beta ω * (ω : ℚ) := mul_le_mul_of_nonneg_left hO_q hβ_nn
            _ = 4 * ((ω / 3 : ℕ) : ℚ) / 3 := hβ_ω
        have hk_nn : (0 : ℚ) ≤ ((ω / 3 : ℕ) : ℚ) := by positivity
        linarith
      · -- Not triggered: `H_{u, vn} = 0` and `H_{u, vp} ≤ A_u - β O_u`.
        have hHn : caco2Transfer S ω σ opt u vn = 0 := by
          unfold caco2Transfer
          by_cases hrn : Caco2Rich S ω σ opt vn
          · simp only [decIte_eq_ite, hrn, not_true_eq_false, and_false, ↓reduceIte]
          · have hnot2 : ¬ 2 * (ω / 3) ≤
                (caco2Alg S ω).cellAccepted σ u + (caco2Alg S ω).cellAccepted σ vn :=
              fun h2 ↦ htrig ⟨hrn, h2⟩
            simp only [decIte_eq_ite, hvn, hru, hrn, not_false_eq_true, and_self, ↓reduceIte,
              hcfg, hcvn, hgt, hnot2, and_false]
        have hnot_ex : ¬ ∃ w ∈ inducedNeighbors S u,
            triColor w.1 = (triColor u.1).next ∧
            ¬ Caco2Rich S ω σ opt w ∧
            2 * (ω / 3) ≤ (caco2Alg S ω).cellAccepted σ u + (caco2Alg S ω).cellAccepted σ w := by
          rintro ⟨w, hw, hcw, hrw, h2w⟩
          have hw_eq : w = vn := triangleFree_bichromatic_unique_next hTF
            ((mem_inducedNeighbors_iff S u w).mp hw) hvn hvp hcw hcvn hcvp
          subst hw_eq
          exact htrig ⟨hrw, h2w⟩
        have hHp : caco2Transfer S ω σ opt u vp ≤
            ((caco2Alg S ω).cellAccepted σ u : ℚ) -
              caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) := by
          unfold caco2Transfer
          by_cases hrp : Caco2Rich S ω σ opt vp
          · simp only [decIte_eq_ite, hrp, not_true_eq_false, and_false, ↓reduceIte]; linarith
          · simp only [decIte_eq_ite, hvp, hru, hrp, not_false_eq_true, and_self, ↓reduceIte,
              hcfg, hcvp_ne, hgt, hnot_ex]
            exact le_rfl
        linarith
    · -- `A_u ≤ ω / 3`: `H_{u, vn} = 0` and `H_{u, vp} ≤ A_u - β O_u`.
      have hHn : caco2Transfer S ω σ opt u vn = 0 := by
        unfold caco2Transfer
        by_cases hrn : Caco2Rich S ω σ opt vn
        · simp only [decIte_eq_ite, hrn, not_true_eq_false, and_false, ↓reduceIte]
        · simp only [decIte_eq_ite, hvn, hru, hrn, not_false_eq_true, and_self, ↓reduceIte,
            hcfg, hcvn, hgt, false_and]
      have hHp : caco2Transfer S ω σ opt u vp ≤
          ((caco2Alg S ω).cellAccepted σ u : ℚ) -
            caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) := by
        unfold caco2Transfer
        by_cases hrp : Caco2Rich S ω σ opt vp
        · simp only [decIte_eq_ite, hrp, not_true_eq_false, and_false, ↓reduceIte]; linarith
        · simp only [decIte_eq_ite, hvp, hru, hrp, not_false_eq_true, and_self, ↓reduceIte,
            hcfg, hcvp_ne, hgt]
          exact le_rfl
      linarith

/-- Global charging inequality (`main.tex:731-744`): `∑_{v ∈ U} B_v ≤ ∑_{v ∈ U} A_v`. -/
theorem caco2_sum_charge_le {S : Set (ℤ × ℤ)} (hTF : (triGrid.induce S).CliqueFree 3)
    {ω : ℕ} (hω : 0 < ω) (σ : List S)
    {opt : Fin σ.length → Option (Fin ω)} (hopt : IsValidAssignment (triGrid.induce S) ω σ opt)
    (U : Finset S) (hU : ∀ v ∈ σ, v ∈ U) :
    ∑ v ∈ U, caco2Charge S ω σ opt v ≤ ∑ v ∈ U, ((caco2Alg S ω).cellAccepted σ v : ℚ) := by
  classical
  let URich := U.filter (Caco2Rich S ω σ opt)
  let UPoor := U.filter (fun v ↦ ¬ Caco2Rich S ω σ opt v)
  have hsplit_B :
      ∑ v ∈ U, caco2Charge S ω σ opt v =
        ∑ v ∈ URich, caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) +
        ∑ v ∈ UPoor, (((caco2Alg S ω).cellAccepted σ v : ℚ) +
          ∑ u ∈ inducedNeighbors S v, caco2Transfer S ω σ opt u v) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (Caco2Rich S ω σ opt)]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [caco2Charge, decIte_eq_ite, (Finset.mem_filter.mp hv).2, ↓reduceIte]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [caco2Charge, decIte_eq_ite, (Finset.mem_filter.mp hv).2, ↓reduceIte]
  have hsplit_A :
      ∑ v ∈ U, ((caco2Alg S ω).cellAccepted σ v : ℚ) =
        ∑ v ∈ URich, ((caco2Alg S ω).cellAccepted σ v : ℚ) +
        ∑ v ∈ UPoor, ((caco2Alg S ω).cellAccepted σ v : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (Caco2Rich S ω σ opt)]
  have hdouble :
      ∑ v ∈ UPoor, ∑ u ∈ inducedNeighbors S v, caco2Transfer S ω σ opt u v =
        ∑ u ∈ URich, ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v := by
    have h1 :
        ∑ v ∈ UPoor, ∑ u ∈ inducedNeighbors S v, caco2Transfer S ω σ opt u v =
          ∑ v ∈ UPoor, ∑ u ∈ URich, caco2Transfer S ω σ opt u v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hleft :
          ∑ u ∈ inducedNeighbors S v, caco2Transfer S ω σ opt u v =
            ∑ u ∈ (inducedNeighbors S v) ∩ URich, caco2Transfer S ω σ opt u v := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left ?_
        intro u hu hu_not
        by_cases huU : u ∈ U
        · have hnotR : ¬ Caco2Rich S ω σ opt u := fun hr ↦
            hu_not (Finset.mem_inter.mpr ⟨hu, Finset.mem_filter.mpr ⟨huU, hr⟩⟩)
          unfold caco2Transfer; simp only [decIte_eq_ite, hnotR, false_and, and_false, ↓reduceIte]
        · exact caco2Transfer_eq_zero_of_notMem_left S ω σ opt (fun hmem ↦ huU (hU u hmem)) v
      have hright :
          ∑ u ∈ URich, caco2Transfer S ω σ opt u v =
            ∑ u ∈ (inducedNeighbors S v) ∩ URich, caco2Transfer S ω σ opt u v := by
        symm
        refine Finset.sum_subset Finset.inter_subset_right ?_
        intro u hu hu_not
        have hnotadj : ¬ (triGrid.induce S).Adj u v := fun hadj ↦
          hu_not (Finset.mem_inter.mpr ⟨(mem_inducedNeighbors_iff S v u).mpr hadj.symm, hu⟩)
        unfold caco2Transfer; simp only [decIte_eq_ite, hnotadj, false_and, ↓reduceIte]
      rw [hleft, hright]
    have h2 :
        ∑ u ∈ URich, ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v =
          ∑ u ∈ URich, ∑ v ∈ UPoor, caco2Transfer S ω σ opt u v := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hleft :
          ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v =
            ∑ v ∈ (inducedNeighbors S u) ∩ UPoor, caco2Transfer S ω σ opt u v := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left ?_
        intro v hv hv_not
        by_cases hvU : v ∈ U
        · have hR : Caco2Rich S ω σ opt v := by
            by_contra hnr
            exact hv_not (Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hvU, hnr⟩⟩)
          unfold caco2Transfer
          simp only [decIte_eq_ite, hR, not_true_eq_false, and_false, ↓reduceIte]
        · exact caco2Transfer_eq_zero_of_notMem_right S ω σ opt u (fun hmem ↦ hvU (hU v hmem))
      have hright :
          ∑ v ∈ UPoor, caco2Transfer S ω σ opt u v =
            ∑ v ∈ (inducedNeighbors S u) ∩ UPoor, caco2Transfer S ω σ opt u v := by
        symm
        refine Finset.sum_subset Finset.inter_subset_right ?_
        intro v hv hv_not
        have hnotadj : ¬ (triGrid.induce S).Adj u v := fun hadj ↦
          hv_not (Finset.mem_inter.mpr ⟨(mem_inducedNeighbors_iff S u v).mpr hadj, hv⟩)
        unfold caco2Transfer; simp only [decIte_eq_ite, hnotadj, false_and, ↓reduceIte]
      rw [hleft, hright]
    rw [h1, Finset.sum_comm, h2]
  have hrich_le :
      ∑ u ∈ URich, (caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) +
        ∑ v ∈ inducedNeighbors S u, caco2Transfer S ω σ opt u v) ≤
      ∑ u ∈ URich, ((caco2Alg S ω).cellAccepted σ u : ℚ) :=
    Finset.sum_le_sum fun u hu ↦
      caco2_sender_budget hTF hω σ hopt u (Finset.mem_filter.mp hu).2
  rw [hsplit_B, hsplit_A, Finset.sum_add_distrib, hdouble]
  rw [Finset.sum_add_distrib] at hrich_le
  linarith

private theorem caco2_structureA_transfer_bound {S : Set (ℤ × ℤ)} {ω : ℕ}
    (σ : List S) (opt : Fin σ.length → Option (Fin ω)) {u v : S}
    (huv : (triGrid.induce S).Adj u v) (hru : Caco2Rich S ω σ opt u)
    (hnv : ¬ Caco2Rich S ω σ opt v)
    (hcfg : neighborConfig S u = .structureANext ∨ neighborConfig S u = .structureAPrev) :
    caco2Transfer S ω σ opt u v =
      (((caco2Alg S ω).cellAccepted σ u : ℚ) -
        caco2Beta ω * (cellAcceptedCount σ opt u : ℚ)) / 3 := by
  classical
  unfold caco2Transfer
  rcases hcfg with h | h <;>
    simp only [decIte_eq_ite, huv, hru, hnv, not_false_eq_true, and_self, ↓reduceIte, h]

private theorem caco2_structureB_backward_transfer {S : Set (ℤ × ℤ)} {ω : ℕ}
    (σ : List S) (opt : Fin σ.length → Option (Fin ω)) {u v : S}
    (huv : (triGrid.induce S).Adj u v) (hru : Caco2Rich S ω σ opt u)
    (hnv : ¬ Caco2Rich S ω σ opt v) (hcfg : neighborConfig S u = .structureB)
    (hcol : triColor v.1 = (triColor u.1).prev) :
    caco2Transfer S ω σ opt u v = ((ω / 3 : ℕ) : ℚ) / 3 ∨
    caco2Transfer S ω σ opt u v =
      ((caco2Alg S ω).cellAccepted σ u : ℚ) -
        caco2Beta ω * (cellAcceptedCount σ opt u : ℚ) := by
  classical
  have hne : triColor v.1 ≠ (triColor u.1).next := by
    rw [hcol]; exact (CellColor.next_ne_prev _).symm
  unfold caco2Transfer
  simp only [decIte_eq_ite, huv, hru, hnv, not_false_eq_true, and_self, ↓reduceIte, hcfg, hne]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- Pointwise lower bound `β * O_v ≤ B_v` for every cell `v` (`main.tex:746-855`). -/
theorem caco2_charge_ge {S : Set (ℤ × ℤ)}
    {ω : ℕ} (hω : 3 ≤ ω) (σ : List S)
    {opt : Fin σ.length → Option (Fin ω)} (hopt : IsValidAssignment (triGrid.induce S) ω σ opt)
    (v : S) :
    caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) ≤ caco2Charge S ω σ opt v := by
  classical
  have hω_pos : 0 < ω := by omega
  have hωq : (0 : ℚ) < (ω : ℚ) := Nat.cast_pos.mpr hω_pos
  have hk_pos : 0 < ω / 3 := by omega
  have hk_q : (0 : ℚ) < ((ω / 3 : ℕ) : ℚ) := Nat.cast_pos.mpr hk_pos
  have hβ_ω : caco2Beta ω * (ω : ℚ) = 4 * ((ω / 3 : ℕ) : ℚ) / 3 := by
    unfold caco2Beta; field_simp [ne_of_gt hωq]
  have hβ_nn : 0 ≤ caco2Beta ω := by unfold caco2Beta; positivity
  have hβ_le_one : caco2Beta ω ≤ 1 := by
    unfold caco2Beta
    rw [div_le_one (by positivity)]
    have hnat : 4 * (ω / 3) ≤ 3 * ω := by omega
    exact_mod_cast hnat
  by_cases hrv : Caco2Rich S ω σ opt v
  · simp only [caco2Charge, decIte_eq_ite, hrv, ↓reduceIte, le_refl]
  · have hAv_lt_βO : ((caco2Alg S ω).cellAccepted σ v : ℚ) <
        caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) := lt_of_not_ge hrv
    have hOv_le_ω : cellAcceptedCount σ opt v ≤ ω := cellAcceptedCount_le_bandwidth hopt v
    have hOv_q : (cellAcceptedCount σ opt v : ℚ) ≤ (ω : ℚ) := by exact_mod_cast hOv_le_ω
    have hβOv_le : caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) ≤ 4 * ((ω / 3 : ℕ) : ℚ) / 3 := by
      calc
        _ ≤ caco2Beta ω * (ω : ℚ) := mul_le_mul_of_nonneg_left hOv_q hβ_nn
        _ = 4 * ((ω / 3 : ℕ) : ℚ) / 3 := hβ_ω
    have hAv_lt_2k : (caco2Alg S ω).cellAccepted σ v < 2 * (ω / 3) := by
      have hq : ((caco2Alg S ω).cellAccepted σ v : ℚ) < (2 * (ω / 3 : ℕ) : ℚ) := by linarith
      exact_mod_cast hq
    have hAv_lt_Ov : (caco2Alg S ω).cellAccepted σ v < cellAcceptedCount σ opt v := by
      have hq : ((caco2Alg S ω).cellAccepted σ v : ℚ) < (cellAcceptedCount σ opt v : ℚ) := by
        have h1 : caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) ≤
            1 * (cellAcceptedCount σ opt v : ℚ) :=
          mul_le_mul_of_nonneg_right hβ_le_one (by positivity)
        linarith
      exact_mod_cast hq
    have hrej : (caco2Alg S ω).cellAccepted σ v < cellRequestCount σ v :=
      lt_of_lt_of_le hAv_lt_Ov (cellAcceptedCount_le_requestCount σ opt v)
    have hnoniso : neighborConfig S v ≠ .isolated := by
      intro hiso
      have hmin := caco2_isolated_accepted S ω σ v hiso
      have hR := cellAcceptedCount_le_requestCount σ opt v
      omega
    have hB_ge_single : ∀ w : S, (triGrid.induce S).Adj v w →
        ((caco2Alg S ω).cellAccepted σ v : ℚ) + caco2Transfer S ω σ opt w v ≤
          caco2Charge S ω σ opt v := by
      intro w hvw
      simp only [caco2Charge, decIte_eq_ite, hrv, ↓reduceIte]
      have hmem : w ∈ inducedNeighbors S v := (mem_inducedNeighbors_iff S v w).mpr hvw
      have hle : caco2Transfer S ω σ opt w v ≤
          ∑ u ∈ inducedNeighbors S v, caco2Transfer S ω σ opt u v :=
        Finset.single_le_sum (fun u _ ↦ caco2Transfer_nonneg S ω σ opt u v) hmem
      linarith
    -- Helper for `β * (O_v + O_w) ≤ 4k / 3`.
    have hβ_adj : ∀ w : S, (triGrid.induce S).Adj v w →
        caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) +
          caco2Beta ω * (cellAcceptedCount σ opt w : ℚ) ≤ 4 * ((ω / 3 : ℕ) : ℚ) / 3 := by
      intro w hvw
      have hsum := cellAcceptedCount_add_le_bandwidth_of_adj hopt hvw
      have hq : (cellAcceptedCount σ opt v : ℚ) + (cellAcceptedCount σ opt w : ℚ) ≤ (ω : ℚ) := by
        exact_mod_cast hsum
      calc
        _ = caco2Beta ω * ((cellAcceptedCount σ opt v : ℚ) +
              (cellAcceptedCount σ opt w : ℚ)) := by ring
        _ ≤ caco2Beta ω * (ω : ℚ) := mul_le_mul_of_nonneg_left hq hβ_nn
        _ = 4 * ((ω / 3 : ℕ) : ℚ) / 3 := hβ_ω
    -- Case split on `A_v < ω / 3` vs `ω / 3 ≤ A_v`.
    by_cases hAv_lt_k : (caco2Alg S ω).cellAccepted σ v < ω / 3
    · -- Subcase 2(a): `A_v < ω / 3` (`main.tex:753-765`).
      rcases caco2_blocking_lt_third S ω σ v hrej hnoniso hAv_lt_k with
        ⟨w, hvw, hcfgw, hcw_prev, hsum_2k⟩
      have hAw_gt_k : ω / 3 < (caco2Alg S ω).cellAccepted σ w := by omega
      have hrw : Caco2Rich S ω σ opt w := by
        unfold Caco2Rich
        have hβsum := hβ_adj w hvw
        have h2k_q : (2 * (ω / 3 : ℕ) : ℚ) ≤
            ((caco2Alg S ω).cellAccepted σ v : ℚ) + ((caco2Alg S ω).cellAccepted σ w : ℚ) := by
          exact_mod_cast hsum_2k
        linarith
      have hcv_next : triColor v.1 = (triColor w.1).next := by
        rw [hcw_prev, CellColor.next_prev]
      have hsum_2k' : 2 * (ω / 3) ≤
          (caco2Alg S ω).cellAccepted σ w + (caco2Alg S ω).cellAccepted σ v := by omega
      have hHwv : caco2Transfer S ω σ opt w v =
          caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) -
            ((caco2Alg S ω).cellAccepted σ v : ℚ) := by
        unfold caco2Transfer
        simp only [decIte_eq_ite, hvw.symm, hrw, hrv, not_false_eq_true, and_self, ↓reduceIte,
          hcfgw, hcv_next, hAw_gt_k, hsum_2k']
      have hB := hB_ge_single w hvw
      linarith
    · -- `ω / 3 ≤ A_v < 2 * (ω / 3)`.
      have hAv_ge_k : ω / 3 ≤ (caco2Alg S ω).cellAccepted σ v := by omega
      have hAv_ge_kq : ((ω / 3 : ℕ) : ℚ) ≤ ((caco2Alg S ω).cellAccepted σ v : ℚ) := by
        exact_mod_cast hAv_ge_k
      cases hcfgv : neighborConfig S v with
      | isolated => exact False.elim (hnoniso hcfgv)
      | structureB =>
        -- Subcase 2(b): `v` is `structureB` (`main.tex:766-812`).
        rcases caco2_blocking_structureB S ω σ v hcfgv hrej hAv_ge_k hAv_lt_2k with
          ⟨w, hvw, hcw_next, hsum_2k⟩ | ⟨w, hvw, hcfgw, hsum_3k⟩
        · -- Blocked by neighbor `w` of color `X.next` (`2k ≤ A_v + A_w`).
          have hβsum := hβ_adj w hvw
          have h2k_q : (2 * (ω / 3 : ℕ) : ℚ) ≤
              ((caco2Alg S ω).cellAccepted σ v : ℚ) + ((caco2Alg S ω).cellAccepted σ w : ℚ) := by
            exact_mod_cast hsum_2k
          have hrw : Caco2Rich S ω σ opt w := by
            unfold Caco2Rich
            linarith
          have hw_noniso : neighborConfig S w ≠ .isolated := fun hiso ↦
            not_adj_of_neighborConfig_isolated hiso hvw.symm
          have hB := hB_ge_single w hvw
          cases hcfgw : neighborConfig S w with
          | isolated => exact False.elim (hw_noniso hcfgw)
          | structureANext =>
            exfalso
            have := color_of_adj_structureANext hcfgw hvw.symm
            rw [hcw_next, CellColor.next_next] at this
            exact (CellColor.prev_ne _).symm this
          | structureAPrev =>
            have hHwv := caco2_structureA_transfer_bound σ opt hvw.symm hrw hrv (Or.inr hcfgw)
            have hβOw_nn : 0 ≤ caco2Beta ω * (cellAcceptedCount σ opt w : ℚ) := by positivity
            linarith
          | structureB =>
            have hv_prev : triColor v.1 = (triColor w.1).prev := by
              rw [hcw_next, CellColor.prev_next]
            rcases caco2_structureB_backward_transfer σ opt hvw.symm hrw hrv hcfgw hv_prev with
              hHwv | hHwv <;> linarith
        · -- Blocked by `structureANext` neighbor `w` of color `X.prev` (`3k ≤ A_v + A_w`).
          have hβsum := hβ_adj w hvw
          have h3k_q : (3 * (ω / 3 : ℕ) : ℚ) ≤
              ((caco2Alg S ω).cellAccepted σ v : ℚ) + ((caco2Alg S ω).cellAccepted σ w : ℚ) := by
            exact_mod_cast hsum_3k
          have hrw : Caco2Rich S ω σ opt w := by
            unfold Caco2Rich
            linarith
          have hHwv := caco2_structureA_transfer_bound σ opt hvw.symm hrw hrv (Or.inl hcfgw)
          have hB := hB_ge_single w hvw
          have hβOw_nn : 0 ≤ caco2Beta ω * (cellAcceptedCount σ opt w : ℚ) := by positivity
          linarith
      | structureANext =>
        -- Subcase 2(c), `structureANext` (`main.tex:814-850`).
        rcases caco2_blocking_structureA S ω σ v (Or.inl hcfgv) hrej hAv_ge_k hAv_lt_2k with
          ⟨w, hvw, hsum_3k, htype⟩
        have hβsum := hβ_adj w hvw
        have h3k_q : (3 * (ω / 3 : ℕ) : ℚ) ≤
            ((caco2Alg S ω).cellAccepted σ v : ℚ) + ((caco2Alg S ω).cellAccepted σ w : ℚ) := by
          exact_mod_cast hsum_3k
        have hrw : Caco2Rich S ω σ opt w := by
          unfold Caco2Rich
          linarith
        have hB := hB_ge_single w hvw
        have hβOw_nn : 0 ≤ caco2Beta ω * (cellAcceptedCount σ opt w : ℚ) := by positivity
        rcases htype with hA | hA | ⟨hBcfg, hv_prev⟩
        · have hHwv := caco2_structureA_transfer_bound σ opt hvw.symm hrw hrv (Or.inl hA)
          linarith
        · have hHwv := caco2_structureA_transfer_bound σ opt hvw.symm hrw hrv (Or.inr hA)
          linarith
        · rcases caco2_structureB_backward_transfer σ opt hvw.symm hrw hrv hBcfg hv_prev with
            hHwv | hHwv <;> linarith
      | structureAPrev =>
        -- Subcase 2(c), `structureAPrev` (`main.tex:814-850`).
        rcases caco2_blocking_structureA S ω σ v (Or.inr hcfgv) hrej hAv_ge_k hAv_lt_2k with
          ⟨w, hvw, hsum_3k, htype⟩
        have hβsum := hβ_adj w hvw
        have h3k_q : (3 * (ω / 3 : ℕ) : ℚ) ≤
            ((caco2Alg S ω).cellAccepted σ v : ℚ) + ((caco2Alg S ω).cellAccepted σ w : ℚ) := by
          exact_mod_cast hsum_3k
        have hrw : Caco2Rich S ω σ opt w := by
          unfold Caco2Rich
          linarith
        have hB := hB_ge_single w hvw
        have hβOw_nn : 0 ≤ caco2Beta ω * (cellAcceptedCount σ opt w : ℚ) := by positivity
        rcases htype with hA | hA | ⟨hBcfg, hv_prev⟩
        · have hHwv := caco2_structureA_transfer_bound σ opt hvw.symm hrw hrv (Or.inl hA)
          linarith
        · have hHwv := caco2_structureA_transfer_bound σ opt hvw.symm hrw hrv (Or.inr hA)
          linarith
        · rcases caco2_structureB_backward_transfer σ opt hvw.symm hrw hrv hBcfg hv_prev with
            hHwv | hHwv <;> linarith

/-- **Theorem 7 (general bandwidth `ω ≥ 3`)** (`main.tex:636-858`):
On any triangle-free induced cellular network `S`, for bandwidth `ω ≥ 3` and any request sequence
`σ`, `4 * (ω / 3) * O(σ) ≤ 3 * ω * A_CACO2(σ)`. -/
theorem caco2_competitive_general {S : Set (ℤ × ℤ)} (hTF : (triGrid.induce S).CliqueFree 3)
    {ω : ℕ} (hω : 3 ≤ ω) (σ : List S) :
    4 * (ω / 3) * optCount (triGrid.induce S) ω σ ≤ 3 * ω * (caco2Alg S ω).accepted σ := by
  rcases exists_opt_assignment (triGrid.induce S) ω σ with ⟨opt, hopt, hopt_eq⟩
  let U := σ.toFinset
  have hU : ∀ v ∈ σ, v ∈ U := fun v hv ↦ List.mem_toFinset.mpr hv
  have hsum_O : ∑ v ∈ U, cellAcceptedCount σ opt v = optCount (triGrid.induce S) ω σ := by
    rw [sum_cellAcceptedCount σ opt U hU, hopt_eq]
  have hsum_A : ∑ v ∈ U, (caco2Alg S ω).cellAccepted σ v = (caco2Alg S ω).accepted σ :=
    (caco2Alg S ω).sum_cellAccepted σ U hU
  have hle1 :
      ∑ v ∈ U, caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) ≤
        ∑ v ∈ U, caco2Charge S ω σ opt v :=
    Finset.sum_le_sum fun v _ ↦ caco2_charge_ge hω σ hopt v
  have hle2 := caco2_sum_charge_le hTF (by omega) σ hopt U hU
  have hle :
      caco2Beta ω * (optCount (triGrid.induce S) ω σ : ℚ) ≤
        ((caco2Alg S ω).accepted σ : ℚ) := by
    have h1 : ∑ v ∈ U, caco2Beta ω * (cellAcceptedCount σ opt v : ℚ) =
        caco2Beta ω * (optCount (triGrid.induce S) ω σ : ℚ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, hsum_O]
    have h2 : ∑ v ∈ U, ((caco2Alg S ω).cellAccepted σ v : ℚ) =
        ((caco2Alg S ω).accepted σ : ℚ) := by
      rw [← Nat.cast_sum, hsum_A]
    linarith
  have h3ωq : (0 : ℚ) < (3 * (ω : ℕ) : ℚ) := by positivity
  unfold caco2Beta at hle
  rw [div_mul_eq_mul_div, div_le_iff₀ h3ωq] at hle
  have hq : ((4 * (ω / 3) * optCount (triGrid.induce S) ω σ : ℕ) : ℚ) ≤
      ((3 * ω * (caco2Alg S ω).accepted σ : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

/-- **Theorem 7 (bandwidth multiple of 3)** (`main.tex:636-858`):
On any triangle-free cellular network `S` with bandwidth `ω = 3 * k` (`k ≥ 1`), CACO2 satisfies
`4 * O(σ) ≤ 9 * A_CACO2(σ)` on every finite request sequence `σ`. -/
theorem caco2_competitive_mul_three {S : Set (ℤ × ℤ)} (hTF : (triGrid.induce S).CliqueFree 3)
    {k : ℕ} (hk : 0 < k) (σ : List S) :
    4 * optCount (triGrid.induce S) (3 * k) σ ≤ 9 * (caco2Alg S (3 * k)).accepted σ := by
  have h := caco2_competitive_general hTF (ω := 3 * k) (by omega) σ
  have hdiv : 3 * k / 3 = k := Nat.mul_div_right k (by omega)
  rw [hdiv] at h
  have hmul : k * (4 * optCount (triGrid.induce S) (3 * k) σ) ≤
      k * (9 * (caco2Alg S (3 * k)).accepted σ) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul hk

/-- **Theorem 7 (asymptotic competitive ratio)** (`main.tex:636-858`):
On any triangle-free cellular network `S` with bandwidth `ω = 3 * k` (`k ≥ 1`),
`asymptoticCompetitiveRatio (triGrid.induce S) (3 * k) (caco2Alg S (3 * k)) ≤ 9 / 4`. -/
theorem caco2_asymptoticCompetitiveRatio_le {S : Set (ℤ × ℤ)}
    (hTF : (triGrid.induce S).CliqueFree 3) {k : ℕ} (hk : 0 < k) :
    asymptoticCompetitiveRatio (triGrid.induce S) (3 * k) (caco2Alg S (3 * k)) ≤
      (9 : ℝ≥0∞) / 4 :=
  asymptoticCompetitiveRatio_le_of_mul_le (p := 4) (q := 9) (by omega)
    (caco2_competitive_mul_three hTF hk)

/-- **Theorem 7 (general-bandwidth asymptotic competitive ratio)** (`main.tex:636-858`):
For arbitrary `ω ≥ 3`, `R_CACO2^∞ ≤ (3 * ω) / (4 * ⌊ω / 3⌋)`. -/
theorem caco2_asymptoticCompetitiveRatio_le_general {S : Set (ℤ × ℤ)}
    (hTF : (triGrid.induce S).CliqueFree 3) {ω : ℕ} (hω : 3 ≤ ω) :
    asymptoticCompetitiveRatio (triGrid.induce S) ω (caco2Alg S ω) ≤
      ((3 * ω : ℕ) : ℝ≥0∞) / ((4 * (ω / 3) : ℕ) : ℝ≥0∞) :=
  asymptoticCompetitiveRatio_le_of_mul_le (p := 4 * (ω / 3)) (q := 3 * ω) (by omega)
    (caco2_competitive_general hTF hω)

end CACO2Charging

end Papers.arxiv_1009_2322

end
