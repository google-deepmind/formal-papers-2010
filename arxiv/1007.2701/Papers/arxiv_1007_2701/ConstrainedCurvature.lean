module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelei Tian, Jingsong He, Jipeng Cheng, Yi
   Cheng, "Additional symmetries of constrained CKP and BKP hierarchies", arXiv:1007.2701 (v1),
   https://arxiv.org/abs/1007.2701, DOI: https://doi.org/10.1007/s11425-010-4076-6. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_2701.ConstrainedFlowCalculus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Curvature Identities and Dressing Flow Helpers for Constrained Hierarchies

This module proves the unconditional reduced `Y`-curvature identity for `W^{cC}_{1+∞}` and
`W^{cB}_{1+∞}` together with shared dressing-flow and BKP adjoint compatibility lemmas under
standard Lean axioms.

## Main declarations

- `pure_YCurv_combinatorial`: algebraic four-region index cancellation identity.
- `rankOneY_curvature`: unconditional reduced `Y`-curvature identity for rank-one constrained
  Lax operators.
- `derivation_orlovShulmanM`, `posPart_lax_pow_comm_lax`, and `evalDiff_bkp_comm_del`: shared
  dressing and hierarchy-flow helpers.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Sections 3 and 4 (Theorems 3.2,
  3.3, 4.2, and 4.3).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section RankOneCurvature

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- Purely combinatorial cancellation of the four-region index sums in `[∂_k^*, ∂_l^*] Y`. -/
theorem pure_YCurv_combinatorial {M : Type*} [AddCommGroup M] [Module ℚ M]
    (R : ℕ → ℕ → M) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∑ j ∈ Finset.range (l - 1),
      (2 * (j : ℚ) - ((l - 2 : ℕ) : ℚ)) •
        (((k + 2 * (l - 2 - j) : ℕ) : ℚ) • R (k + l - 3 - j) j +
          ((k + 2 * j : ℕ) : ℚ) • R (l - 2 - j) (k - 1 + j))) -
    (∑ j ∈ Finset.range (k - 1),
      (2 * (j : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (((l + 2 * (k - 2 - j) : ℕ) : ℚ) • R (k + l - 3 - j) j +
          ((l + 2 * j : ℕ) : ℚ) • R (k - 2 - j) (l - 1 + j))) =
    if k + l - 1 < 3 then 0
    else
      (-2 * ((k : ℤ) - l) : ℚ) •
        ∑ b ∈ Finset.range (k + l - 2),
          (2 * (b : ℚ) - ((k + l - 3 : ℕ) : ℚ)) • R (k + l - 3 - b) b := by
  let S : ℕ → ℕ → M := fun p q =>
    ∑ b ∈ Finset.range (p + q - 2),
      ((if b < q - 1 then
          (2 * (b : ℚ) - ((q - 2 : ℕ) : ℚ)) * ((p + 2 * (q - 2 - b) : ℕ) : ℚ)
        else 0) +
       (if p - 1 ≤ b then
          (2 * ((b - (p - 1) : ℕ) : ℚ) - ((q - 2 : ℕ) : ℚ)) *
            ((p + 2 * (b - (p - 1)) : ℕ) : ℚ)
        else 0)) • R (p + q - 3 - b) b
  have hS_eq : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      (∑ j ∈ Finset.range (q - 1),
        (2 * (j : ℚ) - ((q - 2 : ℕ) : ℚ)) •
          (((p + 2 * (q - 2 - j) : ℕ) : ℚ) • R (p + q - 3 - j) j +
            ((p + 2 * j : ℕ) : ℚ) • R (q - 2 - j) (p - 1 + j))) = S p q := by
    intro p q hp hq
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul]
    have h1 :
        (∑ j ∈ Finset.range (q - 1),
          ((2 * (j : ℚ) - ((q - 2 : ℕ) : ℚ)) * ((p + 2 * (q - 2 - j) : ℕ) : ℚ)) •
            R (p + q - 3 - j) j) =
        ∑ b ∈ Finset.range (p + q - 2),
          (if b < q - 1 then
            (2 * (b : ℚ) - ((q - 2 : ℕ) : ℚ)) * ((p + 2 * (q - 2 - b) : ℕ) : ℚ)
          else 0) • R (p + q - 3 - b) b := by
      have hsub : Finset.range (q - 1) ⊆ Finset.range (p + q - 2) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_range] at hb
        rw [ite_eq_left (by omega)]
      · intro b hb hnot
        rw [Finset.mem_range] at hnot
        rw [ite_eq_right hnot, zero_smul]
    have h2 :
        (∑ j ∈ Finset.range (q - 1),
          ((2 * (j : ℚ) - ((q - 2 : ℕ) : ℚ)) * ((p + 2 * j : ℕ) : ℚ)) •
            R (q - 2 - j) (p - 1 + j)) =
        ∑ b ∈ Finset.range (p + q - 2),
          (if p - 1 ≤ b then
            (2 * ((b - (p - 1) : ℕ) : ℚ) - ((q - 2 : ℕ) : ℚ)) *
              ((p + 2 * (b - (p - 1)) : ℕ) : ℚ)
          else 0) • R (p + q - 3 - b) b := by
      simp_rw [ite_smul, zero_smul]
      conv_rhs => rw [← Finset.sum_filter (p := fun b => p - 1 ≤ b)]
      refine Finset.sum_bij (fun j _ => p - 1 + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_range] at hb
        exact ⟨b - (p - 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have hsub1 : p - 1 + j - (p - 1) = j := by omega
        have hsub2 : p + q - 3 - (p - 1 + j) = q - 2 - j := by omega
        rw [hsub1, hsub2]
    dsimp only [S]
    simp_rw [add_smul, Finset.sum_add_distrib]
    rw [h1, h2]
  have hS_lk := hS_eq l k hl hk
  simp_rw [Nat.add_comm l k] at hS_lk
  rw [hS_eq k l hk hl, hS_lk]
  split_ifs with hlt
  · rcases (by omega : (k = 1 ∧ l = 1) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S]
  · have hkl4 : 4 ≤ k + l := by omega
    dsimp only [S]
    simp_rw [Nat.add_comm l k]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [← sub_smul, smul_smul]
    congr 1
    by_cases hbl : b < l - 1 <;> by_cases hbk : b < k - 1
    · have hbl_le : b ≤ l - 2 := by omega
      have hbk_le : b ≤ k - 2 := by omega
      have hl2 : 2 ≤ l := by omega
      have hk2 : 2 ≤ k := by omega
      rw [ite_eq_left hbl, ite_eq_right (by omega : ¬k - 1 ≤ b),
        ite_eq_left hbk, ite_eq_right (by omega : ¬l - 1 ≤ b)]
      simp only [add_zero]
      push_cast
      rw [Nat.cast_sub hbl_le, Nat.cast_sub hbk_le, Nat.cast_sub hl2, Nat.cast_sub hk2,
        Nat.cast_sub (by omega : 3 ≤ k + l)]
      push_cast
      ring
    · have hbl_le : b ≤ l - 2 := by omega
      have hl2 : 2 ≤ l := by omega
      have hk_ge : k - 1 ≤ b := by omega
      rw [ite_eq_left hbl, ite_eq_left hk_ge, ite_eq_right hbk,
        ite_eq_right (by omega : ¬l - 1 ≤ b)]
      simp only [zero_add, sub_zero]
      push_cast
      rw [Nat.cast_sub hbl_le, Nat.cast_sub hk_ge, Nat.cast_sub hl2,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 3 ≤ k + l)]
      push_cast
      ring
    · have hbk_le : b ≤ k - 2 := by omega
      have hk2 : 2 ≤ k := by omega
      have hl_ge : l - 1 ≤ b := by omega
      rw [ite_eq_right hbl, ite_eq_right (by omega : ¬k - 1 ≤ b),
        ite_eq_left hbk, ite_eq_left hl_ge]
      simp only [add_zero, zero_sub]
      push_cast
      rw [Nat.cast_sub hbk_le, Nat.cast_sub hl_ge, Nat.cast_sub hk2,
        Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_sub (by omega : 3 ≤ k + l)]
      push_cast
      ring
    · have hk_ge : k - 1 ≤ b := by omega
      have hl_ge : l - 1 ≤ b := by omega
      have hk2 : 2 ≤ k := by omega
      have hl2 : 2 ≤ l := by omega
      rw [ite_eq_right hbl, ite_eq_left hk_ge, ite_eq_right hbk, ite_eq_left hl_ge]
      simp only [zero_add]
      push_cast
      rw [Nat.cast_sub hk_ge, Nat.cast_sub hl_ge, Nat.cast_sub hk2, Nat.cast_sub hl2,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ l),
        Nat.cast_sub (by omega : 3 ≤ k + l)]
      push_cast
      ring

private lemma rankOneOp_finset_sum_left (D : Derivation ℚ A A) {γ : Type*} (s : Finset γ)
    (f : γ → A) (g : A) :
    (∑ i ∈ s, rankOneOp D (f i) g) = rankOneOp D (∑ i ∈ s, f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rankOneOp_zero_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, rankOneOp_add_left]

/-- Unconditional reduced `Y`-curvature identity for `W^{cC}_{1+∞}` and `W^{cB}_{1+∞}`. -/
theorem rankOneY_curvature (D : Derivation ℚ A A) (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    (J : Ideal A) (hJ_deriv : ∀ x ∈ J, D x ∈ J) (hJ_int : ∀ x ∈ J, intOp (D x) = x)
    (hJ_intOp : ∀ x ∈ J, intOp x ∈ J)
    {δk δl : Derivation ℚ A A}
    (hcomm_k : ∀ a : A, δk (D a) = D (δk a)) (hcomm_l : ∀ a : A, δl (D a) = D (δl a))
    (hJ_δk : ∀ x ∈ J, δk x ∈ J) (hJ_δl : ∀ x ∈ J, δl x ∈ J)
    {ι : Type*} [Fintype ι] (f g : ι → A)
    (hfJ : ∀ α : ι, f α ∈ J) (hgJ : ∀ α : ι, g α ∈ J)
    {k l : ℕ} (hk : Odd k) (hl : Odd l)
    {Ak Al : D.PseudoDiffOperator}
    (hAk_comm : Ak * rankOneLax D f g - rankOneLax D f g * Ak = (-2 : ℚ) • rankOneLax D f g ^ k)
    (hAl_comm : Al * rankOneLax D f g - rankOneLax D f g * Al = (-2 : ℚ) • rankOneLax D f g ^ l)
    (hδkf : ∀ α : ι, δk (f α) =
      (k : ℚ) • rankOneLaxIterEval D intOp f g (k - 1) (f α) +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (f α) +
        evalDiff (posPart Ak) (f α))
    (hδkg : ∀ α : ι, δk (g α) =
      (k : ℚ) • rankOneLaxAdjIterEval D intOp f g (k - 1) (g α) -
        rankOneYAdjEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) k (g α) -
        evalDiff (formalAdjoint (posPart Ak)) (g α))
    (hδlf : ∀ α : ι, δl (f α) =
      (l : ℚ) • rankOneLaxIterEval D intOp f g (l - 1) (f α) +
        rankOneYEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) l (f α) +
        evalDiff (posPart Al) (f α))
    (hδlg : ∀ α : ι, δl (g α) =
      (l : ℚ) • rankOneLaxAdjIterEval D intOp f g (l - 1) (g α) -
        rankOneYAdjEval D intOp (fun j α => rankOneLaxIterEval D intOp f g j (f α))
          (fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)) l (g α) -
        evalDiff (formalAdjoint (posPart Al)) (g α)) :
    let fIter := fun j α => rankOneLaxIterEval D intOp f g j (f α)
    let gAdjIter := fun j α => rankOneLaxAdjIterEval D intOp f g j (g α)
    let Yk := rankOneYOperator D fIter gAdjIter k
    let Yl := rankOneYOperator D fIter gAdjIter l
    let Ykl := rankOneYOperator D fIter gAdjIter (k + l - 1)
    (mapDerivation hcomm_k Yl - negPart (posPart Ak * Yl - Yl * posPart Ak)) -
      (mapDerivation hcomm_l Yk - negPart (posPart Al * Yk - Yk * posPart Al)) -
      (Yk * Yl - Yl * Yk) = (-2 * ((k : ℤ) - l) : ℚ) • Ykl := by
  intro fIter gAdjIter Yk Yl Ykl
  let R : ℕ → ℕ → D.PseudoDiffOperator := fun a b =>
    ∑ α : ι, rankOneOp D (fIter a α) (gAdjIter b α)
  have hδ_Y : ∀ (δ : Derivation ℚ A A) (hcomm : ∀ a, δ (D a) = D (δ a))
      (hJ_δ : ∀ x ∈ J, δ x ∈ J) (r : ℕ) (hr : Odd r) (Ar : D.PseudoDiffOperator)
      (hAr : Ar * rankOneLax D f g - rankOneLax D f g * Ar = (-2 : ℚ) • rankOneLax D f g ^ r)
      (hδrf : ∀ α : ι, δ (f α) =
        (r : ℚ) • fIter (r - 1) α + rankOneYEval D intOp fIter gAdjIter r (f α) +
          evalDiff (posPart Ar) (f α))
      (hδrg : ∀ α : ι, δ (g α) =
        (r : ℚ) • gAdjIter (r - 1) α - rankOneYAdjEval D intOp fIter gAdjIter r (g α) -
          evalDiff (formalAdjoint (posPart Ar)) (g α))
      (s : ℕ) (hs : Odd s),
      mapDerivation hcomm (rankOneYOperator D fIter gAdjIter s) -
        negPart (posPart Ar * rankOneYOperator D fIter gAdjIter s -
          rankOneYOperator D fIter gAdjIter s * posPart Ar) =
      (∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
        (((r + 2 * (s - 2 - j) : ℕ) : ℚ) • R (r + s - 3 - j) j +
          ((r + 2 * j : ℕ) : ℚ) • R (s - 2 - j) (r - 1 + j))) +
      ∑ α : ι, ∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
        (rankOneOp D (rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α))
            (gAdjIter j α) -
          rankOneOp D (fIter (s - 2 - j) α)
            (rankOneYAdjEval D intOp fIter gAdjIter r (gAdjIter j α))) := by
    intro δ hcomm hJ_δ r hr Ar hAr hδrf hδrg s hs
    have hr_cases : r = 1 ∨ 3 ≤ r := by obtain ⟨t, rfl⟩ := hr; omega
    by_cases hs3 : s < 3
    · have hs1 : s = 1 := by obtain ⟨t, rfl⟩ := hs; omega
      subst hs1
      have hYs : rankOneYOperator D fIter gAdjIter 1 = 0 := by simp [rankOneYOperator_def]
      simp [hYs]
    · have hs3' : 3 ≤ s := by omega
      have hAr_neg : negPart (posPart Ar) = 0 := negPart_posPart Ar
      rw [rankOneYOperator_def, ite_eq_right (by omega), map_sum, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib, negPart_finset_sum]
      simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        negPart_finset_sum, (mapDerivation hcomm).map_smul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, ← smul_sub, negPart_smul]
      have hterm : ∀ (α : ι) (j : ℕ), j ∈ Finset.range (s - 1) →
          mapDerivation hcomm (rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α)) -
            negPart (posPart Ar * rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α) -
              rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α) * posPart Ar) =
          (((r + 2 * (s - 2 - j) : ℕ) : ℚ) •
              rankOneOp D (fIter (r + s - 3 - j) α) (gAdjIter j α) +
            ((r + 2 * j : ℕ) : ℚ) •
              rankOneOp D (fIter (s - 2 - j) α) (gAdjIter (r - 1 + j) α)) +
          (rankOneOp D (rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α))
              (gAdjIter j α) -
            rankOneOp D (fIter (s - 2 - j) α)
              (rankOneYAdjEval D intOp fIter gAdjIter r (gAdjIter j α))) := fun α j hj => by
        have hj_lt : j < s - 1 := Finset.mem_range.mp hj
        have hf_ev := rankOneLaxIterEval_addSymm_flow D intOp hintR J hJ_deriv hJ_int hJ_intOp
          hcomm hJ_δ f g hfJ hgJ hr.pos hr_cases hAr hδrf hδrg (hδrf α) (s - 2 - j)
        have hg_ev := rankOneLaxAdjIterEval_addSymm_flow D intOp hintR J hJ_deriv hJ_int hJ_intOp
          hcomm hJ_δ f g hfJ hgJ hr hAr hδrf hδrg α j
        have hidx : r - 1 + (s - 2 - j) = r + s - 3 - j := by
          have := hr.pos; omega
        have hf_ev' : δ (fIter (s - 2 - j) α) =
            ((r + 2 * (s - 2 - j) : ℕ) : ℚ) • fIter (r + s - 3 - j) α +
              rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α) +
              evalDiff (posPart Ar) (fIter (s - 2 - j) α) := by
          simpa only [fIter, gAdjIter, hidx] using hf_ev
        have hg_ev' : δ (gAdjIter j α) =
            ((r + 2 * j : ℕ) : ℚ) • gAdjIter (r - 1 + j) α -
              rankOneYAdjEval D intOp fIter gAdjIter r (gAdjIter j α) -
              evalDiff (formalAdjoint (posPart Ar)) (gAdjIter j α) := by
          simpa only [fIter, gAdjIter] using hg_ev
        have hcomm_K := comm_diff_rankOne_negPart hAr_neg (fIter (s - 2 - j) α) (gAdjIter j α)
        simp only [← rankOneOp_def] at hcomm_K
        rw [mapDerivation_rankOneOp, hf_ev', hg_ev', hcomm_K]
        simp only [rankOneOp_add_left, rankOneOp_sub_right, rankOneOp_smul_left,
          rankOneOp_smul_right]
        abel
      have hsplit_inner : ∀ (α : ι),
          (∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
            (mapDerivation hcomm (rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α)) -
              negPart (posPart Ar * rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α) -
                rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α) * posPart Ar))) =
          (∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
            (((r + 2 * (s - 2 - j) : ℕ) : ℚ) •
                rankOneOp D (fIter (r + s - 3 - j) α) (gAdjIter j α) +
              ((r + 2 * j : ℕ) : ℚ) •
                rankOneOp D (fIter (s - 2 - j) α) (gAdjIter (r - 1 + j) α))) +
          ∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
            (rankOneOp D (rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α))
                (gAdjIter j α) -
              rankOneOp D (fIter (s - 2 - j) α)
                (rankOneYAdjEval D intOp fIter gAdjIter r (gAdjIter j α))) := fun α => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← smul_add, hterm α j hj]
      simp_rw [← Finset.sum_sub_distrib, ← smul_sub, hsplit_inner, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      dsimp only [R]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have hY_mul : ∀ (r s : ℕ), Odd r → Odd s →
      rankOneYOperator D fIter gAdjIter r * rankOneYOperator D fIter gAdjIter s =
      (∑ α : ι, ∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
        rankOneOp D (rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α))
          (gAdjIter j α)) +
      ∑ β : ι, ∑ i ∈ Finset.range (r - 1), (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) •
        rankOneOp D (fIter (r - 2 - i) β)
          (rankOneYAdjEval D intOp fIter gAdjIter s (gAdjIter i β)) := by
    intro r s hr hs
    by_cases hr3 : r < 3 <;> by_cases hs3 : s < 3
    · have hr1 : r = 1 := by obtain ⟨t, rfl⟩ := hr; omega
      have hs1 : s = 1 := by obtain ⟨t, rfl⟩ := hs; omega
      subst hr1 hs1
      simp [rankOneYOperator_def]
    · have hr1 : r = 1 := by obtain ⟨t, rfl⟩ := hr; omega
      subst hr1
      simp [rankOneYOperator_def, rankOneYEval_def, rankOneOp_zero_left, smul_zero,
        Finset.sum_const_zero]
    · have hs1 : s = 1 := by obtain ⟨t, rfl⟩ := hs; omega
      subst hs1
      simp [rankOneYOperator_def, rankOneYAdjEval_def, rankOneOp_zero_right, smul_zero,
        Finset.sum_const_zero]
    · have hr3' : 3 ≤ r := by omega
      have hs3' : 3 ≤ s := by omega
      conv_lhs =>
        rw [rankOneYOperator_def, rankOneYOperator_def, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      have hterm_mul : ∀ (β : ι) (i : ℕ) (α : ι) (j : ℕ),
          rankOneOp D (fIter (r - 2 - i) β) (gAdjIter i β) *
            rankOneOp D (fIter (s - 2 - j) α) (gAdjIter j α) =
          rankOneOp D (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
              (gAdjIter j α) -
            rankOneOp D (fIter (r - 2 - i) β)
              (intOp (gAdjIter i β * fIter (s - 2 - j) α) * gAdjIter j α) := by
        intro β i α j
        simp only [rankOneOp_def]
        exact rankOne_mul_rankOne (hintR (gAdjIter i β * fIter (s - 2 - j) α))
      simp_rw [hterm_mul, smul_sub, Finset.sum_sub_distrib]
      have h1 :
          (∑ β : ι, ∑ i ∈ Finset.range (r - 1), ∑ α : ι, ∑ j ∈ Finset.range (s - 1),
            (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
              rankOneOp D (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                (gAdjIter j α)) =
          ∑ α : ι, ∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
            rankOneOp D (rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α))
              (gAdjIter j α) := by
        calc
          (∑ β : ι, ∑ i ∈ Finset.range (r - 1), ∑ α : ι, ∑ j ∈ Finset.range (s - 1),
              (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                rankOneOp D (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                  (gAdjIter j α))
            = ∑ β : ι, ∑ α : ι, ∑ i ∈ Finset.range (r - 1), ∑ j ∈ Finset.range (s - 1),
                (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                  rankOneOp D (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                    (gAdjIter j α) := Finset.sum_congr rfl fun β _ => Finset.sum_comm
          _ = ∑ α : ι, ∑ β : ι, ∑ i ∈ Finset.range (r - 1), ∑ j ∈ Finset.range (s - 1),
                (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                  rankOneOp D (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                    (gAdjIter j α) := Finset.sum_comm
          _ = ∑ α : ι, ∑ j ∈ Finset.range (s - 1), ∑ β : ι, ∑ i ∈ Finset.range (r - 1),
                (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                  rankOneOp D (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                    (gAdjIter j α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              calc
                (∑ β : ι, ∑ i ∈ Finset.range (r - 1), ∑ j ∈ Finset.range (s - 1),
                    (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                      rankOneOp D
                        (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                        (gAdjIter j α))
                  = ∑ β : ι, ∑ j ∈ Finset.range (s - 1), ∑ i ∈ Finset.range (r - 1),
                      (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                        rankOneOp D
                          (fIter (r - 2 - i) β * intOp (gAdjIter i β * fIter (s - 2 - j) α))
                          (gAdjIter j α) := Finset.sum_congr rfl fun β _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
          _ = ∑ α : ι, ∑ j ∈ Finset.range (s - 1), (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
                rankOneOp D (rankOneYEval D intOp fIter gAdjIter r (fIter (s - 2 - j) α))
                  (gAdjIter j α) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
              rw [rankOneYEval_def, ite_eq_right (by omega), ← rankOneOp_finset_sum_left D,
                Finset.smul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [← rankOneOp_finset_sum_left D, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_comm (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)), ← rankOneOp_smul_left D]
      have h2 :
          -(∑ β : ι, ∑ i ∈ Finset.range (r - 1), ∑ α : ι, ∑ j ∈ Finset.range (s - 1),
            (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) • (2 * (j : ℚ) - ((s - 2 : ℕ) : ℚ)) •
              rankOneOp D (fIter (r - 2 - i) β)
                (intOp (gAdjIter i β * fIter (s - 2 - j) α) * gAdjIter j α)) =
          ∑ β : ι, ∑ i ∈ Finset.range (r - 1), (2 * (i : ℚ) - ((r - 2 : ℕ) : ℚ)) •
            rankOneOp D (fIter (r - 2 - i) β)
              (rankOneYAdjEval D intOp fIter gAdjIter s (gAdjIter i β)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rankOneYAdjEval_def, ite_eq_right (by omega), rankOneOp_neg_right, smul_neg,
          ← rankOneOp_finset_sum_right D, Finset.smul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [neg_inj, ← rankOneOp_finset_sum_right D, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [rankOneOp_smul_right D, mul_comm (gAdjIter j α), mul_comm (fIter (s - 2 - j) α)]
      rw [sub_eq_add_neg, h1, h2]
  have h1 := hδ_Y δk hcomm_k hJ_δk k hk Ak hAk_comm hδkf hδkg l hl
  have h2 := hδ_Y δl hcomm_l hJ_δl l hl Al hAl_comm hδlf hδlg k hk
  simp_rw [Nat.add_comm l k] at h2
  have hm1 := hY_mul k l hk hl
  have hm2 := hY_mul l k hl hk
  dsimp only [Yk, Yl]
  rw [h1, h2, hm1, hm2]
  have hcancel :
      (∑ α : ι, ∑ j ∈ Finset.range (l - 1), (2 * (j : ℚ) - ((l - 2 : ℕ) : ℚ)) •
        (rankOneOp D (rankOneYEval D intOp fIter gAdjIter k (fIter (l - 2 - j) α))
            (gAdjIter j α) -
          rankOneOp D (fIter (l - 2 - j) α)
            (rankOneYAdjEval D intOp fIter gAdjIter k (gAdjIter j α)))) -
      (∑ α : ι, ∑ i ∈ Finset.range (k - 1), (2 * (i : ℚ) - ((k - 2 : ℕ) : ℚ)) •
        (rankOneOp D (rankOneYEval D intOp fIter gAdjIter l (fIter (k - 2 - i) α))
            (gAdjIter i α) -
          rankOneOp D (fIter (k - 2 - i) α)
            (rankOneYAdjEval D intOp fIter gAdjIter l (gAdjIter i α)))) -
      ((∑ α : ι, ∑ j ∈ Finset.range (l - 1), (2 * (j : ℚ) - ((l - 2 : ℕ) : ℚ)) •
          rankOneOp D (rankOneYEval D intOp fIter gAdjIter k (fIter (l - 2 - j) α))
            (gAdjIter j α) +
        ∑ β : ι, ∑ i ∈ Finset.range (k - 1), (2 * (i : ℚ) - ((k - 2 : ℕ) : ℚ)) •
          rankOneOp D (fIter (k - 2 - i) β)
            (rankOneYAdjEval D intOp fIter gAdjIter l (gAdjIter i β))) -
       (∑ α : ι, ∑ i ∈ Finset.range (k - 1), (2 * (i : ℚ) - ((k - 2 : ℕ) : ℚ)) •
          rankOneOp D (rankOneYEval D intOp fIter gAdjIter l (fIter (k - 2 - i) α))
            (gAdjIter i α) +
        ∑ β : ι, ∑ j ∈ Finset.range (l - 1), (2 * (j : ℚ) - ((l - 2 : ℕ) : ℚ)) •
          rankOneOp D (fIter (l - 2 - j) β)
            (rankOneYAdjEval D intOp fIter gAdjIter k (gAdjIter j β)))) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    abel
  have hcomb := pure_YCurv_combinatorial R hk.pos hl.pos
  have hYkl : (if k + l - 1 < 3 then (0 : D.PseudoDiffOperator)
      else (-2 * ((k : ℤ) - l) : ℚ) •
        ∑ b ∈ Finset.range (k + l - 2),
          (2 * (b : ℚ) - ((k + l - 3 : ℕ) : ℚ)) • R (k + l - 3 - b) b) =
      (-2 * ((k : ℤ) - l) : ℚ) • Ykl := by
    dsimp only [Ykl]
    rw [rankOneYOperator_def]
    split_ifs with hlt
    · simp
    · have h1' : k + l - 1 - 1 = k + l - 2 := by omega
      have h2' : k + l - 1 - 2 = k + l - 3 := by omega
      rw [h1', h2', Finset.sum_comm]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [R]
      rw [Finset.smul_sum, Finset.smul_sum]
  have hrearr : ∀ (A₁ A₂ B₁ B₂ C : D.PseudoDiffOperator),
      (A₁ + A₂) - (B₁ + B₂) - C = (A₁ - B₁) + (A₂ - B₂ - C) := fun _ _ _ _ _ => by abel
  rw [hrearr, hcancel, add_zero, hcomb, hYkl]

end RankOneCurvature

section FlowHelpers

variable {A : Type u} [CommRing A] [Algebra ℚ A]

private lemma bimod_leibniz {R : Type*} [Ring R] [Algebra ℚ R]
    (δ : TauCeti.BimoduleDerivation ℚ R R) (a b : R) :
    δ (a * b) = δ a * b + a * δ b := by
  rw [δ.leibniz]
  simp [smul_eq_mul, add_comm]

/-- Evolution of the Orlov–Shulman operator `M = S Γ S⁻¹` under `δ S = G S` and `δ Γ = 0`. -/
theorem derivation_orlovShulmanM {D : Derivation ℚ A A}
    {δ : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    {S Γ G : D.PseudoDiffOperator} (hS : posPart S = 1)
    (hflow : δ S = G * S) (hΓ : δ Γ = 0) :
    δ (orlovShulmanM S Γ) = G * orlovShulmanM S Γ - orlovShulmanM S Γ * G := by
  have hinv_id : δ (S * dressingInv S) = 0 := by
    rw [mul_dressingInv hS, δ.map_one_eq_zero]
  have hinv : δ (dressingInv S) = -dressingInv S * G := by
    rw [bimod_leibniz] at hinv_id
    have hmul : S * δ (dressingInv S) = -G := by
      rw [hflow, mul_assoc, mul_dressingInv hS, mul_one] at hinv_id
      calc
        S * δ (dressingInv S) = (G + S * δ (dressingInv S)) - G := by abel
        _ = 0 - G := by rw [hinv_id]
        _ = -G := zero_sub G
    calc
      δ (dressingInv S) = (dressingInv S * S) * δ (dressingInv S) := by
        rw [dressingInv_mul hS, one_mul]
      _ = dressingInv S * (S * δ (dressingInv S)) := by rw [mul_assoc]
      _ = -dressingInv S * G := by rw [hmul, mul_neg, neg_mul]
  rw [orlovShulmanM_def, bimod_leibniz, bimod_leibniz, hflow, hΓ, hinv]
  noncomm_ring

/-- Vanishing of `[(L^r)_+, L]_+ = 0` when `L_+ = ∂`. -/
theorem posPart_lax_pow_comm_lax {D : Derivation ℚ A A}
    {L : D.PseudoDiffOperator} (hL : posPart L = del D) (r : ℕ) :
    posPart (posPart (L ^ r) * L - L * posPart (L ^ r)) = 0 := by
  have hsub : posPart (posPart (L ^ r) - L ^ r) = 0 := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart (L ^ r)
    have hsub_eq : posPart (L ^ r) - L ^ r = -negPart (L ^ r) := by
      calc
        posPart (L ^ r) - L ^ r
          = posPart (L ^ r) - (posPart (L ^ r) + negPart (L ^ r)) := by nth_rw 2 [← h]
        _ = -negPart (L ^ r) := by abel
    rw [hsub_eq, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart, neg_zero]
  have h0 := posPart_comm_negPart_del_eq_zero hL hsub
  have hcomm_L : L ^ r * L - L * L ^ r = 0 := by
    rw [← pow_succ, ← pow_succ', sub_self]
  have halg : posPart (L ^ r) * L - L * posPart (L ^ r) =
      (L ^ r * L - L * L ^ r) +
        ((posPart (L ^ r) - L ^ r) * L - L * (posPart (L ^ r) - L ^ r)) := by
    noncomm_ring
  rw [halg, hcomm_L, zero_add, h0]

/-- BKP intertwining identity `-B^*(D w) = D(B w)` when `B_- = 0` and `B^* ∂ = -∂ B`. -/
theorem evalDiff_bkp_comm_del {D : Derivation ℚ A A}
    {B : D.PseudoDiffOperator} (hB_neg : negPart B = 0)
    (hB_bkp : formalAdjoint B * del D = -del D * B) (w : A) :
    -evalDiff (formalAdjoint B) (D w) = D (evalDiff B w) := by
  have hBadj_neg : negPart (formalAdjoint B) = 0 := by
    rw [← formalAdjoint_negPart, hB_neg, formalAdjoint_zero]
  have h1 := evalDiff_mul hBadj_neg negPart_del w
  have h2 := evalDiff_mul negPart_del hB_neg w
  rw [evalDiff_del] at h1 h2
  rw [← h1, hB_bkp, neg_mul, evalDiff_neg, h2, neg_neg]

end FlowHelpers

end Papers.arxiv_1007_2701
