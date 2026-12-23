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

public import Papers.arxiv_1007_2701.DiffPolyDressing
public import Papers.arxiv_1007_2701.ConstrainedCKPSymmetries
public import Papers.arxiv_1007_2701.ConstrainedBKPSymmetries

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses and Sign Counterexamples

This module constructs explicit joint non-vacuity witnesses and counterexamples on the bivariate
polynomial ring `DiffPoly = ℚ[T, E]` from `DiffPolyDressing.lean` (with `polyD = ∂_T + E ∂_E` for
the `m = 1` witnesses and Theorem 4.1 / `[Y_k, L]_-` sign counterexamples, and `∂_T` for the
Lemmas 3.2 and 4.2 commutant counterexamples), using standard Lean axioms.

## Main declarations

- `cckp_nonvacuity_witness` and `cckp_nonvacuity_thm31_inst`: joint non-vacuity witness at
  `m = 1, k = 3` (`q₀ = E, r₀ = T * E`) for the constrained CKP dressing, Orlov–Shulman,
  `t₁`-flow, and eigenfunction flow hypotheses (`Lc ≠ ∂`, `Y_{3,c} ≠ 0`).
- `cbkp_nonvacuity_witness` and `cbkp_nonvacuity_thm41_inst`: joint non-vacuity witness at
  `m = 1, k = 3` (`q₀ = E, r₀ = T * E`) for the constrained BKP dressing, Orlov–Shulman,
  `t₁`-flow, and eigenfunction flow hypotheses (`Lb ≠ ∂`, `Y_{3,b} ≠ 0`).
- `cbkp_erratum_bracket_eval`, `erratum_thm41_eq412_counterexample`,
  `erratum_thm41_eq414_counterexample`, and `erratum_thm41_eq415_counterexample`: explicit
  cBKP counterexamples at `m = 1, k = 1` with `A_{1,1} = bkpGenerator Lb Mb 1 1`.
- `erratum_main844_yk_comm_counterexample`: explicit `k = 3` cBKP counterexample separating
  `negPart (Y3b * Lb - Lb * Y3b)` from the opposite outer sign on the `Y₃^*` tail.
- `erratum_lemma32_ckp_counterexample` and `erratum_lemma42_bkp_counterexample`: explicit
  separation witnesses on `(DiffPoly, ∂_T)` with `L = ∂ + E ∂⁻¹`, genuine Sato-dressed
  Orlov–Shulman operators `M = S T S⁻¹`, nonzero `A_{1,1}` generators (`ckpGenerator L M 1 1` and
  `bkpGenerator L M 1 1`), `δstar = mapDerivation (4 E ∂_E)`, and `Y_k = L⁻²`, satisfying all
  standing symmetry-flow and commutant reduction conditions while falsifying `Y_k^* = -Y_k` and
  `Y_k^* ∂ = -∂ Y_k`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Sections 3 and 4, Lemmas 3.2
  and 4.2 (`main.tex:478–502, 760–764`), `[Y_k, L]_-` display (`main.tex:834–844`), and
  Theorems 3.1/4.1 (`main.tex:582–612, 848–885`, eqs. (4.12)–(4.15)).

## Formalization Notes

- Disproves the printed signs in Theorem 4.1 (`main.tex:851–857`, eqs. (4.12), (4.14), (4.15)),
  the stray outer minus sign on `main.tex:844` in the `[Y_k, L]_-` display, and the unconditional
  necessity deductions in Lemmas 3.2 and 4.2 (`main.tex:478–502, 760–764`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

private lemma poly_coeff_add (p q : DiffPoly) (s : Fin 2 →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) s

private lemma poly_coeff_zero (s : Fin 2 →₀ ℕ) : (0 : DiffPoly).coeff s = 0 := rfl

private lemma polyD_two : polyD (2 : DiffPoly) = 0 := by
  rw [show (2 : DiffPoly) = 1 + 1 by norm_num, map_add, polyD.map_one_eq_zero, add_zero]

section CCKPWitness

/-- Shared test eigenfunction `q₀ = E` inside `polyJ`. -/
@[expose] noncomputable def qEx : Fin 1 → DiffPoly := ![polyE]

/-- Shared test eigenfunction `r₀ = T * E` inside `polyJ`. -/
@[expose] noncomputable def rEx : Fin 1 → DiffPoly := ![polyT * polyE]

private lemma q_ex_mem_polyJ (i : Fin 1) : qEx i ∈ polyJ := by
  fin_cases i; exact Ideal.subset_span (Set.mem_singleton polyE)

private lemma r_ex_mem_polyJ (i : Fin 1) : rEx i ∈ polyJ := by
  fin_cases i; exact polyJ.mul_mem_left polyT (Ideal.subset_span (Set.mem_singleton polyE))

/-- Orlov–Shulman coordinate operator `Γ = T`. -/
@[expose] noncomputable def gammaEx : polyD.PseudoDiffOperator := ofCoeff polyD polyT

/-- Unfolding lemma for `gammaEx`. -/
theorem gamma_ex_def : gammaEx = ofCoeff polyD polyT := rfl

private lemma gamma_ex_comm_del : gammaEx * del polyD - del polyD * gammaEx = -1 := by
  rw [gamma_ex_def, del_mul_ofCoeff, polyD_T, ofCoeff_one]; abel

private lemma gamma_ex_t1_flow :
    mapDerivation (δ := polyD) (fun _ => rfl) gammaEx =
      del polyD ^ (2 * 0 + 1) * gammaEx - gammaEx * del polyD ^ (2 * 0 + 1) := by
  rw [gamma_ex_def, mapDerivation_ofCoeff, polyD_T, ofCoeff_one, mul_zero, zero_add, pow_one,
    del_mul_ofCoeff, polyD_T, ofCoeff_one]
  abel

/-- Constrained CKP Lax operator `Lc = ∂ + E ∂⁻¹ (T E) + (T E) ∂⁻¹ E`. -/
@[expose] noncomputable def Lc : polyD.PseudoDiffOperator := cckpLax polyD qEx rEx

/-- Unfolding lemma for `Lc`. -/
theorem L_c_def : Lc = cckpLax polyD qEx rEx := rfl

/-- Genuine Sato dressing operator `Sc = 1 + S_{c,-}` for `Lc`. -/
noncomputable def Sc : polyD.PseudoDiffOperator := dressedOp Lc

/-- Orlov–Shulman operator `Mc = Sc Γ Sc⁻¹`. -/
noncomputable def Mc : polyD.PseudoDiffOperator := orlovShulmanM Sc gammaEx

/-- Constrained CKP third symmetry correction operator `Y_{3,c}` at `qEx, rEx`. -/
noncomputable def Y3c : polyD.PseudoDiffOperator :=
  cckpYOperator polyD
    (fun j i => cckpLaxIterEval polyD polyIntOp qEx rEx j (qEx i))
    (fun j i => cckpLaxIterEval polyD polyIntOp qEx rEx j (rEx i))
    (fun j i => cckpLaxAdjIterEval polyD polyIntOp qEx rEx j (qEx i))
    (fun j i => cckpLaxAdjIterEval polyD polyIntOp qEx rEx j (rEx i)) 3

private lemma cckpLax_coeff_mem_polyJ (i : ℤ) (hi : i < 0) : Lc.coeff i ∈ polyJ := by
  have hneg : Lc.coeff i = (negPart Lc).coeff i := by rw [coeff_negPart, ite_eq_left hi]
  rw [hneg, L_c_def, cckpLax_negPart, Fin.sum_univ_one, coeff_add]
  have hr1 : OpCoeffInJ (rankOneOp polyD (qEx 0) (rEx 0)) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (q_ex_mem_polyJ 0)) _) _
  have hr2 : OpCoeffInJ (rankOneOp polyD (rEx 0) (qEx 0)) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (r_ex_mem_polyJ 0)) _) _
  exact polyJ.add_mem (hr1 i) (hr2 i)

/-- Joint non-vacuity satisfiability witness for the constrained CKP hierarchy at `m = 1, k = 3`
with `q₀ = E, r₀ = T * E` on `ℚ[T, E]`, realizing dressing, Orlov–Shulman, `t₁`-flow, and CKP
symmetry conditions simultaneously on non-trivial operators (`Lc ≠ ∂`, `Y_{3,c} ≠ 0`). -/
theorem cckp_nonvacuity_witness :
    Lc ≠ del polyD ∧
      posPart Sc = 1 ∧
      gammaEx * del polyD - del polyD * gammaEx = -1 ∧
      kpDressedLax Sc = Lc ∧
      formalAdjoint Lc = -Lc ∧
      formalAdjoint Mc = Mc ∧
      posPart Y3c = 0 ∧
      formalAdjoint Y3c = -Y3c ∧
      Y3c ≠ 0 ∧
      mapDerivation (δ := polyD) (fun _ => rfl) Sc =
        -negPart (kpDressedLax Sc ^ (2 * 0 + 1)) * Sc ∧
      mapDerivation (δ := polyD) (fun _ => rfl) gammaEx =
        del polyD ^ (2 * 0 + 1) * gammaEx - gammaEx * del polyD ^ (2 * 0 + 1) ∧
      (∀ i : Fin 1,
        polyD (qEx i) = evalDiff (posPart (kpDressedLax Sc ^ (2 * 0 + 1))) (qEx i)) ∧
      (∀ i : Fin 1,
        polyD (rEx i) = evalDiff (posPart (kpDressedLax Sc ^ (2 * 0 + 1))) (rEx i)) := by
  have hLc_pos : posPart Lc = del polyD := cckpLax_posPart polyD qEx rEx
  have hSc_pos : posPart Sc = 1 := dressedOp_posPart Lc
  have hSc_dress : kpDressedLax Sc = Lc := kpDressedLax_dressedOp hLc_pos
  have hSc_adj : formalAdjoint Sc = dressingInv Sc :=
    dressedOp_ckp_formalAdjoint hLc_pos cckpLax_coeff_mem_polyJ
      (cckpLax_formalAdjoint polyD qEx rEx)
  have hScinv_adj : formalAdjoint (dressingInv Sc) = Sc := by
    rw [← hSc_adj, formalAdjoint_formalAdjoint]
  have hMc_adj : formalAdjoint Mc = Mc := by
    change formalAdjoint (orlovShulmanM Sc gammaEx) = orlovShulmanM Sc gammaEx
    rw [orlovShulmanM_def, formalAdjoint_mul, formalAdjoint_mul, hScinv_adj, hSc_adj,
      gamma_ex_def, formalAdjoint_ofCoeff]
    simp only [mul_assoc]
  refine ⟨?_, hSc_pos, gamma_ex_comm_del, hSc_dress, cckpLax_formalAdjoint polyD qEx rEx,
    hMc_adj, cckpYOperator_posPart polyD _ _ _ _ 3,
    cckpYOperator_formalAdjoint_eval polyD polyIntOp qEx rEx ⟨1, rfl⟩, ?_,
    dressedOp_t1_flow hLc_pos, gamma_ex_t1_flow, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun P : polyD.PseudoDiffOperator =>
      (P.coeff (-1)).coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) h
    have hL1 : (Lc.coeff (-1)).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 2 := by
      have hm : Lc.coeff (-1) = (negPart Lc).coeff (-1) := by
        rw [coeff_negPart, ite_eq_left (by decide)]
      rw [hm, L_c_def, cckpLax_negPart, Fin.sum_univ_one, coeff_add, coeff_rankOneOp_neg_one,
        coeff_rankOneOp_neg_one]
      have hval : qEx 0 * rEx 0 + rEx 0 * qEx 0 =
          (2 : ℚ) • (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 : DiffPoly) := by
        simp only [qEx, rEx, Matrix.cons_val_zero, Algebra.smul_def, map_ofNat,
          polyT_def, polyE_def]
        ring
      rw [hval, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
      norm_num
    rw [hL1, coeff_del, ite_eq_right (by decide), poly_coeff_zero] at hc
    norm_num at hc
  · intro h
    let target : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 2
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff target) h
    have hY_def : Y3c =
        (-1 : ℚ) • (rankOneOp polyD (cckpLaxEval polyD polyIntOp qEx rEx (qEx 0)) (rEx 0) +
            rankOneOp polyD (cckpLaxEval polyD polyIntOp qEx rEx (rEx 0)) (qEx 0)) +
          (1 : ℚ) • (rankOneOp polyD (qEx 0)
              (cckpLaxAdjEval polyD polyIntOp qEx rEx (rEx 0)) +
            rankOneOp polyD (rEx 0) (cckpLaxAdjEval polyD polyIntOp qEx rEx (qEx 0))) := by
      rw [Y3c, cckpYOperator_def, ite_eq_right (by decide : ¬ (3 : ℕ) < 3), Fin.sum_univ_one,
        show (3 - 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hY_def, coeff_add, coeff_smul, coeff_smul, coeff_add, coeff_add,
      coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one,
      coeff_rankOneOp_neg_one, coeff_zero, poly_coeff_zero] at hc
    have hq_deg : HasEDeg 1 (qEx 0) := hasEDeg_one_of_mem (q_ex_mem_polyJ 0)
    have hr_deg : HasEDeg 1 (rEx 0) := hasEDeg_one_of_mem (r_ex_mem_polyJ 0)
    have hDr : polyD (rEx 0) = (1 + polyT) * polyE := by
      simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
      ring
    have hDq : polyD (qEx 0) = polyE := by simp [qEx]
    have hL_q0 : cckpLaxEval polyD polyIntOp qEx rEx (qEx 0) = polyE +
        (qEx 0 * polyIntOp (rEx 0 * qEx 0) + rEx 0 * polyIntOp (qEx 0 * qEx 0)) := by
      rw [cckpLaxEval_def, Fin.sum_univ_one, hDq]
    have hL_r0 : cckpLaxEval polyD polyIntOp qEx rEx (rEx 0) = (1 + polyT) * polyE +
        (qEx 0 * polyIntOp (rEx 0 * rEx 0) + rEx 0 * polyIntOp (qEx 0 * rEx 0)) := by
      rw [cckpLaxEval_def, Fin.sum_univ_one, hDr]
    have hLa_q0 : cckpLaxAdjEval polyD polyIntOp qEx rEx (qEx 0) = -polyE -
        (rEx 0 * polyIntOp (qEx 0 * qEx 0) + qEx 0 * polyIntOp (rEx 0 * qEx 0)) := by
      rw [cckpLaxAdjEval_def, Fin.sum_univ_one, hDq]
    have hLa_r0 : cckpLaxAdjEval polyD polyIntOp qEx rEx (rEx 0) = -((1 + polyT) * polyE) -
        (rEx 0 * polyIntOp (qEx 0 * rEx 0) + qEx 0 * polyIntOp (rEx 0 * rEx 0)) := by
      rw [cckpLaxAdjEval_def, Fin.sum_univ_one, hDr]
    have hRem3L : ∀ {a b c d : DiffPoly}, HasEDeg 1 a → HasEDeg 1 b → HasEDeg 1 c →
        HasEDeg 1 d → HasEDeg 4 (a * polyIntOp (b * c) * d) := fun ha hb hc' hd =>
      hasEDeg_mul (hasEDeg_mul ha (hasEDeg_polyIntOp (hasEDeg_mul hb hc'))) hd
    have hRem3R : ∀ {a b c d : DiffPoly}, HasEDeg 1 a → HasEDeg 1 b → HasEDeg 1 c →
        HasEDeg 1 d → HasEDeg 4 (a * (b * polyIntOp (c * d))) := fun ha hb hc' hd =>
      hasEDeg_mul ha (hasEDeg_mul hb (hasEDeg_polyIntOp (hasEDeg_mul hc' hd)))
    have hTgt : target 1 < 4 := by simp [target]
    have ht1 := (hRem3L hq_deg hr_deg hq_deg hr_deg) target hTgt
    have ht2 := (hRem3L hr_deg hq_deg hq_deg hr_deg) target hTgt
    have ht3 := (hRem3L hq_deg hr_deg hr_deg hq_deg) target hTgt
    have ht4 := (hRem3L hr_deg hq_deg hr_deg hq_deg) target hTgt
    have ht5 := (hRem3R hq_deg hr_deg hq_deg hr_deg) target hTgt
    have ht6 := (hRem3R hq_deg hq_deg hr_deg hr_deg) target hTgt
    have ht7 := (hRem3R hr_deg hr_deg hq_deg hq_deg) target hTgt
    have ht8 := (hRem3R hr_deg hq_deg hr_deg hq_deg) target hTgt
    rw [hL_q0, hL_r0, hLa_q0, hLa_r0] at hc
    simp only [add_mul, mul_add, mul_sub, poly_coeff_add,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul] at hc
    rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8] at hc
    simp only [mul_neg, MvPolynomial.coeff_neg] at hc
    have e1 : (polyE * rEx 0 : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [rEx, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    have e2 : (1 * polyE * qEx 0 : DiffPoly) = MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
      simp only [qEx, Matrix.cons_val_zero, polyE_def]; ring
    have e3 : (polyT * polyE * qEx 0 : DiffPoly) =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [qEx, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    have e4 : (qEx 0 * (1 * polyE + polyT * polyE) : DiffPoly) =
        MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [qEx, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    have e5 : (rEx 0 * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [rEx, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    rw [e1, e2, e3, e4, e5, poly_coeff_add, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
      MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
    norm_num at hc
  · intro i; rw [hSc_dress, pow_one, hLc_pos, evalDiff_del]
  · intro i; rw [hSc_dress, pow_one, hLc_pos, evalDiff_del]

/-- Non-vacuity check instantiating `cckp_addSymm_eigenfunctions_of_dressing` at `m = 1, k = 3`
on `(qEx, rEx, Sc, gammaEx)`. -/
theorem cckp_nonvacuity_thm31_inst :
    let Ak := ckpGenerator Lc Mc 1 3
    let iter (u : Fin 1 → DiffPoly) (j : ℕ) (i : Fin 1) :=
      cckpLaxIterEval polyD polyIntOp qEx rEx j (u i)
    let adjIter (u : Fin 1 → DiffPoly) (j : ℕ) (i : Fin 1) :=
      cckpLaxAdjIterEval polyD polyIntOp qEx rEx j (u i)
    let dq : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • iter qEx 2 i +
        cckpYEval polyD polyIntOp (iter qEx) (iter rEx) (adjIter qEx) (adjIter rEx) 3
          (qEx i) + evalDiff (posPart Ak) (qEx i)
    let dr : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • iter rEx 2 i +
        cckpYEval polyD polyIntOp (iter qEx) (iter rEx) (adjIter qEx) (adjIter rEx) 3
          (rEx i) + evalDiff (posPart Ak) (rEx i)
    negPart ((-negPart Ak + Y3c) * Lc - Lc * (-negPart Ak + Y3c)) =
      rankOneOp polyD (dq 0) (rEx 0) + rankOneOp polyD (dr 0) (qEx 0) +
        rankOneOp polyD (qEx 0) (dr 0) + rankOneOp polyD (rEx 0) (dq 0) := by
  have h := cckp_nonvacuity_witness
  have hthm := (cckp_addSymm_eigenfunctions_of_dressing polyD polyIntOp polyD_polyIntOp polyJ
    polyJ_deriv polyJ_int_deriv polyJ_intOp qEx rEx q_ex_mem_polyJ r_ex_mem_polyJ
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.1 ⟨1, rfl⟩).1
  rw [Fin.sum_univ_one] at hthm
  rw [show (2 * 1 + 1 : ℕ) = 3 by rfl] at hthm
  rw [Mc, Y3c]
  exact hthm

end CCKPWitness

section CBKPWitness

/-- Constrained BKP Lax operator `Lb = ∂ + E ∂⁻¹ (D(T E)) - (T E) ∂⁻¹ (D E)`. -/
@[expose] noncomputable def Lb : polyD.PseudoDiffOperator := cbkpLax polyD qEx rEx

/-- Unfolding lemma for `Lb`. -/
theorem L_b_def : Lb = cbkpLax polyD qEx rEx := rfl

/-- Genuine Sato dressing operator `Sb = 1 + S_{b,-}` for `Lb`. -/
noncomputable def Sb : polyD.PseudoDiffOperator := dressedOp Lb

/-- Orlov–Shulman operator `Mb = Sb Γ Sb⁻¹`. -/
noncomputable def Mb : polyD.PseudoDiffOperator := orlovShulmanM Sb gammaEx

/-- Constrained BKP third symmetry correction operator `Y_{3,b}` at `qEx, rEx`. -/
noncomputable def Y3b : polyD.PseudoDiffOperator := cbkpYOperator polyD polyIntOp qEx rEx 3

private lemma cbkpLax_coeff_mem_polyJ (i : ℤ) (hi : i < 0) : Lb.coeff i ∈ polyJ := by
  have hneg : Lb.coeff i = (negPart Lb).coeff i := by rw [coeff_negPart, ite_eq_left hi]
  rw [hneg, L_b_def, cbkpLax_negPart, Fin.sum_univ_one, coeff_sub]
  have hr1 : OpCoeffInJ (rankOneOp polyD (qEx 0) (polyD (rEx 0))) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (q_ex_mem_polyJ 0)) _) _
  have hr2 : OpCoeffInJ (rankOneOp polyD (rEx 0) (polyD (qEx 0))) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (r_ex_mem_polyJ 0)) _) _
  exact polyJ.sub_mem (hr1 i) (hr2 i)

/-- Joint non-vacuity satisfiability witness for the constrained BKP hierarchy at `m = 1, k = 3`
with `q₀ = E, r₀ = T * E` on `ℚ[T, E]`, realizing dressing, Orlov–Shulman, `t₁`-flow, and BKP
symmetry conditions simultaneously on non-trivial operators (`Lb ≠ ∂`, `Y_{3,b} ≠ 0`). -/
theorem cbkp_nonvacuity_witness :
    Lb ≠ del polyD ∧
      posPart Sb = 1 ∧
      gammaEx * del polyD - del polyD * gammaEx = -1 ∧
      kpDressedLax Sb = Lb ∧
      formalAdjoint Lb * del polyD = -del polyD * Lb ∧
      formalAdjoint Mb =
        del polyD * kpDressedLaxInv Sb * Mb * kpDressedLax Sb * delInv polyD ∧
      posPart Y3b = 0 ∧
      formalAdjoint Y3b * del polyD = -del polyD * Y3b ∧
      Y3b ≠ 0 ∧
      mapDerivation (δ := polyD) (fun _ => rfl) Sb =
        -negPart (kpDressedLax Sb ^ (2 * 0 + 1)) * Sb ∧
      mapDerivation (δ := polyD) (fun _ => rfl) gammaEx =
        del polyD ^ (2 * 0 + 1) * gammaEx - gammaEx * del polyD ^ (2 * 0 + 1) ∧
      (∀ i : Fin 1,
        polyD (qEx i) = evalDiff (posPart (kpDressedLax Sb ^ (2 * 0 + 1))) (qEx i)) ∧
      (∀ i : Fin 1,
        polyD (rEx i) = evalDiff (posPart (kpDressedLax Sb ^ (2 * 0 + 1))) (rEx i)) := by
  have hLb_pos : posPart Lb = del polyD := cbkpLax_posPart polyD qEx rEx
  have hSb_pos : posPart Sb = 1 := dressedOp_posPart Lb
  have hSb_dress : kpDressedLax Sb = Lb := kpDressedLax_dressedOp hLb_pos
  have hSb_raw := dressedOp_bkp_formalAdjoint hLb_pos cbkpLax_coeff_mem_polyJ
    (cbkpLax_formalAdjoint polyD qEx rEx)
  have hSb_adj : formalAdjoint Sb = del polyD * dressingInv Sb * delInv polyD := hSb_raw.1
  have hSbinv_adj : formalAdjoint (dressingInv Sb) = del polyD * Sb * delInv polyD := hSb_raw.2
  have hMb_adj : formalAdjoint Mb =
      del polyD * kpDressedLaxInv Sb * Mb * kpDressedLax Sb * delInv polyD := by
    have h1 : dressingInv Sb * Sb = 1 := dressingInv_mul hSb_pos
    change formalAdjoint (orlovShulmanM Sb gammaEx) =
      del polyD * kpDressedLaxInv Sb * orlovShulmanM Sb gammaEx * kpDressedLax Sb * delInv polyD
    rw [orlovShulmanM_def, formalAdjoint_mul, formalAdjoint_mul, hSb_adj, hSbinv_adj,
      gamma_ex_def, formalAdjoint_ofCoeff, kpDressedLax_def, kpDressedLaxInv_def]
    simp only [mul_assoc]
    calc del polyD * (Sb * (delInv polyD * (ofCoeff polyD polyT *
          (del polyD * (dressingInv Sb * delInv polyD)))))
        = del polyD * (Sb * (delInv polyD * ((dressingInv Sb * Sb) *
            (ofCoeff polyD polyT * ((dressingInv Sb * Sb) *
              (del polyD * (dressingInv Sb * delInv polyD))))))) := by
          rw [h1, one_mul, one_mul]
      _ = del polyD * (Sb * (delInv polyD * (dressingInv Sb * (Sb *
            (ofCoeff polyD polyT * (dressingInv Sb * (Sb * (del polyD *
              (dressingInv Sb * delInv polyD))))))))) := by
          simp only [mul_assoc]
  have hq_bc : ∀ i : Fin 1, ∀ f : DiffPoly, polyIntOp (polyD (qEx i * f)) = qEx i * f :=
    fun i f => polyJ_int_deriv _ (polyJ.mul_mem_right f (q_ex_mem_polyJ i))
  have hr_bc : ∀ i : Fin 1, ∀ f : DiffPoly, polyIntOp (polyD (rEx i * f)) = rEx i * f :=
    fun i f => polyJ_int_deriv _ (polyJ.mul_mem_right f (r_ex_mem_polyJ i))
  refine ⟨?_, hSb_pos, gamma_ex_comm_del, hSb_dress, cbkpLax_formalAdjoint polyD qEx rEx,
    hMb_adj, cbkpYOperator_posPart polyD polyIntOp qEx rEx 3,
    cbkpYOperator_formalAdjoint polyD polyIntOp polyD_polyIntOp qEx rEx hq_bc hr_bc ⟨1, rfl⟩,
    ?_, dressedOp_t1_flow hLb_pos, gamma_ex_t1_flow, ?_, ?_⟩
  · intro h
    let target : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 2
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff target) h
    have hL1 : (Lb.coeff (-1)).coeff target = 1 := by
      have hm : Lb.coeff (-1) = (negPart Lb).coeff (-1) := by
        rw [coeff_negPart, ite_eq_left (by decide)]
      rw [hm, L_b_def, cbkpLax_negPart, Fin.sum_univ_one, coeff_sub, coeff_rankOneOp_neg_one,
        coeff_rankOneOp_neg_one]
      have hDr : polyD (rEx 0) = (1 + polyT) * polyE := by
        simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
        ring
      have hDq : polyD (qEx 0) = polyE := by simp [qEx]
      have hval : qEx 0 * polyD (rEx 0) - rEx 0 * polyD (qEx 0) =
          (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 : DiffPoly) := by
        rw [hDr, hDq]; simp only [qEx, rEx, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
      rw [hval, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
      norm_num
    rw [hL1, coeff_del, ite_eq_right (by decide), poly_coeff_zero] at hc
    norm_num at hc
  · intro h
    let target : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 2
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff target) h
    have hY_def : Y3b =
        (-1 : ℚ) • (rankOneOp polyD (cbkpLaxEval polyD polyIntOp qEx rEx (qEx 0))
            (polyD (rEx 0)) -
          rankOneOp polyD (cbkpLaxEval polyD polyIntOp qEx rEx (rEx 0)) (polyD (qEx 0))) +
        (1 : ℚ) • (rankOneOp polyD (qEx 0)
            (cbkpLaxAdjEval polyD polyIntOp qEx rEx (polyD (rEx 0))) -
          rankOneOp polyD (rEx 0)
            (cbkpLaxAdjEval polyD polyIntOp qEx rEx (polyD (qEx 0)))) := by
      rw [Y3b, cbkpYOperator_def, ite_eq_right (by decide : ¬ (3 : ℕ) < 3), Fin.sum_univ_one,
        show (3 - 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hY_def, coeff_add, coeff_smul, coeff_smul, coeff_sub, coeff_sub,
      coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one,
      coeff_rankOneOp_neg_one, coeff_zero, poly_coeff_zero] at hc
    have hq_deg : HasEDeg 1 (qEx 0) := hasEDeg_one_of_mem (q_ex_mem_polyJ 0)
    have hr_deg : HasEDeg 1 (rEx 0) := hasEDeg_one_of_mem (r_ex_mem_polyJ 0)
    have hDq : polyD (qEx 0) = polyE := by simp [qEx]
    have hDr : polyD (rEx 0) = (1 + polyT) * polyE := by
      simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
      ring
    have hDq_deg : HasEDeg 1 (polyD (qEx 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (q_ex_mem_polyJ 0))
    have hDr_deg : HasEDeg 1 (polyD (rEx 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (r_ex_mem_polyJ 0))
    have hDDq : polyD (polyD (qEx 0)) = polyE := by rw [hDq, polyD_E]
    have hDDr : polyD (polyD (rEx 0)) = (2 + polyT) * polyE := by
      rw [hDr, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, polyD.map_one_eq_zero,
        polyD_T, polyD_E]
      ring
    have hL_q0 : cbkpLaxEval polyD polyIntOp qEx rEx (qEx 0) = polyE +
        (qEx 0 * polyIntOp (polyD (rEx 0) * qEx 0) -
          rEx 0 * polyIntOp (polyD (qEx 0) * qEx 0)) := by
      rw [cbkpLaxEval_def, Fin.sum_univ_one, hDq]
    have hL_r0 : cbkpLaxEval polyD polyIntOp qEx rEx (rEx 0) = (1 + polyT) * polyE +
        (qEx 0 * polyIntOp (polyD (rEx 0) * rEx 0) -
          rEx 0 * polyIntOp (polyD (qEx 0) * rEx 0)) := by
      rw [cbkpLaxEval_def, Fin.sum_univ_one, hDr]
    have hLa_q0 : cbkpLaxAdjEval polyD polyIntOp qEx rEx (polyD (qEx 0)) = -polyE +
        (-polyD (rEx 0) * polyIntOp (qEx 0 * polyD (qEx 0)) +
          polyD (qEx 0) * polyIntOp (rEx 0 * polyD (qEx 0))) := by
      rw [cbkpLaxAdjEval_def, Fin.sum_univ_one, hDDq]
    have hLa_r0 : cbkpLaxAdjEval polyD polyIntOp qEx rEx (polyD (rEx 0)) =
        -((2 + polyT) * polyE) +
        (-polyD (rEx 0) * polyIntOp (qEx 0 * polyD (rEx 0)) +
          polyD (qEx 0) * polyIntOp (rEx 0 * polyD (rEx 0))) := by
      rw [cbkpLaxAdjEval_def, Fin.sum_univ_one, hDDr]
    have hRem4L : ∀ {a b c d : DiffPoly}, HasEDeg 1 a → HasEDeg 1 b → HasEDeg 1 c →
        HasEDeg 1 d → HasEDeg 4 (a * polyIntOp (b * c) * d) := fun ha hb hc' hd =>
      hasEDeg_mul (hasEDeg_mul ha (hasEDeg_polyIntOp (hasEDeg_mul hb hc'))) hd
    have hRem4R : ∀ {a b c d : DiffPoly}, HasEDeg 1 a → HasEDeg 1 b → HasEDeg 1 c →
        HasEDeg 1 d → HasEDeg 4 (a * (b * polyIntOp (c * d))) := fun ha hb hc' hd =>
      hasEDeg_mul ha (hasEDeg_mul hb (hasEDeg_polyIntOp (hasEDeg_mul hc' hd)))
    have hTgt : target 1 < 4 := by simp [target]
    have ht1 := (hRem4L hq_deg hDr_deg hq_deg hDr_deg) target hTgt
    have ht2 := (hRem4L hr_deg hDq_deg hq_deg hDr_deg) target hTgt
    have ht3 := (hRem4L hq_deg hDr_deg hr_deg hDq_deg) target hTgt
    have ht4 := (hRem4L hr_deg hDq_deg hr_deg hDq_deg) target hTgt
    have ht5 := (hRem4R hq_deg (hasEDeg_neg hDr_deg) hq_deg hDr_deg) target hTgt
    have ht6 := (hRem4R hq_deg hDq_deg hr_deg hDr_deg) target hTgt
    have ht7 := (hRem4R hr_deg (hasEDeg_neg hDr_deg) hq_deg hDq_deg) target hTgt
    have ht8 := (hRem4R hr_deg hDq_deg hr_deg hDq_deg) target hTgt
    rw [hL_q0, hL_r0, hLa_q0, hLa_r0] at hc
    simp only [add_mul, sub_mul, mul_add, mul_sub, poly_coeff_add,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul] at hc
    rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8] at hc
    simp only [mul_neg, MvPolynomial.coeff_neg] at hc
    have e1 : (polyE * polyD (rEx 0) : DiffPoly) =
        MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      rw [hDr]; simp only [polyT_def, polyE_def]; ring
    have e2 : (1 * polyE * polyD (qEx 0) : DiffPoly) =
        MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
      rw [hDq]; simp only [polyE_def]; ring
    have e3 : (polyT * polyE * polyD (qEx 0) : DiffPoly) =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      rw [hDq]; simp only [polyT_def, polyE_def]; ring
    have e4 : (qEx 0 * (2 * polyE + polyT * polyE) : DiffPoly) =
        (2 : ℚ) • (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2) +
          MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [qEx, Matrix.cons_val_zero, Algebra.smul_def, map_ofNat, polyT_def, polyE_def]
      ring
    have e5 : (rEx 0 * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [rEx, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    rw [e1, e2, e3, e4, e5] at hc
    simp only [poly_coeff_add, MvPolynomial.coeff_smul, smul_eq_mul, target,
      MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
    norm_num at hc
  · intro i; rw [hSb_dress, pow_one, hLb_pos, evalDiff_del]
  · intro i; rw [hSb_dress, pow_one, hLb_pos, evalDiff_del]

/-- Non-vacuity check instantiating `cbkp_addSymm_eigenfunctions_of_dressing` at `m = 1, k = 3`
on `(qEx, rEx, Sb, gammaEx)`. -/
theorem cbkp_nonvacuity_thm41_inst :
    let Ak := bkpGenerator Lb Mb 1 3
    let dq : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxIterEval polyD polyIntOp qEx rEx 2 (qEx i) +
        cbkpYEval polyD polyIntOp qEx rEx 3 (qEx i) + evalDiff (posPart Ak) (qEx i)
    let dr : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxIterEval polyD polyIntOp qEx rEx 2 (rEx i) +
        cbkpYEval polyD polyIntOp qEx rEx 3 (rEx i) + evalDiff (posPart Ak) (rEx i)
    let dqx : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxAdjIterEval polyD polyIntOp qEx rEx 2 (polyD (qEx i)) -
        cbkpYAdjEval polyD polyIntOp qEx rEx 3 (polyD (qEx i)) -
        evalDiff (formalAdjoint (posPart Ak)) (polyD (qEx i))
    let drx : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxAdjIterEval polyD polyIntOp qEx rEx 2 (polyD (rEx i)) -
        cbkpYAdjEval polyD polyIntOp qEx rEx 3 (polyD (rEx i)) -
        evalDiff (formalAdjoint (posPart Ak)) (polyD (rEx i))
    negPart ((-negPart Ak + Y3b) * Lb - Lb * (-negPart Ak + Y3b)) =
      rankOneOp polyD (dq 0) (polyD (rEx 0)) - rankOneOp polyD (dr 0) (polyD (qEx 0)) +
        rankOneOp polyD (qEx 0) (drx 0) - rankOneOp polyD (rEx 0) (dqx 0) := by
  have h := cbkp_nonvacuity_witness
  have hthm := cbkp_addSymm_eigenfunctions_of_dressing polyD polyIntOp polyD_polyIntOp polyJ
    polyJ_deriv polyJ_int_deriv polyJ_intOp qEx rEx q_ex_mem_polyJ r_ex_mem_polyJ
    h.2.1 h.2.2.1 h.2.2.2.1 ⟨1, rfl⟩
  dsimp only at hthm
  rw [Fin.sum_univ_one] at hthm
  rw [show (2 * 1 + 1 : ℕ) = 3 by rfl] at hthm
  rw [Mb, Y3b]
  exact hthm

end CBKPWitness

section Theorem41Errata

/-- Genuine BKP additional symmetry generator `A_{1,1} = bkpGenerator Lb Mb 1 1`
at `m = 1, k = 1`. -/
@[expose] noncomputable def A11b : polyD.PseudoDiffOperator := bkpGenerator Lb Mb 1 1

/-- Unfolding lemma for `A11b`. -/
theorem A11_b_def : A11b = bkpGenerator Lb Mb 1 1 := rfl

private lemma A11_b_comm : A11b * Lb - Lb * A11b = (-2 : ℚ) • Lb ^ 1 := by
  have h := cbkp_nonvacuity_witness
  have hLM := orlovShulman_comm_lax h.2.1 h.2.2.1
  rw [h.2.2.2.1] at hLM
  rw [A11_b_def, Mb, bkpGenerator_def, pow_one]
  exact bkpGenerator_one_comm_lax hLM ⟨0, rfl⟩

private lemma A11_b_posPart :
    posPart A11b = (2 : ℚ) • (ofCoeff polyD polyT * del polyD) := by
  have hS_pos : posPart Sb = 1 := dressedOp_posPart Lb
  obtain ⟨hM_pos_raw, hM_m1_raw⟩ := orlovShulmanM_coeff_zero_and_neg_one Sb hS_pos polyT
  have hM_eq : orlovShulmanM Sb (ofCoeff polyD polyT) = Mb := by
    change orlovShulmanM Sb gammaEx = Mb
    rfl
  rw [hM_eq] at hM_pos_raw hM_m1_raw
  have hM_pos : posPart Mb = ofCoeff polyD polyT := hM_pos_raw
  have hM_m1 : Mb.coeff (-1) = 0 := hM_m1_raw
  have hM_bdd : ∀ i : ℤ, (0 : ℤ) < i → Mb.coeff i = 0 := fun i hi => by
    have hp := congrArg (fun P => P.coeff i) hM_pos
    rwa [coeff_posPart, ite_eq_left (by omega), coeff_ofCoeff, ite_eq_right (by omega)] at hp
  have hN_Mb_bdd : ∀ i : ℤ, (-2 : ℤ) < i → (negPart Mb).coeff i = 0 := fun i hi => by
    rw [coeff_negPart]
    split_ifs with hlt
    · have him : i = -1 := by omega
      subst him; exact hM_m1
    · rfl
  have hdel_bdd : ∀ i : ℤ, (1 : ℤ) < i → (del polyD).coeff i = 0 := fun i hi => by
    rw [coeff_del, ite_eq_right (by omega)]
  have hN_Lb_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (negPart Lb).coeff i = 0 := fun i hi => by
    rw [coeff_negPart, ite_eq_right (by omega)]
  have h1 : posPart (negPart Mb * del polyD) = 0 := by
    rw [posPart_eq_zero_iff]
    intro i hi
    exact coeff_mul_eq_zero_of_gt hN_Mb_bdd hdel_bdd (by omega)
  have h2 : posPart (Mb * negPart Lb) = 0 := by
    rw [posPart_eq_zero_iff]
    intro i hi
    exact coeff_mul_eq_zero_of_gt hM_bdd hN_Lb_bdd (by omega)
  have hML : posPart (Mb * Lb) = ofCoeff polyD polyT * del polyD := by
    have hM_dec : Mb = gammaEx + negPart Mb := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart Mb
      rw [hM_pos] at h; exact h.symm
    have hL_dec : Lb = del polyD + negPart Lb := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart Lb
      rw [L_b_def, cbkpLax_posPart] at h; exact h.symm
    have hexp : Mb * Lb = gammaEx * del polyD + negPart Mb * del polyD + Mb * negPart Lb := by
      conv_lhs => arg 2; rw [hL_dec]
      rw [mul_add]
      conv_lhs => arg 1; arg 1; rw [hM_dec]
      rw [add_mul, add_assoc]
    have hG_neg : negPart gammaEx = 0 := by
      rw [negPart_eq_zero_iff]
      intro i hi; rw [gamma_ex_def, coeff_ofCoeff, ite_eq_right (by omega)]
    have hGd_pos : posPart (gammaEx * del polyD) = gammaEx * del polyD := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart (gammaEx * del polyD)
      rw [negPart_mul_of_negPart_eq_zero hG_neg negPart_del, add_zero] at h; exact h
    rw [hexp, posPart_add, posPart_add, h1, h2, hGd_pos, add_zero, add_zero, gamma_ex_def]
  rw [A11_b_def, bkpGenerator_def]
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
  rw [neg_one_smul, sub_neg_eq_add, ← two_smul ℚ, posPart_smul, hML]

private lemma evalDiff_A11_b_posPart (f : DiffPoly) :
    evalDiff (posPart A11b) f = (2 : ℚ) • (polyT * polyD f) := by
  have hT_neg : negPart (ofCoeff polyD polyT) = 0 := by
    rw [negPart_eq_zero_iff]; intro i hi; rw [coeff_ofCoeff, ite_eq_right (by omega)]
  rw [A11_b_posPart, evalDiff_smul, evalDiff_mul hT_neg negPart_del, evalDiff_del, evalDiff_ofCoeff]

private lemma evalDiff_formalAdjoint_A11_b_posPart (f : DiffPoly) :
    evalDiff (formalAdjoint (posPart A11b)) f = (-2 : ℚ) • (f + polyT * polyD f) := by
  have hT_neg : negPart (ofCoeff polyD polyT) = 0 := by
    rw [negPart_eq_zero_iff]; intro i hi; rw [coeff_ofCoeff, ite_eq_right (by omega)]
  have hnd_neg : negPart (-del polyD) = 0 := by
    rw [Derivation.PseudoDiffOperator.negPart_neg, negPart_del, neg_zero]
  rw [A11_b_posPart, formalAdjoint_smul, formalAdjoint_mul, formalAdjoint_del,
    formalAdjoint_ofCoeff, evalDiff_smul, evalDiff_mul hnd_neg hT_neg, evalDiff_ofCoeff,
    evalDiff_neg, evalDiff_del, Derivation.leibniz, smul_eq_mul, smul_eq_mul, polyD_T, mul_one]
  simp only [Algebra.smul_def, map_neg, map_ofNat]
  ring

/-- Exact evaluation of `[- (A_{1,1})_-, Lb]_- = [(A_{1,1})_+, Lb]_- + 2 (Lb)_-` at
`m = 1, k = 1, q₀ = E, r₀ = T * E` via `cbkp_addSymm_eigenfunctions`, decomposing the bracket
into its four rank-one terms. -/
theorem cbkp_erratum_bracket_eval :
    negPart (posPart A11b * Lb - Lb * posPart A11b) + (2 : ℚ) • negPart Lb =
      rankOneOp polyD (polyE + (2 : ℚ) • (polyT * polyE)) (polyD (rEx 0)) -
        rankOneOp polyD ((3 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE))
          (polyD (qEx 0)) +
        rankOneOp polyD (qEx 0) ((3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) +
          (2 : ℚ) • (polyT ^ 2 * polyE)) -
        rankOneOp polyD (rEx 0) ((3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE)) := by
  have hY1 : cbkpYOperator polyD polyIntOp qEx rEx 1 = 0 := by simp [cbkpYOperator_def]
  have hYe1 : cbkpYEval polyD polyIntOp qEx rEx 1 (qEx 0) = 0 := by simp [cbkpYEval_def]
  have hYer1 : cbkpYEval polyD polyIntOp qEx rEx 1 (rEx 0) = 0 := by simp [cbkpYEval_def]
  have hYa1 : cbkpYAdjEval polyD polyIntOp qEx rEx 1 (polyD (qEx 0)) = 0 := by
    simp [cbkpYAdjEval_def]
  have hYar1 : cbkpYAdjEval polyD polyIntOp qEx rEx 1 (polyD (rEx 0)) = 0 := by
    simp [cbkpYAdjEval_def]
  have hthm := cbkp_addSymm_eigenfunctions polyD polyIntOp polyD_polyIntOp polyJ polyJ_deriv
    polyJ_int_deriv polyJ_intOp qEx rEx q_ex_mem_polyJ r_ex_mem_polyJ ⟨0, rfl⟩ A11_b_comm
  have hLHS : negPart ((-negPart A11b + cbkpYOperator polyD polyIntOp qEx rEx 1) * Lb -
      Lb * (-negPart A11b + cbkpYOperator polyD polyIntOp qEx rEx 1)) =
      negPart (posPart A11b * Lb - Lb * posPart A11b) + (2 : ℚ) • negPart Lb := by
    rw [hY1, add_zero, cbkp_orig_addSymm_negPart A11_b_comm, pow_one]
  have h201 : 2 * 0 + 1 = 1 := rfl
  simp only [h201, Nat.sub_self, Nat.cast_one, one_smul, cbkpLaxIterEval_zero,
    cbkpLaxAdjIterEval_zero] at hthm
  change negPart ((-negPart A11b + cbkpYOperator polyD polyIntOp qEx rEx 1) * Lb -
      Lb * (-negPart A11b + cbkpYOperator polyD polyIntOp qEx rEx 1)) = _ at hthm
  rw [hLHS, Fin.sum_univ_one, hYe1, hYer1, hYa1, hYar1, add_zero, add_zero, sub_zero, sub_zero,
    evalDiff_A11_b_posPart, evalDiff_A11_b_posPart, evalDiff_formalAdjoint_A11_b_posPart,
    evalDiff_formalAdjoint_A11_b_posPart] at hthm
  have hq : qEx 0 + (2 : ℚ) • (polyT * polyD (qEx 0)) =
      polyE + (2 : ℚ) • (polyT * polyE) := by
    simp [qEx]
  have hr : rEx 0 + (2 : ℚ) • (polyT * polyD (rEx 0)) =
      (3 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      Algebra.smul_def, map_ofNat]
    ring
  have hrx : polyD (rEx 0) - (-2 : ℚ) • (polyD (rEx 0) + polyT * polyD (polyD (rEx 0))) =
      (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      map_add, polyD.map_one_eq_zero, Algebra.smul_def, map_neg, map_ofNat]
    ring
  have hqx : polyD (qEx 0) - (-2 : ℚ) • (polyD (qEx 0) + polyT * polyD (polyD (qEx 0))) =
      (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) := by
    simp only [qEx, Matrix.cons_val_zero, polyD_E, Algebra.smul_def, map_neg, map_ofNat]
    ring
  rw [hq, hr, hrx, hqx] at hthm
  exact hthm

/-- Explicit separation witness at `m = 1, k = 1, q₀ = E, r₀ = T * E, Y₁ = 0`: the flow
coefficient of `∂⁻¹ r_{0,x}` is `q₀ + (A_{1,1})_+(q₀) = E + 2 T E`, differing from
`q₀ - (A_{1,1})_+(q₀) = E - 2 T E`. -/
theorem erratum_thm41_eq412_counterexample :
    qEx 0 + evalDiff (posPart A11b) (qEx 0) = polyE + (2 : ℚ) • (polyT * polyE) ∧
      qEx 0 - evalDiff (posPart A11b) (qEx 0) = polyE - (2 : ℚ) • (polyT * polyE) ∧
      qEx 0 + evalDiff (posPart A11b) (qEx 0) ≠
        qEx 0 - evalDiff (posPart A11b) (qEx 0) := by
  have htrue : qEx 0 + evalDiff (posPart A11b) (qEx 0) =
      polyE + (2 : ℚ) • (polyT * polyE) := by
    rw [evalDiff_A11_b_posPart]; simp [qEx]
  have hprinted : qEx 0 - evalDiff (posPart A11b) (qEx 0) =
      polyE - (2 : ℚ) • (polyT * polyE) := by
    rw [evalDiff_A11_b_posPart]; simp [qEx]
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  intro h
  have hc := congrArg (fun p : DiffPoly => p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
  have h1 : (polyE : DiffPoly) = MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 := by
    rw [polyE_def]; ring
  have h2 : (polyT * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 := by
    rw [polyT_def, polyE_def]; ring
  simp only [poly_coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  rw [h2, h1, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
    MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
  norm_num at hc

/-- Explicit separation witness at `m = 1, k = 1, q₀ = E, r₀ = T * E, Y₁ = 0`: the flow
coefficient of `-r₀ ∂⁻¹` is `q_{0,x} - (A_{1,1})_+^*(q_{0,x}) = 3 E + 2 T E =
D(q₀ + (A_{1,1})_+(q₀))`, differing from `-q_{0,x} + (A_{1,1})_+^*(q_{0,x}) = -(3 E + 2 T E)`. -/
theorem erratum_thm41_eq414_counterexample :
    polyD (qEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (qEx 0)) =
        (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) ∧
      (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) =
        polyD (qEx 0 + evalDiff (posPart A11b) (qEx 0)) ∧
      -polyD (qEx 0) + evalDiff (formalAdjoint (posPart A11b)) (polyD (qEx 0)) =
        -((3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE)) ∧
      polyD (qEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (qEx 0)) ≠
        -polyD (qEx 0) + evalDiff (formalAdjoint (posPart A11b)) (polyD (qEx 0)) := by
  have htrue : polyD (qEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (qEx 0)) =
      (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [qEx, Matrix.cons_val_zero, polyD_E, Algebra.smul_def, map_neg, map_ofNat]
    ring
  have hderiv : (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) =
      polyD (qEx 0 + evalDiff (posPart A11b) (qEx 0)) := by
    rw [evalDiff_A11_b_posPart]
    simp only [qEx, Matrix.cons_val_zero, polyD_E, map_add, Derivation.leibniz, smul_eq_mul,
      polyD_T, Algebra.smul_def, map_ofNat, polyD_two]
    ring
  have hprinted : -polyD (qEx 0) + evalDiff (formalAdjoint (posPart A11b)) (polyD (qEx 0)) =
      -((3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE)) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [qEx, Matrix.cons_val_zero, polyD_E, Algebra.smul_def, map_neg, map_ofNat]
    ring
  refine ⟨htrue, hderiv, hprinted, ?_⟩
  rw [htrue, hprinted]
  intro h
  have hc := congrArg (fun p : DiffPoly => p.coeff (Finsupp.single 0 0 + Finsupp.single 1 1)) h
  have h1 : (polyE : DiffPoly) = MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 := by
    rw [polyE_def]; ring
  have h2 : (polyT * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 := by
    rw [polyT_def, polyE_def]; ring
  simp only [MvPolynomial.coeff_neg, poly_coeff_add, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  rw [h2, h1, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
    MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
  norm_num at hc

/-- Explicit separation witness at `m = 1, k = 1, q₀ = E, r₀ = T * E, Y₁ = 0`: the flow
coefficient of `q₀ ∂⁻¹` is `r_{0,x} - (A_{1,1})_+^*(r_{0,x}) = (3 + 7 T + 2 T^2) E =
D(r₀ + (A_{1,1})_+(r₀))`, differing from `-r_{0,x} - (A_{1,1})_+^*(r_{0,x}) = (1 + 5 T + 2 T^2) E`.
-/
theorem erratum_thm41_eq415_counterexample :
    polyD (rEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (rEx 0)) =
        (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) ∧
      (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) =
        polyD (rEx 0 + evalDiff (posPart A11b) (rEx 0)) ∧
      -polyD (rEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (rEx 0)) =
        polyE + (5 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) ∧
      polyD (rEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (rEx 0)) ≠
        -polyD (rEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (rEx 0)) := by
  have htrue : polyD (rEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (rEx 0)) =
      (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      map_add, polyD.map_one_eq_zero, Algebra.smul_def, map_neg, map_ofNat]
    ring
  have hderiv : (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) =
      polyD (rEx 0 + evalDiff (posPart A11b) (rEx 0)) := by
    rw [evalDiff_A11_b_posPart]
    simp only [rEx, Matrix.cons_val_zero, map_add, Derivation.leibniz, smul_eq_mul, polyD_T,
      polyD_E, polyD.map_one_eq_zero, Algebra.smul_def, map_ofNat, polyD_two]
    ring
  have hprinted : -polyD (rEx 0) - evalDiff (formalAdjoint (posPart A11b)) (polyD (rEx 0)) =
      polyE + (5 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      map_add, polyD.map_one_eq_zero, Algebra.smul_def, map_neg, map_ofNat]
    ring
  refine ⟨htrue, hderiv, hprinted, ?_⟩
  rw [htrue, hprinted]
  intro h
  have hc := congrArg (fun p : DiffPoly => p.coeff (Finsupp.single 0 0 + Finsupp.single 1 1)) h
  have h1 : (polyE : DiffPoly) = MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 := by
    rw [polyE_def]; ring
  have h2 : (polyT * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 := by
    rw [polyT_def, polyE_def]; ring
  have h3 : (polyT ^ 2 * polyE : DiffPoly) = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 := by
    rw [polyT_def, polyE_def]; ring
  simp only [poly_coeff_add, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  rw [h3, h2, h1, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
    MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
    MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
  norm_num at hc

private lemma hasEDeg_add {m : ℕ} {x y : DiffPoly} (hx : HasEDeg m x) (hy : HasEDeg m y) :
    HasEDeg m (x + y) := fun s hs => by
  rw [poly_coeff_add, hx s hs, hy s hs, add_zero]

private lemma hasEDeg_sub {m : ℕ} {x y : DiffPoly} (hx : HasEDeg m x) (hy : HasEDeg m y) :
    HasEDeg m (x - y) := fun s hs => by
  rw [MvPolynomial.coeff_sub, hx s hs, hy s hs, sub_zero]

/-- Explicit sign-separation witness for `negPart (Y3b * Lb - Lb * Y3b)` at
`m = 1, k = 3, q₀ = E, r₀ = T * E` over `(DiffPoly, polyD)`: the `Y₃^*` rank-one contribution
`yTail = q₀ ∂⁻¹ (-Y₃^*(r_{0,x})) - r₀ ∂⁻¹ (-Y₃^*(q_{0,x}))` has nonzero coefficient `-1 / 2` on
`T^0 E^4 ∂⁻¹` (so `yTail ≠ -yTail`), hence `baseTerms + yTail ≠ baseTerms - yTail`. -/
theorem erratum_main844_yk_comm_counterexample :
    let baseTerms :=
      (-2 : ℚ) • negPart (Lb ^ 3) +
      (3 : ℚ) • (rankOneOp polyD (cbkpLaxIterEval polyD polyIntOp qEx rEx 2 (qEx 0))
          (polyD (rEx 0)) -
        rankOneOp polyD (cbkpLaxIterEval polyD polyIntOp qEx rEx 2 (rEx 0))
          (polyD (qEx 0))) +
      (3 : ℚ) • (rankOneOp polyD (qEx 0)
          (cbkpLaxAdjIterEval polyD polyIntOp qEx rEx 2 (polyD (rEx 0))) -
        rankOneOp polyD (rEx 0)
          (cbkpLaxAdjIterEval polyD polyIntOp qEx rEx 2 (polyD (qEx 0)))) +
      (rankOneOp polyD (cbkpYEval polyD polyIntOp qEx rEx 3 (qEx 0)) (polyD (rEx 0)) -
        rankOneOp polyD (cbkpYEval polyD polyIntOp qEx rEx 3 (rEx 0)) (polyD (qEx 0)))
    let yTail :=
      rankOneOp polyD (qEx 0) (-cbkpYAdjEval polyD polyIntOp qEx rEx 3 (polyD (rEx 0))) -
        rankOneOp polyD (rEx 0) (-cbkpYAdjEval polyD polyIntOp qEx rEx 3 (polyD (qEx 0)))
    negPart (Y3b * Lb - Lb * Y3b) = baseTerms + yTail ∧
      yTail ≠ -yTail ∧
      negPart (Y3b * Lb - Lb * Y3b) ≠ baseTerms - yTail := by
  intro baseTerms yTail
  have hcomm := comm_cbkpYOperator_cbkpLax_negPart polyD polyIntOp polyD_polyIntOp polyJ
    polyJ_deriv polyJ_int_deriv polyJ_intOp qEx rEx q_ex_mem_polyJ r_ex_mem_polyJ ⟨1, rfl⟩
  dsimp only at hcomm
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] at hcomm
  rw [show (2 * 1 + 1 : ℕ) = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl] at hcomm
  have h1 : negPart (Y3b * Lb - Lb * Y3b) = baseTerms + yTail := by
    rw [Y3b, L_b_def]; exact hcomm
  have hy_ne : yTail ≠ -yTail := by
    intro heq
    let t4 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 4
    let t3 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 3
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff t4) heq
    dsimp only [yTail] at hc
    rw [coeff_neg, coeff_sub, coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one,
      MvPolynomial.coeff_neg, MvPolynomial.coeff_sub] at hc
    have hr_zero : ∀ f : DiffPoly, (rEx 0 * f).coeff t4 = 0 := fun f => by
      have hmul : rEx 0 * f = MvPolynomial.X 0 * (polyE * f) := by
        simp only [rEx, Matrix.cons_val_zero, polyT_def]; ring
      rw [hmul, MvPolynomial.coeff_X_mul']
      exact ite_eq_right (by simp [t4])
    have hq_shift : ∀ f : DiffPoly, (qEx 0 * f).coeff t4 = f.coeff t3 := fun f => by
      have hmul : qEx 0 * f = MvPolynomial.X 1 * f := by
        simp only [qEx, Matrix.cons_val_zero, polyE_def]
      have h1m : (1 : Fin 2) ∈ t4.support := by simp [t4]
      have hsub : t4 - Finsupp.single (1 : Fin 2) 1 = t3 := by
        ext i; fin_cases i <;> simp [t4, t3]
      rw [hmul, MvPolynomial.coeff_X_mul', ite_eq_left h1m, hsub]
    rw [hr_zero, hq_shift, MvPolynomial.coeff_neg, sub_zero] at hc
    have hq_deg : HasEDeg 1 (qEx 0) := hasEDeg_one_of_mem (q_ex_mem_polyJ 0)
    have hr_deg : HasEDeg 1 (rEx 0) := hasEDeg_one_of_mem (r_ex_mem_polyJ 0)
    have hDq : polyD (qEx 0) = polyE := by simp [qEx]
    have hDr : polyD (rEx 0) = (1 + polyT) * polyE := by
      simp only [rEx, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
      ring
    have hDq_deg : HasEDeg 1 (polyD (qEx 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (q_ex_mem_polyJ 0))
    have hDr_deg : HasEDeg 1 (polyD (rEx 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (r_ex_mem_polyJ 0))
    have hDDq : polyD (polyD (qEx 0)) = polyE := by rw [hDq, polyD_E]
    have hDDr : polyD (polyD (rEx 0)) = (2 + polyT) * polyE := by
      rw [hDr, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, polyD.map_one_eq_zero,
        polyD_T, polyD_E]
      ring
    let R1 := qEx 0 * polyIntOp (polyD (rEx 0) * qEx 0) -
      rEx 0 * polyIntOp (polyD (qEx 0) * qEx 0)
    let R2 := qEx 0 * polyIntOp (polyD (rEx 0) * rEx 0) -
      rEx 0 * polyIntOp (polyD (qEx 0) * rEx 0)
    let R3 := -polyD (rEx 0) * polyIntOp (qEx 0 * polyD (qEx 0)) +
      polyD (qEx 0) * polyIntOp (rEx 0 * polyD (qEx 0))
    let R4 := -polyD (rEx 0) * polyIntOp (qEx 0 * polyD (rEx 0)) +
      polyD (qEx 0) * polyIntOp (rEx 0 * polyD (rEx 0))
    have hR1 : HasEDeg 3 R1 := hasEDeg_sub
      (hasEDeg_mul hq_deg (hasEDeg_polyIntOp (hasEDeg_mul hDr_deg hq_deg)))
      (hasEDeg_mul hr_deg (hasEDeg_polyIntOp (hasEDeg_mul hDq_deg hq_deg)))
    have hR2 : HasEDeg 3 R2 := hasEDeg_sub
      (hasEDeg_mul hq_deg (hasEDeg_polyIntOp (hasEDeg_mul hDr_deg hr_deg)))
      (hasEDeg_mul hr_deg (hasEDeg_polyIntOp (hasEDeg_mul hDq_deg hr_deg)))
    have hR3 : HasEDeg 3 R3 := hasEDeg_add
      (hasEDeg_mul (hasEDeg_neg hDr_deg) (hasEDeg_polyIntOp (hasEDeg_mul hq_deg hDq_deg)))
      (hasEDeg_mul hDq_deg (hasEDeg_polyIntOp (hasEDeg_mul hr_deg hDq_deg)))
    have hR4 : HasEDeg 3 R4 := hasEDeg_add
      (hasEDeg_mul (hasEDeg_neg hDr_deg) (hasEDeg_polyIntOp (hasEDeg_mul hq_deg hDr_deg)))
      (hasEDeg_mul hDq_deg (hasEDeg_polyIntOp (hasEDeg_mul hr_deg hDr_deg)))
    have hL1q : cbkpLaxIterEval polyD polyIntOp qEx rEx 1 (qEx 0) = polyE + R1 := by
      rw [cbkpLaxIterEval_succ, cbkpLaxIterEval_zero, cbkpLaxEval_def, Fin.sum_univ_one]
      conv_lhs => arg 1; rw [hDq]
    have hL1r : cbkpLaxIterEval polyD polyIntOp qEx rEx 1 (rEx 0) =
        (1 + polyT) * polyE + R2 := by
      rw [cbkpLaxIterEval_succ, cbkpLaxIterEval_zero, cbkpLaxEval_def, Fin.sum_univ_one]
      conv_lhs => arg 1; rw [hDr]
    have hLa1q : cbkpLaxAdjIterEval polyD polyIntOp qEx rEx 1 (polyD (qEx 0)) =
        -polyE + R3 := by
      rw [cbkpLaxAdjIterEval_succ, cbkpLaxAdjIterEval_zero, cbkpLaxAdjEval_def,
        Fin.sum_univ_one, hDDq]
    have hLa1r : cbkpLaxAdjIterEval polyD polyIntOp qEx rEx 1 (polyD (rEx 0)) =
        -((2 + polyT) * polyE) + R4 := by
      rw [cbkpLaxAdjIterEval_succ, cbkpLaxAdjIterEval_zero, cbkpLaxAdjEval_def,
        Fin.sum_univ_one, hDDr]
    have ht3 : t3 1 < 5 := by simp [t3]
    have hz1 : (polyD (rEx 0) * polyIntOp (R1 * polyD (rEx 0))).coeff t3 = 0 :=
      hasEDeg_mul hDr_deg (hasEDeg_polyIntOp (hasEDeg_mul hR1 hDr_deg)) t3 ht3
    have hz2 : (polyD (qEx 0) * polyIntOp (R2 * polyD (rEx 0))).coeff t3 = 0 :=
      hasEDeg_mul hDq_deg (hasEDeg_polyIntOp (hasEDeg_mul hR2 hDr_deg)) t3 ht3
    have hz3 : (R4 * polyIntOp (qEx 0 * polyD (rEx 0))).coeff t3 = 0 :=
      hasEDeg_mul hR4 (hasEDeg_polyIntOp (hasEDeg_mul hq_deg hDr_deg)) t3 ht3
    have hz4 : (R3 * polyIntOp (rEx 0 * polyD (rEx 0))).coeff t3 = 0 :=
      hasEDeg_mul hR3 (hasEDeg_polyIntOp (hasEDeg_mul hr_deg hDr_deg)) t3 ht3
    let g1 : DiffPoly := ((1 / 4 : ℚ) • polyE + (1 / 2 : ℚ) • (polyT * polyE)) * polyE
    let g2 : DiffPoly := ((1 / 4 : ℚ) • polyE + (1 / 2 : ℚ) • (polyT * polyE) +
      polyT ^ 2 * polyE) * polyE
    have hg1_mem : g1 ∈ polyJ := polyJ.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton polyE))
    have hg2_mem : g2 ∈ polyJ := polyJ.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton polyE))
    have hg1_4 : (4 : ℚ) • g1 = (polyE + 2 * (polyT * polyE)) * polyE := by
      dsimp only [g1]
      rw [← Algebra.smul_mul_assoc, smul_add, smul_smul, smul_smul]
      norm_num
      simp only [Algebra.smul_def, map_ofNat]
    have hg2_4 : (4 : ℚ) • g2 =
        (polyE + 2 * (polyT * polyE) + 4 * (polyT ^ 2 * polyE)) * polyE := by
      dsimp only [g2]
      rw [← Algebra.smul_mul_assoc, smul_add, smul_add, smul_smul, smul_smul]
      norm_num
      simp only [Algebra.smul_def, map_ofNat]
    have hD_two : polyD (2 : DiffPoly) = 0 := by
      rw [show (2 : DiffPoly) = 1 + 1 by ring, map_add, polyD.map_one_eq_zero, add_zero]
    have hD_four : polyD (4 : DiffPoly) = 0 := by
      rw [show (4 : DiffPoly) = 2 + 2 by ring, map_add, hD_two, add_zero]
    have hg1_D : polyD g1 = (1 + polyT) * polyE ^ 2 := by
      refine (smul_right_inj (by norm_num : (4 : ℚ) ≠ 0)).mp ?_
      rw [← Derivation.map_smul, hg1_4]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, polyD_T, polyD_E, hD_two]
      simp only [Algebra.smul_def, map_ofNat]
      ring
    have hg2_D : polyD g2 = (1 + 3 * polyT + 2 * polyT ^ 2) * polyE ^ 2 := by
      refine (smul_right_inj (by norm_num : (4 : ℚ) ≠ 0)).mp ?_
      rw [← Derivation.map_smul, hg2_4]
      simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_add, polyD_T, polyD_E,
        hD_two, hD_four]
      simp only [Algebra.smul_def, map_ofNat]
      ring
    have hg1_int : polyIntOp ((1 + polyT) * polyE ^ 2) = g1 := by
      rw [← hg1_D, polyJ_int_deriv _ hg1_mem]
    have hg2_int : polyIntOp ((1 + 3 * polyT + 2 * polyT ^ 2) * polyE ^ 2) = g2 := by
      rw [← hg2_D, polyJ_int_deriv _ hg2_mem]
    have hYval : cbkpYAdjEval polyD polyIntOp qEx rEx 3 (polyD (rEx 0)) =
        (polyD (rEx 0) * polyIntOp (R1 * polyD (rEx 0)) -
          polyD (qEx 0) * polyIntOp (R2 * polyD (rEx 0)) -
          R4 * polyIntOp (qEx 0 * polyD (rEx 0)) +
          R3 * polyIntOp (rEx 0 * polyD (rEx 0))) +
        ((1 / 2 : ℚ) • (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3) +
          (3 / 2 : ℚ) • (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 3)) := by
      rw [cbkpYAdjEval_def, ite_eq_right (by decide : ¬ (3 : ℕ) < 3), Fin.sum_univ_one,
        show (3 - 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [show 3 - 2 - 0 = 1 by rfl, show 3 - 2 - 1 = 0 by rfl,
        cbkpLaxIterEval_zero, cbkpLaxAdjIterEval_zero]
      rw [hL1q, hL1r, hLa1q, hLa1r]
      have hsc0 : (2 * ((0 : ℕ) : ℚ) - ((3 - 2 : ℕ) : ℚ)) = (-1 : ℚ) := by norm_num
      have hsc1 : (2 * ((1 : ℕ) : ℚ) - ((3 - 2 : ℕ) : ℚ)) = (1 : ℚ) := by norm_num
      rw [hsc0, hsc1, neg_one_smul, one_smul]
      rw [add_mul polyE R1, add_mul ((1 + polyT) * polyE) R2, polyIntOp.map_add,
        polyIntOp.map_add, mul_add, mul_add,
        show -(-((2 + polyT) * polyE) + R4) = (2 + polyT) * polyE - R4 by ring,
        sub_mul ((2 + polyT) * polyE) R4 (polyIntOp (qEx 0 * polyD (rEx 0))),
        add_mul (-polyE) R3, neg_mul]
      have hq_main : polyD (qEx 0) * polyIntOp ((1 + polyT) * polyE * polyD (rEx 0)) =
          polyE * polyIntOp ((1 + polyT) * polyE * polyD (rEx 0)) := by rw [hDq]
      have ha : ((1 + polyT) * polyE) * polyD (rEx 0) + rEx 0 * polyD (rEx 0) =
          (1 + 3 * polyT + 2 * polyT ^ 2) * polyE ^ 2 := by
        rw [hDr]; simp only [rEx, Matrix.cons_val_zero]; ring
      have hb : polyE * polyD (rEx 0) = (1 + polyT) * polyE ^ 2 := by rw [hDr]; ring
      have hc1 : qEx 0 * polyD (rEx 0) = (1 + polyT) * polyE ^ 2 := by
        rw [hDr]; simp only [qEx, Matrix.cons_val_zero]; ring
      have hcomb : polyE * polyIntOp (((1 + polyT) * polyE) * polyD (rEx 0)) +
          polyE * polyIntOp (rEx 0 * polyD (rEx 0)) = polyE * g2 := by
        rw [← mul_add, ← polyIntOp.map_add, ha, hg2_int]
      have hmain : (polyD (rEx 0) * polyIntOp (polyE * polyD (rEx 0)) +
            (2 + polyT) * polyE * polyIntOp (qEx 0 * polyD (rEx 0))) -
          (polyE * polyIntOp (((1 + polyT) * polyE) * polyD (rEx 0)) +
            polyE * polyIntOp (rEx 0 * polyD (rEx 0))) =
          (1 / 2 : ℚ) • (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3) +
            (3 / 2 : ℚ) • (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 3) := by
        refine (smul_right_inj (by norm_num : (4 : ℚ) ≠ 0)).mp ?_
        rw [hb, hc1, hg1_int, hcomb, hDr]
        simp only [smul_sub, smul_add, ← Algebra.mul_smul_comm]
        rw [hg1_4, hg2_4, smul_smul, smul_smul]
        norm_num
        simp only [Algebra.smul_def, map_ofNat, polyT_def, polyE_def]
        ring
      calc
        _ = (polyD (rEx 0) * polyIntOp (R1 * polyD (rEx 0)) -
              polyD (qEx 0) * polyIntOp (R2 * polyD (rEx 0)) -
              R4 * polyIntOp (qEx 0 * polyD (rEx 0)) +
              R3 * polyIntOp (rEx 0 * polyD (rEx 0))) +
            ((polyD (rEx 0) * polyIntOp (polyE * polyD (rEx 0)) +
                (2 + polyT) * polyE * polyIntOp (qEx 0 * polyD (rEx 0))) -
              (polyE * polyIntOp (((1 + polyT) * polyE) * polyD (rEx 0)) +
                polyE * polyIntOp (rEx 0 * polyD (rEx 0)))) := by
          rw [hq_main]; ring
        _ = _ := by rw [hmain]
    rw [hYval, poly_coeff_add, poly_coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
      hz1, hz2, hz3, hz4, sub_zero, sub_zero, add_zero, zero_add, poly_coeff_add,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul] at hc
    dsimp only [t3] at hc
    rw [MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
      MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
    norm_num at hc
  refine ⟨h1, hy_ne, ?_⟩
  intro hbad
  rw [h1, sub_eq_add_neg] at hbad
  exact hy_ne (add_left_cancel hbad)

end Theorem41Errata

section Lemma32And42Errata

private noncomputable abbrev polyDx : Derivation ℚ DiffPoly DiffPoly :=
  MvPolynomial.pderiv 0

private noncomputable abbrev polyScale : Derivation ℚ DiffPoly DiffPoly :=
  ((4 : ℚ) • polyE) • MvPolynomial.pderiv 1

private noncomputable abbrev constLax : polyDx.PseudoDiffOperator :=
  del polyDx + ofCoeff polyDx polyE * delInv polyDx

private lemma polyDx_T : polyDx polyT = 1 := MvPolynomial.pderiv_X_self 0

private lemma polyDx_E : polyDx polyE = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)

private lemma polyScale_E : polyScale polyE = (4 : ℚ) • polyE := by
  simp only [polyScale, smul_apply, smul_eq_mul, polyE_def, MvPolynomial.pderiv_X_self, mul_one]

private lemma polyScale_comm (a : DiffPoly) : polyScale (polyDx a) = polyDx (polyScale a) := by
  simp only [polyScale, smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.map_smul,
    polyDx_E, smul_zero, mul_zero, add_zero]
  rw [MvPolynomial.pderiv_comm 1 0 a]

private lemma del_bdd : ∀ i : ℤ, (1 : ℤ) < i → (del polyDx).coeff i = 0 := fun _ hi => by
  rw [coeff_del, ite_eq_right (by omega)]

private lemma delInv_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (delInv polyDx).coeff i = 0 := fun _ hi => by
  rw [coeff_delInv, ite_eq_right (by omega)]

private lemma ofCoeff_bdd (a : DiffPoly) :
    ∀ i : ℤ, (0 : ℤ) < i → (ofCoeff polyDx a).coeff i = 0 := fun _ hi => by
  rw [coeff_ofCoeff, ite_eq_right (by omega)]

private lemma coeff_mul_top {P Q : polyDx.PseudoDiffOperator} {a b : ℤ}
    (hP : ∀ i, a < i → P.coeff i = 0) (hQ : ∀ i, b < i → Q.coeff i = 0) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [coeff_mul_eq hP hQ (a + b), show (a + b - (a + b) + 1).toNat = 1 by omega,
    Finset.range_one, Finset.sum_singleton, show a + b - b = a by omega,
    Finset.Icc_self, Finset.sum_singleton]
  simp [genBinom_zero]

private lemma bdd_of_posPart_one {S : polyDx.PseudoDiffOperator} (hS : posPart S = 1) :
    (∀ i, (0 : ℤ) < i → S.coeff i = 0) ∧ S.coeff 0 = 1 :=
  ⟨fun i hi => by
      have hp := congrArg (fun P => P.coeff i) hS
      rwa [coeff_posPart, ite_eq_left (by omega), coeff_one, ite_eq_right (by omega)] at hp,
    by simpa [coeff_posPart, coeff_one] using congrArg (fun P => P.coeff 0) hS⟩

private lemma posPart_dressingInv_eq_one (S : polyDx.PseudoDiffOperator) :
    posPart (dressingInv S) = 1 := by
  ext i
  rw [coeff_posPart, coeff_one]
  by_cases hi : 0 ≤ i
  · have hc := coeff_dressingInv_eq S i (by omega : (-i).toNat ≤ 0)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hc
    rw [ite_eq_left hi, hc, coeff_one]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

private lemma del_comm_ofCoeff_E :
    del polyDx * ofCoeff polyDx polyE = ofCoeff polyDx polyE * del polyDx := by
  rw [del_mul_ofCoeff, polyDx_E, ofCoeff_zero, add_zero]

private lemma delInv_comm_ofCoeff_E :
    delInv polyDx * ofCoeff polyDx polyE = ofCoeff polyDx polyE * delInv polyDx := by
  calc delInv polyDx * ofCoeff polyDx polyE
      = delInv polyDx * (ofCoeff polyDx polyE * del polyDx) * delInv polyDx := by
        rw [mul_assoc, mul_assoc, del_mul_delInv, mul_one]
    _ = delInv polyDx * (del polyDx * ofCoeff polyDx polyE) * delInv polyDx := by
        rw [del_comm_ofCoeff_E]
    _ = ofCoeff polyDx polyE * delInv polyDx := by
        rw [← mul_assoc (delInv polyDx), delInv_mul_del, one_mul]

private lemma constLax_basic :
    constLax = cckpLax polyDx ![(1 / 2 : ℚ) • polyE] ![1] ∧
      constLax = cbkpLax polyDx ![polyE] ![polyT] ∧
      constLax ≠ del polyDx ∧
      constLax ≠ 0 ∧
      mapDerivation polyScale_comm constLax = (4 : ℚ) • (ofCoeff polyDx polyE * delInv polyDx) ∧
      mapDerivation polyScale_comm constLax ≠ 0 ∧
      (ofCoeff polyDx polyT * del polyDx) * constLax -
          constLax * (ofCoeff polyDx polyT * del polyDx) =
        -del polyDx + ofCoeff polyDx polyE * delInv polyDx := by
  have hEdi_m1 : (ofCoeff polyDx polyE * delInv polyDx).coeff (-1) = polyE := by
    simpa using coeff_mul_top (ofCoeff_bdd polyE) delInv_bdd
  have hEdi_bdd : ∀ i, (-1 : ℤ) < i → (ofCoeff polyDx polyE * delInv polyDx).coeff i = 0 :=
    fun _ hi => coeff_mul_eq_zero_of_gt (ofCoeff_bdd polyE) delInv_bdd (by omega)
  have hE_ne : polyE ≠ 0 := MvPolynomial.X_ne_zero 1
  have hδL : mapDerivation polyScale_comm constLax =
      (4 : ℚ) • (ofCoeff polyDx polyE * delInv polyDx) := by
    rw [constLax, map_add, mapDerivation_del, zero_add, mapDerivation_mul, mapDerivation_ofCoeff,
      mapDerivation_delInv, mul_zero, add_zero, polyScale_E, ofCoeff_smul, Algebra.smul_mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, hδL, ?_, ?_⟩
  · rw [cckpLax_def, Fin.sum_univ_one, rankOneOp_def, rankOneOp_def]
    simp only [Matrix.cons_val_zero, ofCoeff_one, mul_one, one_mul, ofCoeff_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, delInv_comm_ofCoeff_E, ← add_smul]
    norm_num
  · rw [cbkpLax_def, Fin.sum_univ_one, rankOneOp_def, rankOneOp_def]
    simp
  · intro h
    have hc := congrArg (fun P => P.coeff (-1)) h
    rw [coeff_add, hEdi_m1, coeff_del, ite_eq_right (by decide), zero_add] at hc
    exact hE_ne hc
  · intro h
    have hc := congrArg (fun P => P.coeff 1) h
    rw [coeff_add, hEdi_bdd 1 (by decide), coeff_del, ite_eq_left rfl, add_zero, coeff_zero] at hc
    exact one_ne_zero hc
  · intro h
    rw [hδL] at h
    have hc := congrArg (fun P => P.coeff (-1)) h
    rw [coeff_smul, hEdi_m1, coeff_zero] at hc
    exact hE_ne ((smul_eq_zero.mp hc).resolve_left (by norm_num))
  · let x := ofCoeff polyDx polyT; let c := ofCoeff polyDx polyE
    let d := del polyDx; let di := delInv polyDx
    have hdx : d * x = x * d + 1 := by rw [del_mul_ofCoeff, polyDx_T, ofCoeff_one]
    have hxd : x * d = d * x - 1 := eq_sub_of_add_eq hdx.symm
    have hxc : x * c = c * x := by rw [← ofCoeff_mul, mul_comm, ofCoeff_mul]
    have h1 : x * d * d - d * (x * d) = -d := by rw [← mul_assoc d x d, hdx]; noncomm_ring
    have h2 : x * d * (c * di) = c * x := by
      calc x * d * (c * di) = x * (d * c) * di := by simp only [mul_assoc]
        _ = (x * c) * (d * di) := by rw [del_comm_ofCoeff_E]; simp only [c, d, mul_assoc]
        _ = c * x := by rw [hxc, del_mul_delInv, mul_one]
    have h3 : c * di * (x * d) = c * x - c * di := by
      rw [hxd, mul_sub, mul_one, mul_assoc c di, ← mul_assoc di d x, delInv_mul_del, one_mul]
    change (x * d) * (d + c * di) - (d + c * di) * (x * d) = -d + c * di
    rw [mul_add, add_mul, h2, h3]
    calc x * d * d + c * x - (d * (x * d) + (c * x - c * di))
        = (x * d * d - d * (x * d)) + c * di := by noncomm_ring
      _ = -d + c * di := by rw [h1]

private lemma constLax_dressed_props {S : polyDx.PseudoDiffOperator}
    (hS : posPart S = 1) (hLS : kpDressedLax S = constLax) :
    let M := orlovShulmanM S (ofCoeff polyDx polyT)
    let Yk := kpDressedLaxInv S ^ 2
    constLax * M - M * constLax = 1 ∧
      posPart (M * constLax) = ofCoeff polyDx polyT * del polyDx ∧
      posPart Yk = 0 ∧ Yk ≠ 0 ∧ Yk.coeff (-2) = 1 ∧ (del polyDx * Yk).coeff (-1) = 1 ∧
      Yk * constLax = constLax * Yk := by
  let x := ofCoeff polyDx polyT; let M := orlovShulmanM S x
  let P := kpDressedLaxInv S; let Yk := P ^ 2
  obtain ⟨hS_bdd, hS0⟩ := bdd_of_posPart_one hS
  obtain ⟨hSi_bdd, hSi0⟩ := bdd_of_posPart_one (posPart_dressingInv_eq_one S)
  have hLM : constLax * M - M * constLax = 1 := by
    rw [← hLS]
    exact orlovShulman_comm_lax hS (by rw [del_mul_ofCoeff, polyDx_T, ofCoeff_one]; abel)
  have hN_bdd : ∀ i, (-1 : ℤ) < i → (negPart S).coeff i = 0 := fun _ hi => by
    rw [coeff_negPart, ite_eq_right (by omega)]
  have hcomm_bdd : ∀ i, (-2 : ℤ) < i → (negPart S * x - x * negPart S).coeff i = 0 := by
    intro i hi; rw [coeff_sub]
    rcases eq_or_lt_of_le (by omega : -1 ≤ i) with rfl | hgt
    · have h1 : (negPart S * x).coeff (-1) = (negPart S).coeff (-1) * polyT := by
        simpa [x] using coeff_mul_top hN_bdd (ofCoeff_bdd polyT)
      have h2 : (x * negPart S).coeff (-1) = polyT * (negPart S).coeff (-1) := by
        simpa [x] using coeff_mul_top (ofCoeff_bdd polyT) hN_bdd
      rw [h1, h2, mul_comm, sub_self]
    · rw [coeff_mul_eq_zero_of_gt hN_bdd (ofCoeff_bdd polyT) (by omega),
        coeff_mul_eq_zero_of_gt (ofCoeff_bdd polyT) hN_bdd (by omega), sub_self]
  have hMx_bdd : ∀ i, (-2 : ℤ) < i → (M - x).coeff i = 0 := by
    have hSe : S = 1 + negPart S := by
      simpa [hS] using (Derivation.PseudoDiffOperator.posPart_add_negPart S).symm
    have hMx : M - x = (negPart S * x - x * negPart S) * dressingInv S := by
      calc M - x = S * x * dressingInv S - x * (S * dressingInv S) := by
            dsimp only [M]; rw [orlovShulmanM_def, mul_dressingInv hS, mul_one]
        _ = (S * x - x * S) * dressingInv S := by noncomm_ring
        _ = (negPart S * x - x * negPart S) * dressingInv S := by
            conv_lhs => arg 1; rw [hSe]
            noncomm_ring
    rw [hMx]; exact fun _ hi => coeff_mul_eq_zero_of_gt hcomm_bdd hSi_bdd (by omega)
  have hM_bdd : ∀ i, (0 : ℤ) < i → M.coeff i = 0 := fun i hi => by
    have := hMx_bdd i (by omega); rwa [coeff_sub, ofCoeff_bdd polyT i hi, sub_zero] at this
  have hEdi_bdd : ∀ i, (-1 : ℤ) < i → (ofCoeff polyDx polyE * delInv polyDx).coeff i = 0 :=
    fun _ hi => coeff_mul_eq_zero_of_gt (ofCoeff_bdd polyE) delInv_bdd (by omega)
  have hML_pos : posPart (M * constLax) = x * del polyDx := by
    have hexp : M * constLax = x * del polyDx + (M - x) * del polyDx +
        M * (ofCoeff polyDx polyE * delInv polyDx) := by dsimp only [constLax]; noncomm_ring
    have hx_neg : negPart x = 0 := by
      rw [negPart_eq_zero_iff]; intro _ hi; rw [coeff_ofCoeff, ite_eq_right (by omega)]
    have hxd_pos : posPart (x * del polyDx) = x * del polyDx := by
      simpa [negPart_mul_of_negPart_eq_zero hx_neg negPart_del] using
        Derivation.PseudoDiffOperator.posPart_add_negPart (x * del polyDx)
    have hp1 : posPart ((M - x) * del polyDx) = 0 := (posPart_eq_zero_iff _).mpr fun _ hi =>
      coeff_mul_eq_zero_of_gt hMx_bdd del_bdd (by omega)
    have hp2 : posPart (M * (ofCoeff polyDx polyE * delInv polyDx)) = 0 :=
      (posPart_eq_zero_iff _).mpr fun _ hi => coeff_mul_eq_zero_of_gt hM_bdd hEdi_bdd (by omega)
    rw [hexp, posPart_add, posPart_add, hxd_pos, hp1, hp2, add_zero, add_zero]
  have hSD_bdd : ∀ i, (-1 : ℤ) < i → (S * delInv polyDx).coeff i = 0 := fun _ hi =>
    coeff_mul_eq_zero_of_gt hS_bdd delInv_bdd (by omega)
  have hP_bdd : ∀ i, (-1 : ℤ) < i → P.coeff i = 0 := fun _ hi => by
    dsimp only [P]; rw [kpDressedLaxInv_def]
    exact coeff_mul_eq_zero_of_gt hSD_bdd hSi_bdd (by omega)
  have hP_m1 : P.coeff (-1) = 1 := by
    have hSD : (S * delInv polyDx).coeff (-1) = 1 := by
      simpa [hS0] using coeff_mul_top hS_bdd delInv_bdd
    simpa [P, kpDressedLaxInv_def, hSD, hSi0] using coeff_mul_top hSD_bdd hSi_bdd
  have hY_bdd : ∀ i, (-2 : ℤ) < i → Yk.coeff i = 0 := fun _ hi => by
    dsimp only [Yk]; rw [pow_two]; exact coeff_mul_eq_zero_of_gt hP_bdd hP_bdd (by omega)
  have hY_m2 : Yk.coeff (-2) = 1 := by simpa [Yk, pow_two, hP_m1] using coeff_mul_top hP_bdd hP_bdd
  have hY_ne0 : Yk ≠ 0 := fun h0 =>
    one_ne_zero (α := DiffPoly) (by simpa [hY_m2] using congrArg (fun Q => Q.coeff (-2)) h0)
  have hdY_m1 : (del polyDx * Yk).coeff (-1) = 1 := by
    simpa [hY_m2] using coeff_mul_top del_bdd hY_bdd
  refine ⟨hLM, hML_pos, (posPart_eq_zero_iff _).mpr fun _ hi => hY_bdd _ (by omega),
    hY_ne0, hY_m2, hdY_m1, ?_⟩
  rw [← hLS]
  calc P ^ 2 * kpDressedLax S = P * (P * kpDressedLax S) := by rw [pow_two, mul_assoc]
    _ = (kpDressedLax S * P) * P := by
        rw [kpDressedLaxInv_mul hS, kpDressedLax_mul_inv hS, mul_one, one_mul]
    _ = kpDressedLax S * P ^ 2 := by rw [pow_two, mul_assoc]

private lemma constLax_flow_eq {Ak Yk : polyDx.PseudoDiffOperator}
    (hAk_comm : Ak * constLax - constLax * Ak = (-2 : ℚ) • constLax ^ 1)
    (hpos_comm : posPart Ak * constLax - constLax * posPart Ak =
      (2 : ℚ) • ((ofCoeff polyDx polyT * del polyDx) * constLax -
        constLax * (ofCoeff polyDx polyT * del polyDx)))
    (hYk_comm : Yk * constLax = constLax * Yk) :
    mapDerivation polyScale_comm constLax =
      (-negPart Ak + Yk) * constLax - constLax * (-negPart Ak + Yk) := by
  have hneg : -negPart Ak = posPart Ak - Ak := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart Ak
    calc -negPart Ak = posPart Ak - (posPart Ak + negPart Ak) := by abel
      _ = posPart Ak - Ak := by rw [h]
  have hbr : (-negPart Ak + Yk) * constLax - constLax * (-negPart Ak + Yk) =
      (posPart Ak * constLax - constLax * posPart Ak) - (Ak * constLax - constLax * Ak) +
        (Yk * constLax - constLax * Yk) := by rw [hneg]; noncomm_ring
  rw [constLax_basic.2.2.2.2.1, hbr, hpos_comm, constLax_basic.2.2.2.2.2.2, hAk_comm, pow_one,
    hYk_comm, sub_self, add_zero]
  dsimp only [constLax]; module

/-- Separation witness on `(DiffPoly, ∂_T)` with `L = ∂ + E ∂⁻¹ = cckpLax ∂_T ![(1/2) E] ![1]`
showing that `[-L, Yk^* + Yk] = 0` alone does not force `Yk^* = -Yk`: with a genuine CKP Sato
dressing `S` (`S^* = S⁻¹`), `M = S T S⁻¹`, nonzero `Ak = ckpGenerator L M 1 1`, `Yk = L⁻²`, and
the nontrivial coefficientwise derivation `δstar = mapDerivation (4 E ∂_E)`, all standing
symmetry-flow and `cckpYOperator_constraint_of_flow` hypotheses hold, yet
`formalAdjoint Yk ≠ -Yk`. -/
theorem erratum_lemma32_ckp_counterexample :
    let D : Derivation ℚ DiffPoly DiffPoly := MvPolynomial.pderiv 0
    let δ : Derivation ℚ DiffPoly DiffPoly := ((4 : ℚ) • polyE) • MvPolynomial.pderiv 1
    let L : D.PseudoDiffOperator := del D + ofCoeff D polyE * delInv D
    ∃ (hcomm : ∀ a : DiffPoly, δ (D a) = D (δ a)) (S : D.PseudoDiffOperator),
      let δstar := mapDerivation (D := D) hcomm
      let M := orlovShulmanM S (ofCoeff D polyT)
      let Ak := ckpGenerator L M 1 1
      let Yk := kpDressedLaxInv S ^ 2
      L = cckpLax D ![(1 / 2 : ℚ) • polyE] ![1] ∧ L ≠ del D ∧
      posPart S = 1 ∧ kpDressedLax S = L ∧ formalAdjoint S = dressingInv S ∧
      L * M - M * L = 1 ∧ formalAdjoint L = -L ∧ formalAdjoint M = M ∧
      Ak ≠ 0 ∧ Ak * L - L * Ak = (-2 : ℚ) • L ^ 1 ∧ formalAdjoint Ak = -Ak ∧
      posPart Yk = 0 ∧ Yk ≠ 0 ∧
      δstar (del D) = 0 ∧
      (∀ P : D.PseudoDiffOperator, δstar (posPart P) = posPart (δstar P)) ∧
      (∀ P : D.PseudoDiffOperator, δstar (formalAdjoint P) = formalAdjoint (δstar P)) ∧
      δstar L ≠ 0 ∧ δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk) ∧
      δstar (formalAdjoint L) = -δstar L ∧
      (-L) * (formalAdjoint Yk + Yk) - (formalAdjoint Yk + Yk) * (-L) = 0 ∧
      formalAdjoint Yk ≠ -Yk := by
  obtain ⟨hL_cckp, _, hL_ne_del, hL_ne0, _, hδL_ne0, _⟩ := constLax_basic
  have hL_adj : formalAdjoint constLax = -constLax := by
    rw [hL_cckp]; exact cckpLax_formalAdjoint polyDx _ _
  obtain ⟨S, hS_pos, hLS, hS_adj⟩ := exists_constLax_ckp_dressing
  have hSi_adj : formalAdjoint (dressingInv S) = S := by
    rw [← hS_adj, formalAdjoint_formalAdjoint]
  obtain ⟨hLM, hML_pos, hY_pos, hY_ne0, hY_m2, _, hY_comm⟩ := constLax_dressed_props hS_pos hLS
  let δstar := mapDerivation (D := polyDx) polyScale_comm
  let M := orlovShulmanM S (ofCoeff polyDx polyT)
  let Ak := ckpGenerator constLax M 1 1
  let Yk := kpDressedLaxInv S ^ 2
  have hM_adj : formalAdjoint M = M := by
    dsimp only [M]
    rw [orlovShulmanM_def, formalAdjoint_mul, formalAdjoint_mul, hSi_adj, hS_adj,
      formalAdjoint_ofCoeff, mul_assoc]
  have hAk_comm : Ak * constLax - constLax * Ak = (-2 : ℚ) • constLax ^ 1 :=
    ckpGenerator_one_comm_lax hLM ⟨0, rfl⟩
  have hAk_ne0 : Ak ≠ 0 := fun h0 => by
    rw [h0, zero_mul, mul_zero, sub_self, pow_one] at hAk_comm
    exact hL_ne0 ((smul_eq_zero.mp hAk_comm.symm).resolve_left (by norm_num))
  have hAk_adj : formalAdjoint Ak = -Ak := ckpGenerator_formalAdjoint hL_adj hM_adj 1 1
  have hAk_pos : posPart Ak = (2 : ℚ) • (ofCoeff polyDx polyT * del polyDx) + 1 := by
    have hLMe : constLax * M = M * constLax + 1 := eq_add_of_sub_eq' hLM
    have hAe : Ak = (2 : ℚ) • (M * constLax) + 1 := by
      rw [show Ak = ckpGenerator constLax M 1 1 from rfl, ckpGenerator_def, pow_one, pow_one,
        pow_one, neg_one_smul, sub_neg_eq_add, hLMe, two_smul]; abel
    rw [hAe, posPart_add, posPart_smul, hML_pos, posPart_one]
  have hLstar : δstar constLax = (-negPart Ak + Yk) * constLax - constLax * (-negPart Ak + Yk) :=
    constLax_flow_eq hAk_comm (by
      rw [hAk_pos, add_mul, mul_add constLax, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub]; abel) hY_comm
  have hδL_adj : δstar (formalAdjoint constLax) = -δstar constLax := by rw [hL_adj, map_neg]
  have hP_adj : formalAdjoint (kpDressedLaxInv S) = -kpDressedLaxInv S := by
    rw [kpDressedLaxInv_def, formalAdjoint_mul, formalAdjoint_mul, hSi_adj, hS_adj,
      formalAdjoint_delInv]; noncomm_ring
  have hY_ne : formalAdjoint Yk ≠ -Yk := fun hbad => by
    have hYa : formalAdjoint Yk = Yk := by
      dsimp only [Yk]; rw [pow_two, formalAdjoint_mul, hP_adj, neg_mul_neg]
    have h0 : (2 : ℚ) • Yk = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hYa.symm.trans hbad)
    have hc := congrArg (fun Q => Q.coeff (-2)) h0
    rw [coeff_smul, hY_m2, coeff_zero] at hc
    exact one_ne_zero ((smul_eq_zero.mp hc).resolve_left (by norm_num))
  exact ⟨polyScale_comm, S, hL_cckp, hL_ne_del, hS_pos, hLS, hS_adj, hLM, hL_adj, hM_adj, hAk_ne0,
    hAk_comm, hAk_adj, hY_pos, hY_ne0, mapDerivation_del polyScale_comm,
    mapDerivation_posPart polyScale_comm, mapDerivation_formalAdjoint polyScale_comm, hδL_ne0,
    hLstar, hδL_adj, cckpYOperator_constraint_of_flow hL_adj hAk_adj hLstar
      (mapDerivation_formalAdjoint polyScale_comm constLax) hδL_adj, hY_ne⟩

/-- Separation witness on `(DiffPoly, ∂_T)` with `L = ∂ + E ∂⁻¹ = cbkpLax ∂_T ![E] ![T]` showing
that the BKP commutant condition alone does not force `Yk^* ∂ = -∂ Yk`: with a genuine BKP Sato
dressing `S` (`S^* = ∂ S⁻¹ ∂⁻¹`), `M = S T S⁻¹`, nonzero `Ak = bkpGenerator L M 1 1`, `Yk = L⁻²`,
and the nontrivial coefficientwise derivation `δstar = mapDerivation (4 E ∂_E)`, all standing
symmetry-flow and `cbkpYOperator_constraint_of_flow` hypotheses hold, yet
`formalAdjoint Yk * ∂ ≠ -∂ Yk`. -/
theorem erratum_lemma42_bkp_counterexample :
    let D : Derivation ℚ DiffPoly DiffPoly := MvPolynomial.pderiv 0
    let δ : Derivation ℚ DiffPoly DiffPoly := ((4 : ℚ) • polyE) • MvPolynomial.pderiv 1
    let L : D.PseudoDiffOperator := del D + ofCoeff D polyE * delInv D
    ∃ (hcomm : ∀ a : DiffPoly, δ (D a) = D (δ a)) (S : D.PseudoDiffOperator),
      let δstar := mapDerivation (D := D) hcomm
      let M := orlovShulmanM S (ofCoeff D polyT)
      let Ak := bkpGenerator L M 1 1
      let Yk := kpDressedLaxInv S ^ 2
      L = cbkpLax D ![polyE] ![polyT] ∧ L ≠ del D ∧
      posPart S = 1 ∧ kpDressedLax S = L ∧
      formalAdjoint S = del D * dressingInv S * delInv D ∧
      L * M - M * L = 1 ∧ formalAdjoint L * del D = -del D * L ∧
      formalAdjoint M = del D * kpDressedLaxInv S * M * L * delInv D ∧
      Ak ≠ 0 ∧ Ak * L - L * Ak = (-2 : ℚ) • L ^ 1 ∧
      formalAdjoint Ak * del D = -del D * Ak ∧
      formalAdjoint (negPart Ak) * del D = -del D * negPart Ak ∧
      posPart Yk = 0 ∧ Yk ≠ 0 ∧
      δstar (del D) = 0 ∧
      (∀ P : D.PseudoDiffOperator, δstar (posPart P) = posPart (δstar P)) ∧
      (∀ P : D.PseudoDiffOperator, δstar (formalAdjoint P) = formalAdjoint (δstar P)) ∧
      δstar L ≠ 0 ∧ δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk) ∧
      δstar (formalAdjoint L) * del D = -del D * δstar L ∧
      formalAdjoint L * (formalAdjoint Yk * del D + del D * Yk) +
        (formalAdjoint Yk * del D + del D * Yk) * L = 0 ∧
      formalAdjoint Yk * del D ≠ -del D * Yk := by
  obtain ⟨_, hL_cbkp, hL_ne_del, hL_ne0, _, hδL_ne0, _⟩ := constLax_basic
  have hL_adj : formalAdjoint constLax * del polyDx = -del polyDx * constLax := by
    rw [hL_cbkp]; exact cbkpLax_formalAdjoint polyDx _ _
  let d := del polyDx; let di := delInv polyDx
  obtain ⟨S, hS_pos, hLS, hS_adj⟩ := exists_constLax_bkp_dressing
  change kpDressedLax S = constLax at hLS
  have hSi_adj : formalAdjoint (dressingInv S) = d * S * di := by
    have h1 := congrArg formalAdjoint hS_adj
    rw [formalAdjoint_formalAdjoint, formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_del,
      formalAdjoint_delInv] at h1
    calc formalAdjoint (dressingInv S)
        = (d * di) * formalAdjoint (dressingInv S) * (d * di) := by
          rw [del_mul_delInv, one_mul, mul_one]
      _ = d * (-di * (formalAdjoint (dressingInv S) * -d)) * di := by noncomm_ring
      _ = d * S * di := by rw [← h1]
  obtain ⟨hLM, hML_pos, hY_pos, hY_ne0, _, hdY_m1, hY_comm⟩ := constLax_dressed_props hS_pos hLS
  let δstar := mapDerivation (D := polyDx) polyScale_comm
  let M := orlovShulmanM S (ofCoeff polyDx polyT)
  let Ak := bkpGenerator constLax M 1 1
  let Yk := kpDressedLaxInv S ^ 2
  have hM_adj : formalAdjoint M = d * kpDressedLaxInv S * M * constLax * di := by
    rw [← hLS]; dsimp only [M]
    rw [orlovShulmanM_def, formalAdjoint_mul, formalAdjoint_mul, hS_adj, hSi_adj,
      formalAdjoint_ofCoeff, kpDressedLax_def, kpDressedLaxInv_def]
    simp only [mul_assoc]
    rw [← mul_assoc (dressingInv S) S, dressingInv_mul hS_pos, one_mul,
      ← mul_assoc (dressingInv S) S, dressingInv_mul hS_pos, one_mul]
  have hAk_comm : Ak * constLax - constLax * Ak = (-2 : ℚ) • constLax ^ 1 := by
    dsimp only [Ak]; rw [bkpGenerator_def, pow_one]; exact bkpGenerator_one_comm_lax hLM ⟨0, rfl⟩
  have hAk_ne0 : Ak ≠ 0 := fun h0 => by
    rw [h0, zero_mul, mul_zero, sub_self, pow_one] at hAk_comm
    exact hL_ne0 ((smul_eq_zero.mp hAk_comm.symm).resolve_left (by norm_num))
  have hLL1 : constLax * kpDressedLaxInv S = 1 := hLS ▸ kpDressedLax_mul_inv hS_pos
  have hLL2 : kpDressedLaxInv S * constLax = 1 := hLS ▸ kpDressedLaxInv_mul hS_pos
  have hAk_adj : formalAdjoint Ak * d = -d * Ak :=
    (bkp_formalAdjoint_eq_iff Ak).mp
      (bkpGenerator_formalAdjoint hLL1 hLL2 ((bkp_formalAdjoint_eq_iff _).mpr hL_adj)
        hM_adj 1 le_rfl)
  have hAk_neg : formalAdjoint (negPart Ak) * d = -d * negPart Ak :=
    bkp_negPart_formalAdjoint hAk_adj
  have hAk_pos : posPart Ak = (2 : ℚ) • (ofCoeff polyDx polyT * d) := by
    dsimp only [Ak]; rw [bkpGenerator_def]
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
    rw [neg_one_smul, sub_neg_eq_add, ← two_smul ℚ, posPart_smul, hML_pos]
  have hLstar : δstar constLax = (-negPart Ak + Yk) * constLax - constLax * (-negPart Ak + Yk) :=
    constLax_flow_eq hAk_comm (by
      rw [hAk_pos, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]) hY_comm
  have hδL_adj : δstar (formalAdjoint constLax) * d = -d * δstar constLax := by
    have h := congrArg δstar hL_adj
    simpa [δstar, d, mapDerivation_mul, mapDerivation_del, map_neg] using h
  have hP_adj : formalAdjoint (kpDressedLaxInv S) * d = -d * kpDressedLaxInv S := by
    rw [kpDressedLaxInv_def, formalAdjoint_mul, formalAdjoint_mul, hSi_adj, hS_adj,
      formalAdjoint_delInv]
    simp only [d, di, mul_neg, neg_mul, mul_assoc, delInv_mul_del, mul_one]
    rw [← mul_assoc (delInv polyDx) (del polyDx), delInv_mul_del, one_mul]
  have hY_ne : formalAdjoint Yk * d ≠ -d * Yk := fun hbad => by
    have hYa : formalAdjoint Yk * d = d * Yk := by
      dsimp only [Yk]
      rw [pow_two, formalAdjoint_mul, mul_assoc, hP_adj, neg_mul, mul_neg, ← mul_assoc, hP_adj]
      noncomm_ring
    have h0 : (2 : ℚ) • (d * Yk) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (by rw [← neg_mul]; exact hYa.symm.trans hbad)
    have hc := congrArg (fun Q => Q.coeff (-1)) h0
    rw [coeff_smul, hdY_m1, coeff_zero] at hc
    exact one_ne_zero ((smul_eq_zero.mp hc).resolve_left (by norm_num))
  exact ⟨polyScale_comm, S, hL_cbkp, hL_ne_del, hS_pos, hLS, hS_adj, hLM, hL_adj, hM_adj, hAk_ne0,
    hAk_comm, hAk_adj, hAk_neg, hY_pos, hY_ne0, mapDerivation_del polyScale_comm,
    mapDerivation_posPart polyScale_comm, mapDerivation_formalAdjoint polyScale_comm, hδL_ne0,
    hLstar, hδL_adj, cbkpYOperator_constraint_of_flow hL_adj hAk_neg hLstar
      (mapDerivation_formalAdjoint polyScale_comm constLax) hδL_adj, hY_ne⟩

end Lemma32And42Errata

end Papers.arxiv_1007_2701

end
