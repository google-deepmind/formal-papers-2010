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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses and Sign Counterexamples

This module constructs explicit joint non-vacuity witnesses and counterexamples on the bivariate
polynomial differential algebra `(DiffPoly, polyD)` from `DiffPolyDressing.lean`, using standard
Lean axioms.

## Main declarations

- `cckp_nonvacuity_witness` and `cckp_nonvacuity_thm31_inst`: joint non-vacuity witness at
  `m = 1, k = 3` (`q₀ = E, r₀ = T * E`) for the constrained CKP dressing, Orlov–Shulman,
  `t₁`-flow, and eigenfunction flow hypotheses (`L_c ≠ ∂`, `Y_{3,c} ≠ 0`).
- `cbkp_nonvacuity_witness` and `cbkp_nonvacuity_thm41_inst`: joint non-vacuity witness at
  `m = 1, k = 3` (`q₀ = E, r₀ = T * E`) for the constrained BKP dressing, Orlov–Shulman,
  `t₁`-flow, and eigenfunction flow hypotheses (`L_b ≠ ∂`, `Y_{3,b} ≠ 0`).
- `cbkp_erratum_bracket_eval`, `erratum_thm41_eq412_counterexample`,
  `erratum_thm41_eq414_counterexample`, and `erratum_thm41_eq415_counterexample`: explicit
  cBKP counterexamples at `m = 1, k = 1` with `A_{1,1} = bkpGenerator L_b M_b 1 1`.
- `erratum_main844_yk_comm_counterexample`: explicit `k = 3` cBKP counterexample separating
  `negPart (Y3_b * L_b - L_b * Y3_b)` from the opposite outer sign on the `Y₃^*` tail.
- `erratum_lemma32_ckp_counterexample` and `erratum_lemma42_bkp_counterexample`: explicit
  separation witnesses (`Y_k = Y_{3,c} + L_c⁻²` and `Y_k = L_b⁻²`) satisfying the commutant
  reduction conditions while falsifying `Y_k^* = -Y_k` and `Y_k^* ∂ = -∂ Y_k`.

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
@[expose] noncomputable def q_ex : Fin 1 → DiffPoly := ![polyE]

/-- Shared test eigenfunction `r₀ = T * E` inside `polyJ`. -/
@[expose] noncomputable def r_ex : Fin 1 → DiffPoly := ![polyT * polyE]

private lemma q_ex_mem_polyJ (i : Fin 1) : q_ex i ∈ polyJ := by
  fin_cases i; exact Ideal.subset_span (Set.mem_singleton polyE)

private lemma r_ex_mem_polyJ (i : Fin 1) : r_ex i ∈ polyJ := by
  fin_cases i; exact polyJ.mul_mem_left polyT (Ideal.subset_span (Set.mem_singleton polyE))

/-- Orlov–Shulman coordinate operator `Γ = T`. -/
@[expose] noncomputable def gamma_ex : polyD.PseudoDiffOperator := ofCoeff polyD polyT

/-- Unfolding lemma for `gamma_ex`. -/
theorem gamma_ex_def : gamma_ex = ofCoeff polyD polyT := rfl

private lemma gamma_ex_comm_del : gamma_ex * del polyD - del polyD * gamma_ex = -1 := by
  rw [gamma_ex_def, del_mul_ofCoeff, polyD_T, ofCoeff_one]; abel

private lemma gamma_ex_t1_flow :
    mapDerivation (δ := polyD) (fun _ => rfl) gamma_ex =
      del polyD ^ (2 * 0 + 1) * gamma_ex - gamma_ex * del polyD ^ (2 * 0 + 1) := by
  rw [gamma_ex_def, mapDerivation_ofCoeff, polyD_T, ofCoeff_one, mul_zero, zero_add, pow_one,
    del_mul_ofCoeff, polyD_T, ofCoeff_one]
  abel

/-- Constrained CKP Lax operator `L_c = ∂ + E ∂⁻¹ (T E) + (T E) ∂⁻¹ E`. -/
@[expose] noncomputable def L_c : polyD.PseudoDiffOperator := cckpLax polyD q_ex r_ex

/-- Unfolding lemma for `L_c`. -/
theorem L_c_def : L_c = cckpLax polyD q_ex r_ex := rfl

/-- Genuine Sato dressing operator `S_c = 1 + S_{c,-}` for `L_c`. -/
noncomputable def S_c : polyD.PseudoDiffOperator := dressedOp L_c

/-- Orlov–Shulman operator `M_c = S_c Γ S_c⁻¹`. -/
noncomputable def M_c : polyD.PseudoDiffOperator := orlovShulmanM S_c gamma_ex

/-- Constrained CKP third symmetry correction operator `Y_{3,c}` at `q_ex, r_ex`. -/
noncomputable def Y3_c : polyD.PseudoDiffOperator :=
  cckpYOperator polyD
    (fun j i => cckpLaxIterEval polyD polyIntOp q_ex r_ex j (q_ex i))
    (fun j i => cckpLaxIterEval polyD polyIntOp q_ex r_ex j (r_ex i))
    (fun j i => cckpLaxAdjIterEval polyD polyIntOp q_ex r_ex j (q_ex i))
    (fun j i => cckpLaxAdjIterEval polyD polyIntOp q_ex r_ex j (r_ex i)) 3

private lemma cckpLax_coeff_mem_polyJ (i : ℤ) (hi : i < 0) : L_c.coeff i ∈ polyJ := by
  have hneg : L_c.coeff i = (negPart L_c).coeff i := by rw [coeff_negPart, ite_eq_left hi]
  rw [hneg, L_c_def, cckpLax_negPart, Fin.sum_univ_one, coeff_add]
  have hr1 : OpCoeffInJ (rankOneOp polyD (q_ex 0) (r_ex 0)) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (q_ex_mem_polyJ 0)) _) _
  have hr2 : OpCoeffInJ (rankOneOp polyD (r_ex 0) (q_ex 0)) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (r_ex_mem_polyJ 0)) _) _
  exact polyJ.add_mem (hr1 i) (hr2 i)

/-- Joint non-vacuity satisfiability witness for the constrained CKP hierarchy at `m = 1, k = 3`
with `q₀ = E, r₀ = T * E` on `ℚ[T, E]`, realizing dressing, Orlov–Shulman, `t₁`-flow, and CKP
symmetry conditions simultaneously on non-trivial operators (`L_c ≠ ∂`, `Y_{3,c} ≠ 0`). -/
theorem cckp_nonvacuity_witness :
    L_c ≠ del polyD ∧
      posPart S_c = 1 ∧
      gamma_ex * del polyD - del polyD * gamma_ex = -1 ∧
      kpDressedLax S_c = L_c ∧
      formalAdjoint L_c = -L_c ∧
      formalAdjoint M_c = M_c ∧
      posPart Y3_c = 0 ∧
      formalAdjoint Y3_c = -Y3_c ∧
      Y3_c ≠ 0 ∧
      mapDerivation (δ := polyD) (fun _ => rfl) S_c =
        -negPart (kpDressedLax S_c ^ (2 * 0 + 1)) * S_c ∧
      mapDerivation (δ := polyD) (fun _ => rfl) gamma_ex =
        del polyD ^ (2 * 0 + 1) * gamma_ex - gamma_ex * del polyD ^ (2 * 0 + 1) ∧
      (∀ i : Fin 1,
        polyD (q_ex i) = evalDiff (posPart (kpDressedLax S_c ^ (2 * 0 + 1))) (q_ex i)) ∧
      (∀ i : Fin 1,
        polyD (r_ex i) = evalDiff (posPart (kpDressedLax S_c ^ (2 * 0 + 1))) (r_ex i)) := by
  have hLc_pos : posPart L_c = del polyD := cckpLax_posPart polyD q_ex r_ex
  have hSc_pos : posPart S_c = 1 := dressedOp_posPart L_c
  have hSc_dress : kpDressedLax S_c = L_c := kpDressedLax_dressedOp hLc_pos
  have hSc_adj : formalAdjoint S_c = dressingInv S_c :=
    dressedOp_ckp_formalAdjoint hLc_pos cckpLax_coeff_mem_polyJ
      (cckpLax_formalAdjoint polyD q_ex r_ex)
  have hScinv_adj : formalAdjoint (dressingInv S_c) = S_c := by
    rw [← hSc_adj, formalAdjoint_formalAdjoint]
  have hMc_adj : formalAdjoint M_c = M_c := by
    change formalAdjoint (orlovShulmanM S_c gamma_ex) = orlovShulmanM S_c gamma_ex
    rw [orlovShulmanM_def, formalAdjoint_mul, formalAdjoint_mul, hScinv_adj, hSc_adj,
      gamma_ex_def, formalAdjoint_ofCoeff]
    simp only [mul_assoc]
  refine ⟨?_, hSc_pos, gamma_ex_comm_del, hSc_dress, cckpLax_formalAdjoint polyD q_ex r_ex,
    hMc_adj, cckpYOperator_posPart polyD _ _ _ _ 3,
    cckpYOperator_formalAdjoint_eval polyD polyIntOp q_ex r_ex ⟨1, rfl⟩, ?_,
    dressedOp_t1_flow hLc_pos, gamma_ex_t1_flow, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun P : polyD.PseudoDiffOperator =>
      (P.coeff (-1)).coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) h
    have hL1 : (L_c.coeff (-1)).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 2 := by
      have hm : L_c.coeff (-1) = (negPart L_c).coeff (-1) := by
        rw [coeff_negPart, ite_eq_left (by decide)]
      rw [hm, L_c_def, cckpLax_negPart, Fin.sum_univ_one, coeff_add, coeff_rankOneOp_neg_one,
        coeff_rankOneOp_neg_one]
      have hval : q_ex 0 * r_ex 0 + r_ex 0 * q_ex 0 =
          (2 : ℚ) • (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 : DiffPoly) := by
        simp only [q_ex, r_ex, Matrix.cons_val_zero, Algebra.smul_def, map_ofNat,
          polyT_def, polyE_def]
        ring
      rw [hval, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
      norm_num
    rw [hL1, coeff_del, ite_eq_right (by decide), poly_coeff_zero] at hc
    norm_num at hc
  · intro h
    let target : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 2
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff target) h
    have hY_def : Y3_c =
        (-1 : ℚ) • (rankOneOp polyD (cckpLaxEval polyD polyIntOp q_ex r_ex (q_ex 0)) (r_ex 0) +
            rankOneOp polyD (cckpLaxEval polyD polyIntOp q_ex r_ex (r_ex 0)) (q_ex 0)) +
          (1 : ℚ) • (rankOneOp polyD (q_ex 0)
              (cckpLaxAdjEval polyD polyIntOp q_ex r_ex (r_ex 0)) +
            rankOneOp polyD (r_ex 0) (cckpLaxAdjEval polyD polyIntOp q_ex r_ex (q_ex 0))) := by
      rw [Y3_c, cckpYOperator_def, ite_eq_right (by decide : ¬ (3 : ℕ) < 3), Fin.sum_univ_one,
        show (3 - 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hY_def, coeff_add, coeff_smul, coeff_smul, coeff_add, coeff_add,
      coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one,
      coeff_rankOneOp_neg_one, coeff_zero, poly_coeff_zero] at hc
    have hq_deg : HasEDeg 1 (q_ex 0) := hasEDeg_one_of_mem (q_ex_mem_polyJ 0)
    have hr_deg : HasEDeg 1 (r_ex 0) := hasEDeg_one_of_mem (r_ex_mem_polyJ 0)
    have hDr : polyD (r_ex 0) = (1 + polyT) * polyE := by
      simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
      ring
    have hDq : polyD (q_ex 0) = polyE := by simp [q_ex]
    have hL_q0 : cckpLaxEval polyD polyIntOp q_ex r_ex (q_ex 0) = polyE +
        (q_ex 0 * polyIntOp (r_ex 0 * q_ex 0) + r_ex 0 * polyIntOp (q_ex 0 * q_ex 0)) := by
      rw [cckpLaxEval_def, Fin.sum_univ_one, hDq]
    have hL_r0 : cckpLaxEval polyD polyIntOp q_ex r_ex (r_ex 0) = (1 + polyT) * polyE +
        (q_ex 0 * polyIntOp (r_ex 0 * r_ex 0) + r_ex 0 * polyIntOp (q_ex 0 * r_ex 0)) := by
      rw [cckpLaxEval_def, Fin.sum_univ_one, hDr]
    have hLa_q0 : cckpLaxAdjEval polyD polyIntOp q_ex r_ex (q_ex 0) = -polyE -
        (r_ex 0 * polyIntOp (q_ex 0 * q_ex 0) + q_ex 0 * polyIntOp (r_ex 0 * q_ex 0)) := by
      rw [cckpLaxAdjEval_def, Fin.sum_univ_one, hDq]
    have hLa_r0 : cckpLaxAdjEval polyD polyIntOp q_ex r_ex (r_ex 0) = -((1 + polyT) * polyE) -
        (r_ex 0 * polyIntOp (q_ex 0 * r_ex 0) + q_ex 0 * polyIntOp (r_ex 0 * r_ex 0)) := by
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
    have e1 : (polyE * r_ex 0 : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [r_ex, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    have e2 : (1 * polyE * q_ex 0 : DiffPoly) = MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
      simp only [q_ex, Matrix.cons_val_zero, polyE_def]; ring
    have e3 : (polyT * polyE * q_ex 0 : DiffPoly) =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [q_ex, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    have e4 : (q_ex 0 * (1 * polyE + polyT * polyE) : DiffPoly) =
        MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [q_ex, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    have e5 : (r_ex 0 * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [r_ex, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    rw [e1, e2, e3, e4, e5, poly_coeff_add, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
      MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
    norm_num at hc
  · intro i; rw [hSc_dress, pow_one, hLc_pos, evalDiff_del]
  · intro i; rw [hSc_dress, pow_one, hLc_pos, evalDiff_del]

/-- Non-vacuity check instantiating `cckp_addSymm_eigenfunctions_of_dressing` at `m = 1, k = 3`
on `(q_ex, r_ex, S_c, gamma_ex)`. -/
theorem cckp_nonvacuity_thm31_inst :
    let Ak := ckpGenerator L_c M_c 1 3
    let iter (u : Fin 1 → DiffPoly) (j : ℕ) (i : Fin 1) :=
      cckpLaxIterEval polyD polyIntOp q_ex r_ex j (u i)
    let adjIter (u : Fin 1 → DiffPoly) (j : ℕ) (i : Fin 1) :=
      cckpLaxAdjIterEval polyD polyIntOp q_ex r_ex j (u i)
    let dq : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • iter q_ex 2 i +
        cckpYEval polyD polyIntOp (iter q_ex) (iter r_ex) (adjIter q_ex) (adjIter r_ex) 3
          (q_ex i) + evalDiff (posPart Ak) (q_ex i)
    let dr : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • iter r_ex 2 i +
        cckpYEval polyD polyIntOp (iter q_ex) (iter r_ex) (adjIter q_ex) (adjIter r_ex) 3
          (r_ex i) + evalDiff (posPart Ak) (r_ex i)
    negPart ((-negPart Ak + Y3_c) * L_c - L_c * (-negPart Ak + Y3_c)) =
      rankOneOp polyD (dq 0) (r_ex 0) + rankOneOp polyD (dr 0) (q_ex 0) +
        rankOneOp polyD (q_ex 0) (dr 0) + rankOneOp polyD (r_ex 0) (dq 0) := by
  have h := cckp_nonvacuity_witness
  have hthm := (cckp_addSymm_eigenfunctions_of_dressing polyD polyIntOp polyD_polyIntOp polyJ
    polyJ_deriv polyJ_int_deriv polyJ_intOp q_ex r_ex q_ex_mem_polyJ r_ex_mem_polyJ
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.1 ⟨1, rfl⟩).1
  rw [Fin.sum_univ_one] at hthm
  rw [show (2 * 1 + 1 : ℕ) = 3 by rfl] at hthm
  rw [M_c, Y3_c]
  exact hthm

end CCKPWitness

section CBKPWitness

/-- Constrained BKP Lax operator `L_b = ∂ + E ∂⁻¹ (D(T E)) - (T E) ∂⁻¹ (D E)`. -/
@[expose] noncomputable def L_b : polyD.PseudoDiffOperator := cbkpLax polyD q_ex r_ex

/-- Unfolding lemma for `L_b`. -/
theorem L_b_def : L_b = cbkpLax polyD q_ex r_ex := rfl

/-- Genuine Sato dressing operator `S_b = 1 + S_{b,-}` for `L_b`. -/
noncomputable def S_b : polyD.PseudoDiffOperator := dressedOp L_b

/-- Orlov–Shulman operator `M_b = S_b Γ S_b⁻¹`. -/
noncomputable def M_b : polyD.PseudoDiffOperator := orlovShulmanM S_b gamma_ex

/-- Constrained BKP third symmetry correction operator `Y_{3,b}` at `q_ex, r_ex`. -/
noncomputable def Y3_b : polyD.PseudoDiffOperator := cbkpYOperator polyD polyIntOp q_ex r_ex 3

private lemma cbkpLax_coeff_mem_polyJ (i : ℤ) (hi : i < 0) : L_b.coeff i ∈ polyJ := by
  have hneg : L_b.coeff i = (negPart L_b).coeff i := by rw [coeff_negPart, ite_eq_left hi]
  rw [hneg, L_b_def, cbkpLax_negPart, Fin.sum_univ_one, coeff_sub]
  have hr1 : OpCoeffInJ (rankOneOp polyD (q_ex 0) (polyD (r_ex 0))) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (q_ex_mem_polyJ 0)) _) _
  have hr2 : OpCoeffInJ (rankOneOp polyD (r_ex 0) (polyD (q_ex 0))) := by
    rw [rankOneOp_def]
    exact opCoeffInJ_mul_left (opCoeffInJ_mul_left (opCoeffInJ_ofCoeff (r_ex_mem_polyJ 0)) _) _
  exact polyJ.sub_mem (hr1 i) (hr2 i)

/-- Joint non-vacuity satisfiability witness for the constrained BKP hierarchy at `m = 1, k = 3`
with `q₀ = E, r₀ = T * E` on `ℚ[T, E]`, realizing dressing, Orlov–Shulman, `t₁`-flow, and BKP
symmetry conditions simultaneously on non-trivial operators (`L_b ≠ ∂`, `Y_{3,b} ≠ 0`). -/
theorem cbkp_nonvacuity_witness :
    L_b ≠ del polyD ∧
      posPart S_b = 1 ∧
      gamma_ex * del polyD - del polyD * gamma_ex = -1 ∧
      kpDressedLax S_b = L_b ∧
      formalAdjoint L_b * del polyD = -del polyD * L_b ∧
      formalAdjoint M_b =
        del polyD * kpDressedLaxInv S_b * M_b * kpDressedLax S_b * delInv polyD ∧
      posPart Y3_b = 0 ∧
      formalAdjoint Y3_b * del polyD = -del polyD * Y3_b ∧
      Y3_b ≠ 0 ∧
      mapDerivation (δ := polyD) (fun _ => rfl) S_b =
        -negPart (kpDressedLax S_b ^ (2 * 0 + 1)) * S_b ∧
      mapDerivation (δ := polyD) (fun _ => rfl) gamma_ex =
        del polyD ^ (2 * 0 + 1) * gamma_ex - gamma_ex * del polyD ^ (2 * 0 + 1) ∧
      (∀ i : Fin 1,
        polyD (q_ex i) = evalDiff (posPart (kpDressedLax S_b ^ (2 * 0 + 1))) (q_ex i)) ∧
      (∀ i : Fin 1,
        polyD (r_ex i) = evalDiff (posPart (kpDressedLax S_b ^ (2 * 0 + 1))) (r_ex i)) := by
  have hLb_pos : posPart L_b = del polyD := cbkpLax_posPart polyD q_ex r_ex
  have hSb_pos : posPart S_b = 1 := dressedOp_posPart L_b
  have hSb_dress : kpDressedLax S_b = L_b := kpDressedLax_dressedOp hLb_pos
  have hSb_raw := dressedOp_bkp_formalAdjoint hLb_pos cbkpLax_coeff_mem_polyJ
    (cbkpLax_formalAdjoint polyD q_ex r_ex)
  have hSb_adj : formalAdjoint S_b = del polyD * dressingInv S_b * delInv polyD := hSb_raw.1
  have hSbinv_adj : formalAdjoint (dressingInv S_b) = del polyD * S_b * delInv polyD := hSb_raw.2
  have hMb_adj : formalAdjoint M_b =
      del polyD * kpDressedLaxInv S_b * M_b * kpDressedLax S_b * delInv polyD := by
    have h1 : dressingInv S_b * S_b = 1 := dressingInv_mul hSb_pos
    change formalAdjoint (orlovShulmanM S_b gamma_ex) =
      del polyD * kpDressedLaxInv S_b * orlovShulmanM S_b gamma_ex * kpDressedLax S_b * delInv polyD
    rw [orlovShulmanM_def, formalAdjoint_mul, formalAdjoint_mul, hSb_adj, hSbinv_adj,
      gamma_ex_def, formalAdjoint_ofCoeff, kpDressedLax_def, kpDressedLaxInv_def]
    simp only [mul_assoc]
    calc del polyD * (S_b * (delInv polyD * (ofCoeff polyD polyT *
          (del polyD * (dressingInv S_b * delInv polyD)))))
        = del polyD * (S_b * (delInv polyD * ((dressingInv S_b * S_b) *
            (ofCoeff polyD polyT * ((dressingInv S_b * S_b) *
              (del polyD * (dressingInv S_b * delInv polyD))))))) := by
          rw [h1, one_mul, one_mul]
      _ = del polyD * (S_b * (delInv polyD * (dressingInv S_b * (S_b *
            (ofCoeff polyD polyT * (dressingInv S_b * (S_b * (del polyD *
              (dressingInv S_b * delInv polyD))))))))) := by
          simp only [mul_assoc]
  have hq_bc : ∀ i : Fin 1, ∀ f : DiffPoly, polyIntOp (polyD (q_ex i * f)) = q_ex i * f :=
    fun i f => polyJ_int_deriv _ (polyJ.mul_mem_right f (q_ex_mem_polyJ i))
  have hr_bc : ∀ i : Fin 1, ∀ f : DiffPoly, polyIntOp (polyD (r_ex i * f)) = r_ex i * f :=
    fun i f => polyJ_int_deriv _ (polyJ.mul_mem_right f (r_ex_mem_polyJ i))
  refine ⟨?_, hSb_pos, gamma_ex_comm_del, hSb_dress, cbkpLax_formalAdjoint polyD q_ex r_ex,
    hMb_adj, cbkpYOperator_posPart polyD polyIntOp q_ex r_ex 3,
    cbkpYOperator_formalAdjoint polyD polyIntOp polyD_polyIntOp q_ex r_ex hq_bc hr_bc ⟨1, rfl⟩,
    ?_, dressedOp_t1_flow hLb_pos, gamma_ex_t1_flow, ?_, ?_⟩
  · intro h
    let target : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 2
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff target) h
    have hL1 : (L_b.coeff (-1)).coeff target = 1 := by
      have hm : L_b.coeff (-1) = (negPart L_b).coeff (-1) := by
        rw [coeff_negPart, ite_eq_left (by decide)]
      rw [hm, L_b_def, cbkpLax_negPart, Fin.sum_univ_one, coeff_sub, coeff_rankOneOp_neg_one,
        coeff_rankOneOp_neg_one]
      have hDr : polyD (r_ex 0) = (1 + polyT) * polyE := by
        simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
        ring
      have hDq : polyD (q_ex 0) = polyE := by simp [q_ex]
      have hval : q_ex 0 * polyD (r_ex 0) - r_ex 0 * polyD (q_ex 0) =
          (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 : DiffPoly) := by
        rw [hDr, hDq]; simp only [q_ex, r_ex, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
      rw [hval, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
      norm_num
    rw [hL1, coeff_del, ite_eq_right (by decide), poly_coeff_zero] at hc
    norm_num at hc
  · intro h
    let target : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 2
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff target) h
    have hY_def : Y3_b =
        (-1 : ℚ) • (rankOneOp polyD (cbkpLaxEval polyD polyIntOp q_ex r_ex (q_ex 0))
            (polyD (r_ex 0)) -
          rankOneOp polyD (cbkpLaxEval polyD polyIntOp q_ex r_ex (r_ex 0)) (polyD (q_ex 0))) +
        (1 : ℚ) • (rankOneOp polyD (q_ex 0)
            (cbkpLaxAdjEval polyD polyIntOp q_ex r_ex (polyD (r_ex 0))) -
          rankOneOp polyD (r_ex 0)
            (cbkpLaxAdjEval polyD polyIntOp q_ex r_ex (polyD (q_ex 0)))) := by
      rw [Y3_b, cbkpYOperator_def, ite_eq_right (by decide : ¬ (3 : ℕ) < 3), Fin.sum_univ_one,
        show (3 - 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hY_def, coeff_add, coeff_smul, coeff_smul, coeff_sub, coeff_sub,
      coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one,
      coeff_rankOneOp_neg_one, coeff_zero, poly_coeff_zero] at hc
    have hq_deg : HasEDeg 1 (q_ex 0) := hasEDeg_one_of_mem (q_ex_mem_polyJ 0)
    have hr_deg : HasEDeg 1 (r_ex 0) := hasEDeg_one_of_mem (r_ex_mem_polyJ 0)
    have hDq : polyD (q_ex 0) = polyE := by simp [q_ex]
    have hDr : polyD (r_ex 0) = (1 + polyT) * polyE := by
      simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
      ring
    have hDq_deg : HasEDeg 1 (polyD (q_ex 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (q_ex_mem_polyJ 0))
    have hDr_deg : HasEDeg 1 (polyD (r_ex 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (r_ex_mem_polyJ 0))
    have hDDq : polyD (polyD (q_ex 0)) = polyE := by rw [hDq, polyD_E]
    have hDDr : polyD (polyD (r_ex 0)) = (2 + polyT) * polyE := by
      rw [hDr, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, polyD.map_one_eq_zero,
        polyD_T, polyD_E]
      ring
    have hL_q0 : cbkpLaxEval polyD polyIntOp q_ex r_ex (q_ex 0) = polyE +
        (q_ex 0 * polyIntOp (polyD (r_ex 0) * q_ex 0) -
          r_ex 0 * polyIntOp (polyD (q_ex 0) * q_ex 0)) := by
      rw [cbkpLaxEval_def, Fin.sum_univ_one, hDq]
    have hL_r0 : cbkpLaxEval polyD polyIntOp q_ex r_ex (r_ex 0) = (1 + polyT) * polyE +
        (q_ex 0 * polyIntOp (polyD (r_ex 0) * r_ex 0) -
          r_ex 0 * polyIntOp (polyD (q_ex 0) * r_ex 0)) := by
      rw [cbkpLaxEval_def, Fin.sum_univ_one, hDr]
    have hLa_q0 : cbkpLaxAdjEval polyD polyIntOp q_ex r_ex (polyD (q_ex 0)) = -polyE +
        (-polyD (r_ex 0) * polyIntOp (q_ex 0 * polyD (q_ex 0)) +
          polyD (q_ex 0) * polyIntOp (r_ex 0 * polyD (q_ex 0))) := by
      rw [cbkpLaxAdjEval_def, Fin.sum_univ_one, hDDq]
    have hLa_r0 : cbkpLaxAdjEval polyD polyIntOp q_ex r_ex (polyD (r_ex 0)) =
        -((2 + polyT) * polyE) +
        (-polyD (r_ex 0) * polyIntOp (q_ex 0 * polyD (r_ex 0)) +
          polyD (q_ex 0) * polyIntOp (r_ex 0 * polyD (r_ex 0))) := by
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
    have e1 : (polyE * polyD (r_ex 0) : DiffPoly) =
        MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      rw [hDr]; simp only [polyT_def, polyE_def]; ring
    have e2 : (1 * polyE * polyD (q_ex 0) : DiffPoly) =
        MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
      rw [hDq]; simp only [polyE_def]; ring
    have e3 : (polyT * polyE * polyD (q_ex 0) : DiffPoly) =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      rw [hDq]; simp only [polyT_def, polyE_def]; ring
    have e4 : (q_ex 0 * (2 * polyE + polyT * polyE) : DiffPoly) =
        (2 : ℚ) • (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2) +
          MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [q_ex, Matrix.cons_val_zero, Algebra.smul_def, map_ofNat, polyT_def, polyE_def]
      ring
    have e5 : (r_ex 0 * polyE : DiffPoly) = MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
      simp only [r_ex, Matrix.cons_val_zero, polyT_def, polyE_def]; ring
    rw [e1, e2, e3, e4, e5] at hc
    simp only [poly_coeff_add, MvPolynomial.coeff_smul, smul_eq_mul, target,
      MvPolynomial.coeff_X_zero_pow_mul_X_one_pow] at hc
    norm_num at hc
  · intro i; rw [hSb_dress, pow_one, hLb_pos, evalDiff_del]
  · intro i; rw [hSb_dress, pow_one, hLb_pos, evalDiff_del]

/-- Non-vacuity check instantiating `cbkp_addSymm_eigenfunctions_of_dressing` at `m = 1, k = 3`
on `(q_ex, r_ex, S_b, gamma_ex)`. -/
theorem cbkp_nonvacuity_thm41_inst :
    let Ak := bkpGenerator L_b M_b 1 3
    let dq : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxIterEval polyD polyIntOp q_ex r_ex 2 (q_ex i) +
        cbkpYEval polyD polyIntOp q_ex r_ex 3 (q_ex i) + evalDiff (posPart Ak) (q_ex i)
    let dr : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxIterEval polyD polyIntOp q_ex r_ex 2 (r_ex i) +
        cbkpYEval polyD polyIntOp q_ex r_ex 3 (r_ex i) + evalDiff (posPart Ak) (r_ex i)
    let dqx : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxAdjIterEval polyD polyIntOp q_ex r_ex 2 (polyD (q_ex i)) -
        cbkpYAdjEval polyD polyIntOp q_ex r_ex 3 (polyD (q_ex i)) -
        evalDiff (formalAdjoint (posPart Ak)) (polyD (q_ex i))
    let drx : Fin 1 → DiffPoly := fun i =>
      (3 : ℚ) • cbkpLaxAdjIterEval polyD polyIntOp q_ex r_ex 2 (polyD (r_ex i)) -
        cbkpYAdjEval polyD polyIntOp q_ex r_ex 3 (polyD (r_ex i)) -
        evalDiff (formalAdjoint (posPart Ak)) (polyD (r_ex i))
    negPart ((-negPart Ak + Y3_b) * L_b - L_b * (-negPart Ak + Y3_b)) =
      rankOneOp polyD (dq 0) (polyD (r_ex 0)) - rankOneOp polyD (dr 0) (polyD (q_ex 0)) +
        rankOneOp polyD (q_ex 0) (drx 0) - rankOneOp polyD (r_ex 0) (dqx 0) := by
  have h := cbkp_nonvacuity_witness
  have hthm := cbkp_addSymm_eigenfunctions_of_dressing polyD polyIntOp polyD_polyIntOp polyJ
    polyJ_deriv polyJ_int_deriv polyJ_intOp q_ex r_ex q_ex_mem_polyJ r_ex_mem_polyJ
    h.2.1 h.2.2.1 h.2.2.2.1 ⟨1, rfl⟩
  dsimp only at hthm
  rw [Fin.sum_univ_one] at hthm
  rw [show (2 * 1 + 1 : ℕ) = 3 by rfl] at hthm
  rw [M_b, Y3_b]
  exact hthm

end CBKPWitness

section Theorem41Errata

/-- Genuine BKP additional symmetry generator `A_{1,1} = bkpGenerator L_b M_b 1 1`
at `m = 1, k = 1`. -/
@[expose] noncomputable def A11_b : polyD.PseudoDiffOperator := bkpGenerator L_b M_b 1 1

/-- Unfolding lemma for `A11_b`. -/
theorem A11_b_def : A11_b = bkpGenerator L_b M_b 1 1 := rfl

private lemma A11_b_comm : A11_b * L_b - L_b * A11_b = (-2 : ℚ) • L_b ^ 1 := by
  have h := cbkp_nonvacuity_witness
  have hLM := orlovShulman_comm_lax h.2.1 h.2.2.1
  rw [h.2.2.2.1] at hLM
  rw [A11_b_def, M_b, bkpGenerator_def, pow_one]
  exact bkpGenerator_one_comm_lax hLM ⟨0, rfl⟩

private lemma A11_b_posPart :
    posPart A11_b = (2 : ℚ) • (ofCoeff polyD polyT * del polyD) := by
  have hS_pos : posPart S_b = 1 := dressedOp_posPart L_b
  obtain ⟨hM_pos_raw, hM_m1_raw⟩ := orlovShulmanM_coeff_zero_and_neg_one S_b hS_pos polyT
  have hM_eq : orlovShulmanM S_b (ofCoeff polyD polyT) = M_b := by
    change orlovShulmanM S_b gamma_ex = M_b
    rfl
  rw [hM_eq] at hM_pos_raw hM_m1_raw
  have hM_pos : posPart M_b = ofCoeff polyD polyT := hM_pos_raw
  have hM_m1 : M_b.coeff (-1) = 0 := hM_m1_raw
  have hM_bdd : ∀ i : ℤ, (0 : ℤ) < i → M_b.coeff i = 0 := fun i hi => by
    have hp := congrArg (fun P => P.coeff i) hM_pos
    rwa [coeff_posPart, ite_eq_left (by omega), coeff_ofCoeff, ite_eq_right (by omega)] at hp
  have hN_Mb_bdd : ∀ i : ℤ, (-2 : ℤ) < i → (negPart M_b).coeff i = 0 := fun i hi => by
    rw [coeff_negPart]
    split_ifs with hlt
    · have him : i = -1 := by omega
      subst him; exact hM_m1
    · rfl
  have hdel_bdd : ∀ i : ℤ, (1 : ℤ) < i → (del polyD).coeff i = 0 := fun i hi => by
    rw [coeff_del, ite_eq_right (by omega)]
  have hN_Lb_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (negPart L_b).coeff i = 0 := fun i hi => by
    rw [coeff_negPart, ite_eq_right (by omega)]
  have h1 : posPart (negPart M_b * del polyD) = 0 := by
    rw [posPart_eq_zero_iff]
    intro i hi
    exact coeff_mul_eq_zero_of_gt hN_Mb_bdd hdel_bdd (by omega)
  have h2 : posPart (M_b * negPart L_b) = 0 := by
    rw [posPart_eq_zero_iff]
    intro i hi
    exact coeff_mul_eq_zero_of_gt hM_bdd hN_Lb_bdd (by omega)
  have hML : posPart (M_b * L_b) = ofCoeff polyD polyT * del polyD := by
    have hM_dec : M_b = gamma_ex + negPart M_b := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart M_b
      rw [hM_pos] at h; exact h.symm
    have hL_dec : L_b = del polyD + negPart L_b := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart L_b
      rw [L_b_def, cbkpLax_posPart] at h; exact h.symm
    have hexp : M_b * L_b = gamma_ex * del polyD + negPart M_b * del polyD + M_b * negPart L_b := by
      conv_lhs => arg 2; rw [hL_dec]
      rw [mul_add]
      conv_lhs => arg 1; arg 1; rw [hM_dec]
      rw [add_mul, add_assoc]
    have hG_neg : negPart gamma_ex = 0 := by
      rw [negPart_eq_zero_iff]
      intro i hi; rw [gamma_ex_def, coeff_ofCoeff, ite_eq_right (by omega)]
    have hGd_pos : posPart (gamma_ex * del polyD) = gamma_ex * del polyD := by
      have h := Derivation.PseudoDiffOperator.posPart_add_negPart (gamma_ex * del polyD)
      rw [negPart_mul_of_negPart_eq_zero hG_neg negPart_del, add_zero] at h; exact h
    rw [hexp, posPart_add, posPart_add, h1, h2, hGd_pos, add_zero, add_zero, gamma_ex_def]
  rw [A11_b_def, bkpGenerator_def]
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
  rw [neg_one_smul, sub_neg_eq_add, ← two_smul ℚ, posPart_smul, hML]

private lemma evalDiff_A11_b_posPart (f : DiffPoly) :
    evalDiff (posPart A11_b) f = (2 : ℚ) • (polyT * polyD f) := by
  have hT_neg : negPart (ofCoeff polyD polyT) = 0 := by
    rw [negPart_eq_zero_iff]; intro i hi; rw [coeff_ofCoeff, ite_eq_right (by omega)]
  rw [A11_b_posPart, evalDiff_smul, evalDiff_mul hT_neg negPart_del, evalDiff_del, evalDiff_ofCoeff]

private lemma evalDiff_formalAdjoint_A11_b_posPart (f : DiffPoly) :
    evalDiff (formalAdjoint (posPart A11_b)) f = (-2 : ℚ) • (f + polyT * polyD f) := by
  have hT_neg : negPart (ofCoeff polyD polyT) = 0 := by
    rw [negPart_eq_zero_iff]; intro i hi; rw [coeff_ofCoeff, ite_eq_right (by omega)]
  have hnd_neg : negPart (-del polyD) = 0 := by
    rw [Derivation.PseudoDiffOperator.negPart_neg, negPart_del, neg_zero]
  rw [A11_b_posPart, formalAdjoint_smul, formalAdjoint_mul, formalAdjoint_del,
    formalAdjoint_ofCoeff, evalDiff_smul, evalDiff_mul hnd_neg hT_neg, evalDiff_ofCoeff,
    evalDiff_neg, evalDiff_del, Derivation.leibniz, smul_eq_mul, smul_eq_mul, polyD_T, mul_one]
  simp only [Algebra.smul_def, map_neg, map_ofNat]
  ring

/-- Exact evaluation of `[- (A_{1,1})_-, L_b]_- = [(A_{1,1})_+, L_b]_- + 2 (L_b)_-` at
`m = 1, k = 1, q₀ = E, r₀ = T * E` via `cbkp_addSymm_eigenfunctions`, decomposing the bracket
into its four rank-one terms. -/
theorem cbkp_erratum_bracket_eval :
    negPart (posPart A11_b * L_b - L_b * posPart A11_b) + (2 : ℚ) • negPart L_b =
      rankOneOp polyD (polyE + (2 : ℚ) • (polyT * polyE)) (polyD (r_ex 0)) -
        rankOneOp polyD ((3 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE))
          (polyD (q_ex 0)) +
        rankOneOp polyD (q_ex 0) ((3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) +
          (2 : ℚ) • (polyT ^ 2 * polyE)) -
        rankOneOp polyD (r_ex 0) ((3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE)) := by
  have hY1 : cbkpYOperator polyD polyIntOp q_ex r_ex 1 = 0 := by simp [cbkpYOperator_def]
  have hYe1 : cbkpYEval polyD polyIntOp q_ex r_ex 1 (q_ex 0) = 0 := by simp [cbkpYEval_def]
  have hYer1 : cbkpYEval polyD polyIntOp q_ex r_ex 1 (r_ex 0) = 0 := by simp [cbkpYEval_def]
  have hYa1 : cbkpYAdjEval polyD polyIntOp q_ex r_ex 1 (polyD (q_ex 0)) = 0 := by
    simp [cbkpYAdjEval_def]
  have hYar1 : cbkpYAdjEval polyD polyIntOp q_ex r_ex 1 (polyD (r_ex 0)) = 0 := by
    simp [cbkpYAdjEval_def]
  have hthm := cbkp_addSymm_eigenfunctions polyD polyIntOp polyD_polyIntOp polyJ polyJ_deriv
    polyJ_int_deriv polyJ_intOp q_ex r_ex q_ex_mem_polyJ r_ex_mem_polyJ ⟨0, rfl⟩ A11_b_comm
  have hLHS : negPart ((-negPart A11_b + cbkpYOperator polyD polyIntOp q_ex r_ex 1) * L_b -
      L_b * (-negPart A11_b + cbkpYOperator polyD polyIntOp q_ex r_ex 1)) =
      negPart (posPart A11_b * L_b - L_b * posPart A11_b) + (2 : ℚ) • negPart L_b := by
    rw [hY1, add_zero, cbkp_orig_addSymm_negPart A11_b_comm, pow_one]
  have h201 : 2 * 0 + 1 = 1 := rfl
  simp only [h201, Nat.sub_self, Nat.cast_one, one_smul, cbkpLaxIterEval_zero,
    cbkpLaxAdjIterEval_zero] at hthm
  change negPart ((-negPart A11_b + cbkpYOperator polyD polyIntOp q_ex r_ex 1) * L_b -
      L_b * (-negPart A11_b + cbkpYOperator polyD polyIntOp q_ex r_ex 1)) = _ at hthm
  rw [hLHS, Fin.sum_univ_one, hYe1, hYer1, hYa1, hYar1, add_zero, add_zero, sub_zero, sub_zero,
    evalDiff_A11_b_posPart, evalDiff_A11_b_posPart, evalDiff_formalAdjoint_A11_b_posPart,
    evalDiff_formalAdjoint_A11_b_posPart] at hthm
  have hq : q_ex 0 + (2 : ℚ) • (polyT * polyD (q_ex 0)) =
      polyE + (2 : ℚ) • (polyT * polyE) := by
    simp [q_ex]
  have hr : r_ex 0 + (2 : ℚ) • (polyT * polyD (r_ex 0)) =
      (3 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      Algebra.smul_def, map_ofNat]
    ring
  have hrx : polyD (r_ex 0) - (-2 : ℚ) • (polyD (r_ex 0) + polyT * polyD (polyD (r_ex 0))) =
      (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      map_add, polyD.map_one_eq_zero, Algebra.smul_def, map_neg, map_ofNat]
    ring
  have hqx : polyD (q_ex 0) - (-2 : ℚ) • (polyD (q_ex 0) + polyT * polyD (polyD (q_ex 0))) =
      (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) := by
    simp only [q_ex, Matrix.cons_val_zero, polyD_E, Algebra.smul_def, map_neg, map_ofNat]
    ring
  rw [hq, hr, hrx, hqx] at hthm
  exact hthm

/-- Explicit separation witness at `m = 1, k = 1, q₀ = E, r₀ = T * E, Y₁ = 0`: the flow
coefficient of `∂⁻¹ r_{0,x}` is `q₀ + (A_{1,1})_+(q₀) = E + 2 T E`, differing from
`q₀ - (A_{1,1})_+(q₀) = E - 2 T E`. -/
theorem erratum_thm41_eq412_counterexample :
    q_ex 0 + evalDiff (posPart A11_b) (q_ex 0) = polyE + (2 : ℚ) • (polyT * polyE) ∧
      q_ex 0 - evalDiff (posPart A11_b) (q_ex 0) = polyE - (2 : ℚ) • (polyT * polyE) ∧
      q_ex 0 + evalDiff (posPart A11_b) (q_ex 0) ≠
        q_ex 0 - evalDiff (posPart A11_b) (q_ex 0) := by
  have htrue : q_ex 0 + evalDiff (posPart A11_b) (q_ex 0) =
      polyE + (2 : ℚ) • (polyT * polyE) := by
    rw [evalDiff_A11_b_posPart]; simp [q_ex]
  have hprinted : q_ex 0 - evalDiff (posPart A11_b) (q_ex 0) =
      polyE - (2 : ℚ) • (polyT * polyE) := by
    rw [evalDiff_A11_b_posPart]; simp [q_ex]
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
    polyD (q_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (q_ex 0)) =
        (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) ∧
      (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) =
        polyD (q_ex 0 + evalDiff (posPart A11_b) (q_ex 0)) ∧
      -polyD (q_ex 0) + evalDiff (formalAdjoint (posPart A11_b)) (polyD (q_ex 0)) =
        -((3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE)) ∧
      polyD (q_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (q_ex 0)) ≠
        -polyD (q_ex 0) + evalDiff (formalAdjoint (posPart A11_b)) (polyD (q_ex 0)) := by
  have htrue : polyD (q_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (q_ex 0)) =
      (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [q_ex, Matrix.cons_val_zero, polyD_E, Algebra.smul_def, map_neg, map_ofNat]
    ring
  have hderiv : (3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE) =
      polyD (q_ex 0 + evalDiff (posPart A11_b) (q_ex 0)) := by
    rw [evalDiff_A11_b_posPart]
    simp only [q_ex, Matrix.cons_val_zero, polyD_E, map_add, Derivation.leibniz, smul_eq_mul,
      polyD_T, Algebra.smul_def, map_ofNat, polyD_two]
    ring
  have hprinted : -polyD (q_ex 0) + evalDiff (formalAdjoint (posPart A11_b)) (polyD (q_ex 0)) =
      -((3 : ℚ) • polyE + (2 : ℚ) • (polyT * polyE)) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [q_ex, Matrix.cons_val_zero, polyD_E, Algebra.smul_def, map_neg, map_ofNat]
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
    polyD (r_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (r_ex 0)) =
        (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) ∧
      (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) =
        polyD (r_ex 0 + evalDiff (posPart A11_b) (r_ex 0)) ∧
      -polyD (r_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (r_ex 0)) =
        polyE + (5 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) ∧
      polyD (r_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (r_ex 0)) ≠
        -polyD (r_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (r_ex 0)) := by
  have htrue : polyD (r_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (r_ex 0)) =
      (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
      map_add, polyD.map_one_eq_zero, Algebra.smul_def, map_neg, map_ofNat]
    ring
  have hderiv : (3 : ℚ) • polyE + (7 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) =
      polyD (r_ex 0 + evalDiff (posPart A11_b) (r_ex 0)) := by
    rw [evalDiff_A11_b_posPart]
    simp only [r_ex, Matrix.cons_val_zero, map_add, Derivation.leibniz, smul_eq_mul, polyD_T,
      polyD_E, polyD.map_one_eq_zero, Algebra.smul_def, map_ofNat, polyD_two]
    ring
  have hprinted : -polyD (r_ex 0) - evalDiff (formalAdjoint (posPart A11_b)) (polyD (r_ex 0)) =
      polyE + (5 : ℚ) • (polyT * polyE) + (2 : ℚ) • (polyT ^ 2 * polyE) := by
    rw [evalDiff_formalAdjoint_A11_b_posPart]
    simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E,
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

/-- Explicit sign-separation witness for `negPart (Y3_b * L_b - L_b * Y3_b)` at
`m = 1, k = 3, q₀ = E, r₀ = T * E` over `(DiffPoly, polyD)`: the `Y₃^*` rank-one contribution
`yTail = q₀ ∂⁻¹ (-Y₃^*(r_{0,x})) - r₀ ∂⁻¹ (-Y₃^*(q_{0,x}))` has nonzero coefficient `-1 / 2` on
`T^0 E^4 ∂⁻¹` (so `yTail ≠ -yTail`), hence `baseTerms + yTail ≠ baseTerms - yTail`. -/
theorem erratum_main844_yk_comm_counterexample :
    let baseTerms :=
      (-2 : ℚ) • negPart (L_b ^ 3) +
      (3 : ℚ) • (rankOneOp polyD (cbkpLaxIterEval polyD polyIntOp q_ex r_ex 2 (q_ex 0))
          (polyD (r_ex 0)) -
        rankOneOp polyD (cbkpLaxIterEval polyD polyIntOp q_ex r_ex 2 (r_ex 0))
          (polyD (q_ex 0))) +
      (3 : ℚ) • (rankOneOp polyD (q_ex 0)
          (cbkpLaxAdjIterEval polyD polyIntOp q_ex r_ex 2 (polyD (r_ex 0))) -
        rankOneOp polyD (r_ex 0)
          (cbkpLaxAdjIterEval polyD polyIntOp q_ex r_ex 2 (polyD (q_ex 0)))) +
      (rankOneOp polyD (cbkpYEval polyD polyIntOp q_ex r_ex 3 (q_ex 0)) (polyD (r_ex 0)) -
        rankOneOp polyD (cbkpYEval polyD polyIntOp q_ex r_ex 3 (r_ex 0)) (polyD (q_ex 0)))
    let yTail :=
      rankOneOp polyD (q_ex 0) (-cbkpYAdjEval polyD polyIntOp q_ex r_ex 3 (polyD (r_ex 0))) -
        rankOneOp polyD (r_ex 0) (-cbkpYAdjEval polyD polyIntOp q_ex r_ex 3 (polyD (q_ex 0)))
    negPart (Y3_b * L_b - L_b * Y3_b) = baseTerms + yTail ∧
      yTail ≠ -yTail ∧
      negPart (Y3_b * L_b - L_b * Y3_b) ≠ baseTerms - yTail := by
  intro baseTerms yTail
  have hcomm := comm_cbkpYOperator_cbkpLax_negPart polyD polyIntOp polyD_polyIntOp polyJ
    polyJ_deriv polyJ_int_deriv polyJ_intOp q_ex r_ex q_ex_mem_polyJ r_ex_mem_polyJ ⟨1, rfl⟩
  dsimp only at hcomm
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] at hcomm
  rw [show (2 * 1 + 1 : ℕ) = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl] at hcomm
  have h1 : negPart (Y3_b * L_b - L_b * Y3_b) = baseTerms + yTail := by
    rw [Y3_b, L_b_def]; exact hcomm
  have hy_ne : yTail ≠ -yTail := by
    intro heq
    let t4 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 4
    let t3 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 3
    have hc := congrArg (fun P : polyD.PseudoDiffOperator => (P.coeff (-1)).coeff t4) heq
    dsimp only [yTail] at hc
    rw [coeff_neg, coeff_sub, coeff_rankOneOp_neg_one, coeff_rankOneOp_neg_one,
      MvPolynomial.coeff_neg, MvPolynomial.coeff_sub] at hc
    have hr_zero : ∀ f : DiffPoly, (r_ex 0 * f).coeff t4 = 0 := fun f => by
      have hmul : r_ex 0 * f = MvPolynomial.X 0 * (polyE * f) := by
        simp only [r_ex, Matrix.cons_val_zero, polyT_def]; ring
      rw [hmul, MvPolynomial.coeff_X_mul']
      exact ite_eq_right (by simp [t4])
    have hq_shift : ∀ f : DiffPoly, (q_ex 0 * f).coeff t4 = f.coeff t3 := fun f => by
      have hmul : q_ex 0 * f = MvPolynomial.X 1 * f := by
        simp only [q_ex, Matrix.cons_val_zero, polyE_def]
      have h1m : (1 : Fin 2) ∈ t4.support := by simp [t4]
      have hsub : t4 - Finsupp.single (1 : Fin 2) 1 = t3 := by
        ext i; fin_cases i <;> simp [t4, t3]
      rw [hmul, MvPolynomial.coeff_X_mul', ite_eq_left h1m, hsub]
    rw [hr_zero, hq_shift, MvPolynomial.coeff_neg, sub_zero] at hc
    have hq_deg : HasEDeg 1 (q_ex 0) := hasEDeg_one_of_mem (q_ex_mem_polyJ 0)
    have hr_deg : HasEDeg 1 (r_ex 0) := hasEDeg_one_of_mem (r_ex_mem_polyJ 0)
    have hDq : polyD (q_ex 0) = polyE := by simp [q_ex]
    have hDr : polyD (r_ex 0) = (1 + polyT) * polyE := by
      simp only [r_ex, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul, polyD_T, polyD_E]
      ring
    have hDq_deg : HasEDeg 1 (polyD (q_ex 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (q_ex_mem_polyJ 0))
    have hDr_deg : HasEDeg 1 (polyD (r_ex 0)) :=
      hasEDeg_one_of_mem (polyJ_deriv _ (r_ex_mem_polyJ 0))
    have hDDq : polyD (polyD (q_ex 0)) = polyE := by rw [hDq, polyD_E]
    have hDDr : polyD (polyD (r_ex 0)) = (2 + polyT) * polyE := by
      rw [hDr, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, polyD.map_one_eq_zero,
        polyD_T, polyD_E]
      ring
    let R1 := q_ex 0 * polyIntOp (polyD (r_ex 0) * q_ex 0) -
      r_ex 0 * polyIntOp (polyD (q_ex 0) * q_ex 0)
    let R2 := q_ex 0 * polyIntOp (polyD (r_ex 0) * r_ex 0) -
      r_ex 0 * polyIntOp (polyD (q_ex 0) * r_ex 0)
    let R3 := -polyD (r_ex 0) * polyIntOp (q_ex 0 * polyD (q_ex 0)) +
      polyD (q_ex 0) * polyIntOp (r_ex 0 * polyD (q_ex 0))
    let R4 := -polyD (r_ex 0) * polyIntOp (q_ex 0 * polyD (r_ex 0)) +
      polyD (q_ex 0) * polyIntOp (r_ex 0 * polyD (r_ex 0))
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
    have hL1q : cbkpLaxIterEval polyD polyIntOp q_ex r_ex 1 (q_ex 0) = polyE + R1 := by
      rw [cbkpLaxIterEval_succ, cbkpLaxIterEval_zero, cbkpLaxEval_def, Fin.sum_univ_one]
      conv_lhs => arg 1; rw [hDq]
    have hL1r : cbkpLaxIterEval polyD polyIntOp q_ex r_ex 1 (r_ex 0) =
        (1 + polyT) * polyE + R2 := by
      rw [cbkpLaxIterEval_succ, cbkpLaxIterEval_zero, cbkpLaxEval_def, Fin.sum_univ_one]
      conv_lhs => arg 1; rw [hDr]
    have hLa1q : cbkpLaxAdjIterEval polyD polyIntOp q_ex r_ex 1 (polyD (q_ex 0)) =
        -polyE + R3 := by
      rw [cbkpLaxAdjIterEval_succ, cbkpLaxAdjIterEval_zero, cbkpLaxAdjEval_def,
        Fin.sum_univ_one, hDDq]
    have hLa1r : cbkpLaxAdjIterEval polyD polyIntOp q_ex r_ex 1 (polyD (r_ex 0)) =
        -((2 + polyT) * polyE) + R4 := by
      rw [cbkpLaxAdjIterEval_succ, cbkpLaxAdjIterEval_zero, cbkpLaxAdjEval_def,
        Fin.sum_univ_one, hDDr]
    have ht3 : t3 1 < 5 := by simp [t3]
    have hz1 : (polyD (r_ex 0) * polyIntOp (R1 * polyD (r_ex 0))).coeff t3 = 0 :=
      hasEDeg_mul hDr_deg (hasEDeg_polyIntOp (hasEDeg_mul hR1 hDr_deg)) t3 ht3
    have hz2 : (polyD (q_ex 0) * polyIntOp (R2 * polyD (r_ex 0))).coeff t3 = 0 :=
      hasEDeg_mul hDq_deg (hasEDeg_polyIntOp (hasEDeg_mul hR2 hDr_deg)) t3 ht3
    have hz3 : (R4 * polyIntOp (q_ex 0 * polyD (r_ex 0))).coeff t3 = 0 :=
      hasEDeg_mul hR4 (hasEDeg_polyIntOp (hasEDeg_mul hq_deg hDr_deg)) t3 ht3
    have hz4 : (R3 * polyIntOp (r_ex 0 * polyD (r_ex 0))).coeff t3 = 0 :=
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
    have hYval : cbkpYAdjEval polyD polyIntOp q_ex r_ex 3 (polyD (r_ex 0)) =
        (polyD (r_ex 0) * polyIntOp (R1 * polyD (r_ex 0)) -
          polyD (q_ex 0) * polyIntOp (R2 * polyD (r_ex 0)) -
          R4 * polyIntOp (q_ex 0 * polyD (r_ex 0)) +
          R3 * polyIntOp (r_ex 0 * polyD (r_ex 0))) +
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
        sub_mul ((2 + polyT) * polyE) R4 (polyIntOp (q_ex 0 * polyD (r_ex 0))),
        add_mul (-polyE) R3, neg_mul]
      have hq_main : polyD (q_ex 0) * polyIntOp ((1 + polyT) * polyE * polyD (r_ex 0)) =
          polyE * polyIntOp ((1 + polyT) * polyE * polyD (r_ex 0)) := by rw [hDq]
      have ha : ((1 + polyT) * polyE) * polyD (r_ex 0) + r_ex 0 * polyD (r_ex 0) =
          (1 + 3 * polyT + 2 * polyT ^ 2) * polyE ^ 2 := by
        rw [hDr]; simp only [r_ex, Matrix.cons_val_zero]; ring
      have hb : polyE * polyD (r_ex 0) = (1 + polyT) * polyE ^ 2 := by rw [hDr]; ring
      have hc1 : q_ex 0 * polyD (r_ex 0) = (1 + polyT) * polyE ^ 2 := by
        rw [hDr]; simp only [q_ex, Matrix.cons_val_zero]; ring
      have hcomb : polyE * polyIntOp (((1 + polyT) * polyE) * polyD (r_ex 0)) +
          polyE * polyIntOp (r_ex 0 * polyD (r_ex 0)) = polyE * g2 := by
        rw [← mul_add, ← polyIntOp.map_add, ha, hg2_int]
      have hmain : (polyD (r_ex 0) * polyIntOp (polyE * polyD (r_ex 0)) +
            (2 + polyT) * polyE * polyIntOp (q_ex 0 * polyD (r_ex 0))) -
          (polyE * polyIntOp (((1 + polyT) * polyE) * polyD (r_ex 0)) +
            polyE * polyIntOp (r_ex 0 * polyD (r_ex 0))) =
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
        _ = (polyD (r_ex 0) * polyIntOp (R1 * polyD (r_ex 0)) -
              polyD (q_ex 0) * polyIntOp (R2 * polyD (r_ex 0)) -
              R4 * polyIntOp (q_ex 0 * polyD (r_ex 0)) +
              R3 * polyIntOp (r_ex 0 * polyD (r_ex 0))) +
            ((polyD (r_ex 0) * polyIntOp (polyE * polyD (r_ex 0)) +
                (2 + polyT) * polyE * polyIntOp (q_ex 0 * polyD (r_ex 0))) -
              (polyE * polyIntOp (((1 + polyT) * polyE) * polyD (r_ex 0)) +
                polyE * polyIntOp (r_ex 0 * polyD (r_ex 0)))) := by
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

private lemma kpDressedLaxInv_sq_props {S : polyD.PseudoDiffOperator} (hS : posPart S = 1) :
    posPart (kpDressedLaxInv S ^ 2) = 0 ∧
      (kpDressedLaxInv S ^ 2).coeff (-2) = 1 ∧
      (del polyD * kpDressedLaxInv S ^ 2).coeff (-1) = 1 ∧
      kpDressedLaxInv S ^ 2 * kpDressedLax S = kpDressedLax S * kpDressedLaxInv S ^ 2 := by
  have hS_bdd : ∀ i : ℤ, (0 : ℤ) < i → S.coeff i = 0 := fun i hi => by
    have hp := congrArg (fun P : polyD.PseudoDiffOperator => P.coeff i) hS
    rwa [coeff_posPart, ite_eq_left (by omega), coeff_one, ite_eq_right (by omega)] at hp
  have hS0 : S.coeff 0 = 1 := by
    simpa [coeff_posPart, coeff_one] using congrArg (fun P => P.coeff 0) hS
  have hSinv_pos : posPart (dressingInv S) = 1 := by
    apply Derivation.PseudoDiffOperator.ext
    funext i
    rw [coeff_posPart, coeff_one]
    by_cases hi : 0 ≤ i
    · have hc := coeff_dressingInv_eq S i (by omega : (-i).toNat ≤ 0)
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hc
      rw [ite_eq_left hi, hc, coeff_one]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]
  have hSinv_bdd : ∀ i : ℤ, (0 : ℤ) < i → (dressingInv S).coeff i = 0 := fun i hi => by
    have hp := congrArg (fun P : polyD.PseudoDiffOperator => P.coeff i) hSinv_pos
    rwa [coeff_posPart, ite_eq_left (by omega), coeff_one, ite_eq_right (by omega)] at hp
  have hSinv0 : (dressingInv S).coeff 0 = 1 := by
    simpa [coeff_posPart, coeff_one] using congrArg (fun P => P.coeff 0) hSinv_pos
  have hdelInv_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (delInv polyD).coeff i = 0 := fun i hi => by
    rw [coeff_delInv, ite_eq_right (by omega)]
  have hSD_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (S * delInv polyD).coeff i = 0 := fun i hi =>
    coeff_mul_eq_zero_of_gt hS_bdd hdelInv_bdd (by omega)
  have hP_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (kpDressedLaxInv S).coeff i = 0 := fun i hi => by
    rw [kpDressedLaxInv_def]
    exact coeff_mul_eq_zero_of_gt hSD_bdd hSinv_bdd (by omega)
  have hP_pos : posPart (kpDressedLaxInv S) = 0 := by
    apply Derivation.PseudoDiffOperator.ext
    funext i
    rw [coeff_posPart, coeff_zero]
    split_ifs with hi
    · exact hP_bdd i (by omega)
    · rfl
  have hSD_m1 : (S * delInv polyD).coeff (-1) = 1 := by
    rw [coeff_mul_eq hS_bdd hdelInv_bdd (-1)]
    have h0 : Finset.Icc (-1 - (-1 : ℤ)) 0 = {0} := by decide
    have hn : ((0 : ℤ) + (-1) - (-1) + 1).toNat = 1 := by decide
    rw [hn, Finset.range_one, Finset.sum_singleton, h0, Finset.sum_singleton]
    simp [hS0]
  have hP_m1 : (kpDressedLaxInv S).coeff (-1) = 1 := by
    rw [kpDressedLaxInv_def, coeff_mul_eq hSD_bdd hSinv_bdd (-1)]
    have hm1 : Finset.Icc (-1 - (0 : ℤ)) (-1) = {-1} := by decide
    have hn : ((-1 : ℤ) + 0 - (-1) + 1).toNat = 1 := by decide
    rw [hn, Finset.range_one, Finset.sum_singleton, hm1, Finset.sum_singleton]
    simp [hSD_m1, hSinv0]
  have hK_pos : posPart (kpDressedLaxInv S ^ 2) = 0 := by
    rw [pow_two]
    exact posPart_mul_of_posPart_eq_zero hP_pos hP_pos
  have hK_bdd : ∀ i : ℤ, (-2 : ℤ) < i → (kpDressedLaxInv S ^ 2).coeff i = 0 := fun i hi => by
    rw [pow_two]
    exact coeff_mul_eq_zero_of_gt hP_bdd hP_bdd (by omega)
  have hK_m2 : (kpDressedLaxInv S ^ 2).coeff (-2) = 1 := by
    rw [pow_two, coeff_mul_eq hP_bdd hP_bdd (-2)]
    have hm1 : Finset.Icc (-2 - (-1 : ℤ)) (-1) = {-1} := by decide
    have hn : ((-1 : ℤ) + (-1) - (-2) + 1).toNat = 1 := by decide
    rw [hn, Finset.range_one, Finset.sum_singleton, hm1, Finset.sum_singleton]
    simp [hP_m1]
  have hDel_bdd : ∀ i : ℤ, (1 : ℤ) < i → (del polyD).coeff i = 0 := fun i hi => by
    rw [coeff_del, ite_eq_right (by omega)]
  have hDelK_m1 : (del polyD * kpDressedLaxInv S ^ 2).coeff (-1) = 1 := by
    rw [coeff_mul_eq hDel_bdd hK_bdd (-1)]
    have h1 : Finset.Icc (-1 - (-2 : ℤ)) 1 = {1} := by decide
    have hn : ((1 : ℤ) + (-2) - (-1) + 1).toNat = 1 := by decide
    rw [hn, Finset.range_one, Finset.sum_singleton, h1, Finset.sum_singleton]
    simp [hK_m2]
  have hK_comm :
      kpDressedLaxInv S ^ 2 * kpDressedLax S = kpDressedLax S * kpDressedLaxInv S ^ 2 := by
    let P := kpDressedLaxInv S
    let L := kpDressedLax S
    calc
      (P ^ 2) * L = P * (P * L) := by rw [pow_two, mul_assoc]
      _ = P := by rw [kpDressedLaxInv_mul hS, mul_one]
      _ = (L * P) * P := by rw [kpDressedLax_mul_inv hS, one_mul]
      _ = L * (P ^ 2) := by rw [pow_two, mul_assoc]
  exact ⟨hK_pos, hK_m2, hDelK_m1, hK_comm⟩

private noncomputable def innerBimoduleDeriv (G : polyD.PseudoDiffOperator) :
    TauCeti.BimoduleDerivation ℚ polyD.PseudoDiffOperator polyD.PseudoDiffOperator where
  toFun P := G * P - P * G
  map_add' P Q := by noncomm_ring
  map_smul' r P := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' P Q := by
    change G * (P * Q) - (P * Q) * G = P * (G * Q - Q * G) + (G * P - P * G) * Q
    noncomm_ring

private theorem innerBimoduleDeriv_apply (G P : polyD.PseudoDiffOperator) :
    innerBimoduleDeriv G P = G * P - P * G := rfl

/-- Separation witness on `L_c ≠ ∂` showing that the commutant flow-compatibility condition
`[-L_c, Yk^* + Yk] = 0` alone does not force skew-adjointness `Y_k^* = -Y_k`: taking
`Ak = ckpGenerator L_c M_c 1 3`, `Yk = Y3_c + L_c⁻²` (`posPart Yk = 0`), and
`δstar = [-(Ak)_- + Y3_c, ·]` satisfies every flow-compatibility hypothesis of
`cckpYOperator_constraint_of_flow` and `[-L_c, Yk^* + Yk] = 0`, yet `formalAdjoint Yk ≠ -Yk`. -/
theorem erratum_lemma32_ckp_counterexample :
    let Ak := ckpGenerator L_c M_c 1 3
    let G := -negPart Ak + Y3_c
    let Yk := Y3_c + kpDressedLaxInv S_c ^ 2
    ∃ δstar : TauCeti.BimoduleDerivation ℚ polyD.PseudoDiffOperator polyD.PseudoDiffOperator,
      (∀ P : polyD.PseudoDiffOperator, δstar P = G * P - P * G) ∧
      L_c ≠ del polyD ∧
      posPart Yk = 0 ∧
      formalAdjoint L_c = -L_c ∧
      formalAdjoint Ak = -Ak ∧
      δstar L_c = (-negPart Ak + Yk) * L_c - L_c * (-negPart Ak + Yk) ∧
      δstar (formalAdjoint L_c) = formalAdjoint (δstar L_c) ∧
      δstar (formalAdjoint L_c) = -δstar L_c ∧
      (-L_c) * (formalAdjoint Yk + Yk) - (formalAdjoint Yk + Yk) * (-L_c) = 0 ∧
      formalAdjoint Yk ≠ -Yk := by
  have hw := cckp_nonvacuity_witness
  have hSc_pos : posPart S_c = 1 := hw.2.1
  have hSc_dress : kpDressedLax S_c = L_c := hw.2.2.2.1
  have hLc_adj : formalAdjoint L_c = -L_c := hw.2.2.2.2.1
  have hMc_adj : formalAdjoint M_c = M_c := hw.2.2.2.2.2.1
  have hY3c_pos : posPart Y3_c = 0 := hw.2.2.2.2.2.2.1
  have hY3c_adj : formalAdjoint Y3_c = -Y3_c := hw.2.2.2.2.2.2.2.1
  have hK := kpDressedLaxInv_sq_props hSc_pos
  let Ak := ckpGenerator L_c M_c 1 3
  let G := -negPart Ak + Y3_c
  let K := kpDressedLaxInv S_c ^ 2
  let Yk := Y3_c + K
  let δstar := innerBimoduleDeriv G
  have hAk : formalAdjoint Ak = -Ak := ckpGenerator_formalAdjoint hLc_adj hMc_adj 1 3
  have hG_adj : formalAdjoint G = -G := by
    have hAk_neg : formalAdjoint (negPart Ak) = -negPart Ak := by
      rw [formalAdjoint_negPart, hAk, Derivation.PseudoDiffOperator.negPart_neg]
    dsimp only [G]
    rw [formalAdjoint_add, formalAdjoint_neg, hAk_neg, hY3c_adj]
    abel
  have hK_comm : K * L_c = L_c * K := by
    have hc := hK.2.2.2
    rwa [hSc_dress] at hc
  have hLstar : δstar L_c = (-negPart Ak + Yk) * L_c - L_c * (-negPart Ak + Yk) := by
    have hGY : -negPart Ak + Yk = G + K := by dsimp only [G, Yk]; abel
    rw [innerBimoduleDeriv_apply, hGY]
    conv_rhs => rw [add_mul, mul_add]
    dsimp only [G]
    rw [hK_comm]
    noncomm_ring
  have hδ_adj : δstar (formalAdjoint L_c) = formalAdjoint (δstar L_c) := by
    dsimp only [δstar]
    rw [innerBimoduleDeriv_apply, innerBimoduleDeriv_apply, formalAdjoint_sub, formalAdjoint_mul,
      formalAdjoint_mul, hG_adj]
    noncomm_ring
  have hδL_adj : δstar (formalAdjoint L_c) = -δstar L_c := by
    dsimp only [δstar]
    rw [innerBimoduleDeriv_apply, innerBimoduleDeriv_apply, hLc_adj]
    noncomm_ring
  have hcomm : (-L_c) * (formalAdjoint Yk + Yk) - (formalAdjoint Yk + Yk) * (-L_c) = 0 :=
    cckpYOperator_constraint_of_flow hLc_adj hAk hLstar hδ_adj hδL_adj
  have hP_adj : formalAdjoint (kpDressedLaxInv S_c) = -kpDressedLaxInv S_c := by
    let P := kpDressedLaxInv S_c
    have hLP : L_c * P = 1 := by rw [← hSc_dress]; exact kpDressedLax_mul_inv hSc_pos
    have h1 := congrArg formalAdjoint hLP
    rw [formalAdjoint_mul, formalAdjoint_one, hLc_adj] at h1
    calc
      formalAdjoint P = formalAdjoint P * ((-L_c) * (-P)) := by
        rw [neg_mul_neg, hLP, mul_one]
      _ = (formalAdjoint P * (-L_c)) * (-P) := by rw [mul_assoc]
      _ = -P := by rw [h1, one_mul]
  have hK_adj : formalAdjoint K = K := by
    dsimp only [K]
    rw [pow_two, formalAdjoint_mul, hP_adj, neg_mul_neg]
  have hYk_ne : formalAdjoint Yk ≠ -Yk := by
    intro hbad
    have hsum0 : formalAdjoint Yk + Yk = 0 := add_eq_zero_iff_eq_neg.mpr hbad
    have hsum2 : formalAdjoint Yk + Yk = (2 : ℚ) • K := by
      dsimp only [Yk]
      rw [formalAdjoint_add, hY3c_adj, hK_adj, two_smul]
      abel
    rw [hsum2] at hsum0
    have hc := congrArg (fun Q : polyD.PseudoDiffOperator => (Q.coeff (-2)).coeff 0) hsum0
    rw [coeff_smul, hK.2.1, coeff_zero, poly_coeff_zero, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_one] at hc
    split_ifs at hc
    · norm_num at hc
    · contradiction
  refine ⟨δstar, fun P => innerBimoduleDeriv_apply G P, hw.1, ?_, hLc_adj, hAk, hLstar, hδ_adj,
    hδL_adj, hcomm, hYk_ne⟩
  rw [posPart_add, hY3c_pos, hK.1, add_zero]

/-- Separation witness on `L_b ≠ ∂` showing that the BKP commutant flow-compatibility condition
alone does not force `Y_k^* ∂ = -∂ Y_k`: taking `Ak = 0`, `Yk = L_b⁻²` (`posPart Yk = 0`,
`Yk ≠ 0`), and `δstar = 0` (`mapDerivation (δ := 0)`) satisfies every flow-compatibility
hypothesis of `cbkpYOperator_constraint_of_flow` and the commutant equation
`L_b^* (Yk^* ∂ + ∂ Yk) + (Yk^* ∂ + ∂ Yk) L_b = 0`, yet `formalAdjoint Yk * ∂ ≠ -∂ Yk`. -/
theorem erratum_lemma42_bkp_counterexample :
    let Ak : polyD.PseudoDiffOperator := 0
    let Yk := kpDressedLaxInv S_b ^ 2
    let δstar := mapDerivation (D := polyD) (δ := (0 : Derivation ℚ DiffPoly DiffPoly))
      (fun _ => (map_zero polyD).symm)
    L_b ≠ del polyD ∧
      posPart Yk = 0 ∧
      Yk ≠ 0 ∧
      formalAdjoint L_b * del polyD = -del polyD * L_b ∧
      formalAdjoint (negPart Ak) * del polyD = -del polyD * negPart Ak ∧
      δstar L_b = (-negPart Ak + Yk) * L_b - L_b * (-negPart Ak + Yk) ∧
      δstar (formalAdjoint L_b) = formalAdjoint (δstar L_b) ∧
      δstar (formalAdjoint L_b) * del polyD = -del polyD * δstar L_b ∧
      formalAdjoint L_b * (formalAdjoint Yk * del polyD + del polyD * Yk) +
        (formalAdjoint Yk * del polyD + del polyD * Yk) * L_b = 0 ∧
      formalAdjoint Yk * del polyD ≠ -del polyD * Yk := by
  have hw := cbkp_nonvacuity_witness
  have hSb_pos : posPart S_b = 1 := hw.2.1
  have hSb_dress : kpDressedLax S_b = L_b := hw.2.2.2.1
  have hLb_adj : formalAdjoint L_b * del polyD = -del polyD * L_b := hw.2.2.2.2.1
  have hK := kpDressedLaxInv_sq_props hSb_pos
  let Ak : polyD.PseudoDiffOperator := 0
  let Yk := kpDressedLaxInv S_b ^ 2
  let δstar := mapDerivation (D := polyD) (δ := (0 : Derivation ℚ DiffPoly DiffPoly))
    (fun _ => (map_zero polyD).symm)
  have hδ_zero : ∀ P : polyD.PseudoDiffOperator, δstar P = 0 := fun P => by
    apply Derivation.PseudoDiffOperator.ext
    funext i
    rw [coeff_mapDerivation, coeff_zero]
    rfl
  have hAk_neg : formalAdjoint (negPart Ak) * del polyD = -del polyD * negPart Ak := by
    simp [Ak]
  have hK_comm : Yk * L_b = L_b * Yk := by
    have hc := hK.2.2.2
    rwa [hSb_dress] at hc
  have hLstar : δstar L_b = (-negPart Ak + Yk) * L_b - L_b * (-negPart Ak + Yk) := by
    dsimp only [Ak]
    rw [hδ_zero, Derivation.PseudoDiffOperator.negPart_zero, neg_zero, zero_add, hK_comm, sub_self]
  have hδ_adj : δstar (formalAdjoint L_b) = formalAdjoint (δstar L_b) := by
    rw [hδ_zero, hδ_zero, formalAdjoint_zero]
  have hδL_adj : δstar (formalAdjoint L_b) * del polyD = -del polyD * δstar L_b := by
    rw [hδ_zero, hδ_zero, zero_mul, mul_zero]
  have hcomm : formalAdjoint L_b * (formalAdjoint Yk * del polyD + del polyD * Yk) +
      (formalAdjoint Yk * del polyD + del polyD * Yk) * L_b = 0 :=
    cbkpYOperator_constraint_of_flow hLb_adj hAk_neg hLstar hδ_adj hδL_adj
  have hYk_ne0 : Yk ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : polyD.PseudoDiffOperator => Q.coeff (-2)) h0
    rw [hK.2.1, coeff_zero] at hc
    exact one_ne_zero hc
  have hP_adj : formalAdjoint (kpDressedLaxInv S_b) * del polyD =
      -del polyD * kpDressedLaxInv S_b := by
    let P := kpDressedLaxInv S_b
    have hLP : L_b * P = 1 := by rw [← hSb_dress]; exact kpDressedLax_mul_inv hSb_pos
    have h1 : del polyD * P = formalAdjoint P * (formalAdjoint L_b * del polyD) * P := by
      calc
        del polyD * P = (formalAdjoint P * formalAdjoint L_b) * del polyD * P := by
          have hLP_adj : formalAdjoint P * formalAdjoint L_b = 1 := by
            rw [← formalAdjoint_mul, hLP, formalAdjoint_one]
          rw [hLP_adj, one_mul]
        _ = formalAdjoint P * (formalAdjoint L_b * del polyD) * P := by simp only [mul_assoc]
    rw [hLb_adj] at h1
    have h2 : del polyD * P = -formalAdjoint P * del polyD := by
      calc
        del polyD * P = formalAdjoint P * (-del polyD * L_b) * P := h1
        _ = -formalAdjoint P * del polyD * (L_b * P) := by noncomm_ring
        _ = -formalAdjoint P * del polyD := by rw [hLP, mul_one]
    have h3 := congrArg Neg.neg h2
    simpa [neg_mul] using h3.symm
  have hYk_adj : formalAdjoint Yk * del polyD = del polyD * Yk := by
    let P := kpDressedLaxInv S_b
    change formalAdjoint (P ^ 2) * del polyD = del polyD * P ^ 2
    rw [pow_two, formalAdjoint_mul, mul_assoc, hP_adj, neg_mul, mul_neg, ← mul_assoc, hP_adj]
    noncomm_ring
  have hYk_ne : formalAdjoint Yk * del polyD ≠ -del polyD * Yk := by
    intro hbad
    have hsum0 : formalAdjoint Yk * del polyD + del polyD * Yk = 0 := by
      rw [hbad]; noncomm_ring
    rw [hYk_adj, ← two_smul ℚ (del polyD * Yk)] at hsum0
    have hc := congrArg (fun Q : polyD.PseudoDiffOperator => (Q.coeff (-1)).coeff 0) hsum0
    rw [coeff_smul, hK.2.2.1, coeff_zero, poly_coeff_zero, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_one] at hc
    split_ifs at hc
    · norm_num at hc
    · contradiction
  exact ⟨hw.1, hK.1, hYk_ne0, hLb_adj, hAk_neg, hLstar, hδ_adj, hδL_adj, hcomm, hYk_ne⟩

end Lemma32And42Errata

end Papers.arxiv_1007_2701

end
