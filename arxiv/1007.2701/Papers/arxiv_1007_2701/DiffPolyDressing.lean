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

public import Papers.arxiv_1007_2701.KPHierarchy
public import TauCeti.Algebra.MvPolynomial.Fin.Two

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Polynomial Differential Algebra and Triangular Sato Dressing

This module constructs an explicit differential `ℚ`-algebra on `DiffPoly := MvPolynomial (Fin 2) ℚ`
with derivation `polyD = ∂_T + E ∂_E` (`T = X 0`, `E = X 1`), boundary ideal `polyJ = Ideal.span
{E}`, and an everywhere-defined right-inverse `ℚ`-linear antiderivative `polyIntOp` that restricts
to a two-sided inverse of `polyD` on `polyJ`. Over this algebra, `dressedOp L` constructs a genuine
triangular Sato dressing operator `S = 1 + S_-` satisfying `kpDressedLax S = L` as well as the
CKP (`S^* = S⁻¹`) and BKP (`S^* = ∂ S⁻¹ ∂⁻¹`) formal-adjoint identities whenever `(L)_-` has
coefficients in `polyJ`.

## Main declarations

- `DiffPoly`, `polyT`, `polyE`, `polyD`, `polyJ`, and `polyIntOp`.
- `dressedOp`, `dressedOp_posPart`, and `kpDressedLax_dressedOp`.
- `dressedOp_ckp_formalAdjoint` and `dressedOp_bkp_formalAdjoint`.
- `orlovShulmanM_coeff_zero_and_neg_one`: explicit leading coefficients of `M = S T S⁻¹`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Sections 2–4 (Sato dressing,
  Orlov–Shulman operator `M = S Γ S⁻¹`, and CKP/BKP formal-adjoint constraints).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

section DiffPolyAlgebra

/-- Bivariate polynomial ring `ℚ[T, E]` serving as the concrete differential `ℚ`-algebra. -/
abbrev DiffPoly : Type := MvPolynomial (Fin 2) ℚ

/-- Coordinate `T = X 0` in `ℚ[T, E]`. -/
noncomputable abbrev polyT : DiffPoly := MvPolynomial.X 0

/-- Unfolding lemma for `polyT`. -/
theorem polyT_def : polyT = MvPolynomial.X 0 := rfl

/-- Boundary coordinate `E = X 1` in `ℚ[T, E]`. -/
noncomputable abbrev polyE : DiffPoly := MvPolynomial.X 1

/-- Unfolding lemma for `polyE`. -/
theorem polyE_def : polyE = MvPolynomial.X 1 := rfl

/-- Differential derivation `D = ∂_T + E ∂_E` on `ℚ[T, E]`. -/
@[expose] noncomputable def polyD : Derivation ℚ DiffPoly DiffPoly :=
  MvPolynomial.pderiv 0 + polyE • MvPolynomial.pderiv 1

/-- Unfolding lemma for `polyD`. -/
theorem polyD_def : polyD = MvPolynomial.pderiv 0 + polyE • MvPolynomial.pderiv 1 := rfl

@[simp] theorem polyD_T : polyD polyT = 1 := by
  rw [polyD_def, add_apply, smul_apply, smul_eq_mul, polyT]; simp

@[simp] theorem polyD_E : polyD polyE = polyE := by
  rw [polyD_def, add_apply, smul_apply, smul_eq_mul, polyE]; simp

private lemma diffPoly_coeff_add (p q : DiffPoly) (s : Fin 2 →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) s

private lemma diffPoly_coeff_zero (s : Fin 2 →₀ ℕ) : (0 : DiffPoly).coeff s = 0 := rfl

private lemma polyD_monomial (s : Fin 2 →₀ ℕ) (c : ℚ) :
    polyD (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - Finsupp.single 0 1) (c * (s 0 : ℚ)) +
        MvPolynomial.monomial s (c * (s 1 : ℚ)) := by
  rw [polyD_def, add_apply, smul_apply, smul_eq_mul, polyE,
    MvPolynomial.pderiv_monomial, MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial,
    nsmul_eq_mul, mul_comm (s 1 : ℚ) c]

/-- Boundary ideal `J = ⟨E⟩ ⊆ ℚ[T, E]` on which `polyD` is bijective. -/
@[expose] noncomputable def polyJ : Ideal DiffPoly := Ideal.span {polyE}

/-- Unfolding lemma for `polyJ`. -/
theorem polyJ_def : polyJ = Ideal.span {polyE} := rfl

/-- Membership in `polyJ` holds iff all `E`-free monomial coefficients vanish. -/
theorem mem_polyJ_iff (x : DiffPoly) :
    x ∈ polyJ ↔ ∀ s : Fin 2 →₀ ℕ, s 1 = 0 → x.coeff s = 0 := by
  constructor
  · intro hx s hs
    rw [polyJ_def, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, ha⟩ := hx
    rw [← ha, mul_comm a polyE, polyE, MvPolynomial.coeff_X_mul']
    have hnot : (1 : Fin 2) ∉ s.support := by simp [Finsupp.mem_support_iff, hs]
    exact ite_eq_right hnot
  · intro hx
    rw [MvPolynomial.as_sum x]
    refine polyJ.sum_mem fun s hs => ?_
    have hs1 : 1 ≤ s 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp hs) (hx s (by omega))
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ s := fun i => by
      fin_cases i <;> simp [hs1]
    have hfac : MvPolynomial.monomial s (x.coeff s) =
        MvPolynomial.monomial (s - Finsupp.single 1 1) (x.coeff s) * polyE := by
      rw [polyE, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, tsub_add_cancel_of_le hle,
        mul_one]
    rw [hfac, polyJ_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton polyE))

/-- The ideal `polyJ` is closed under `polyD`. -/
theorem polyJ_deriv : ∀ x ∈ polyJ, polyD x ∈ polyJ := by
  intro x hx
  rw [mem_polyJ_iff] at hx ⊢
  intro s hs
  rw [polyD_def, add_apply, smul_apply, smul_eq_mul, diffPoly_coeff_add,
    MvPolynomial.coeff_pderiv, polyE, MvPolynomial.coeff_X_mul']
  have hx0 : x.coeff (s + Finsupp.single 0 1) = 0 := by
    refine hx (s + Finsupp.single 0 1) ?_
    simp [hs]
  have hnot : (1 : Fin 2) ∉ s.support := by simp [Finsupp.mem_support_iff, hs]
  simp [hx0, hnot]

/-- `polyD` has trivial kernel on `polyJ`. -/
theorem polyD_inj_on_polyJ {x : DiffPoly} (hx : x ∈ polyJ) (hDx : polyD x = 0) : x = 0 := by
  by_contra hne
  have hsupp : x.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image x.support (fun t => t 0) hsupp
  have hs1 : 1 ≤ s 1 := by
    by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp hs_mem) ((mem_polyJ_iff x).mp hx s (by omega))
  have hc := congrArg (fun p : DiffPoly => p.coeff s) hDx
  rw [polyD_def, add_apply, smul_apply, smul_eq_mul, diffPoly_coeff_add,
    diffPoly_coeff_zero, MvPolynomial.coeff_pderiv, polyE, MvPolynomial.coeff_X_mul'] at hc
  have hnot : s + Finsupp.single 0 1 ∉ x.support := by
    intro hmem
    have hle := hs_max (s + Finsupp.single 0 1) hmem
    simp at hle
  have hcoeff0 : x.coeff (s + Finsupp.single 0 1) = 0 :=
    MvPolynomial.notMem_support_iff.mp hnot
  have h1mem : (1 : Fin 2) ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
  have hs_sub : s - Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 = s := by
    ext i; fin_cases i <;> simp; omega
  have hs_sub1 : ((s - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = s 1 - 1 := by
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true]
  rw [hcoeff0, zero_mul, zero_add, ite_eq_left h1mem, MvPolynomial.coeff_pderiv, hs_sub,
    hs_sub1, Nat.cast_sub hs1, Nat.cast_one, sub_add_cancel] at hc
  have hs1_ne : ((s 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (MvPolynomial.mem_support_iff.mp hs_mem) (mul_eq_zero.mp hc |>.resolve_right hs1_ne)

private noncomputable def monoInt (s : Fin 2 →₀ ℕ) : DiffPoly :=
  if s 1 = 0 then
    (((s 0 : ℚ) + 1)⁻¹) • MvPolynomial.monomial (Finsupp.single 0 (s 0 + 1)) 1
  else
    ∑ r ∈ Finset.range (s 0 + 1),
      (((-1 : ℚ) ^ r * ((Nat.descFactorial (s 0) r : ℕ) : ℚ)) / ((s 1 : ℚ) ^ (r + 1))) •
        MvPolynomial.monomial (Finsupp.single 0 (s 0 - r) + Finsupp.single 1 (s 1)) 1

private lemma fin_two_single_sum (s : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) = s := by
  ext i; fin_cases i <;> simp

private lemma polyD_monoInt (s : Fin 2 →₀ ℕ) : polyD (monoInt s) = MvPolynomial.monomial s 1 := by
  by_cases hs1 : s 1 = 0
  · have hs_eq : Finsupp.single 0 (s 0) = s := by
      simpa [hs1] using fin_two_single_sum s
    rw [monoInt, ite_eq_left hs1, polyD.map_smul, polyD_monomial]
    have hc0 : (Finsupp.single (0 : Fin 2) (s 0 + 1)) 0 = s 0 + 1 := by simp
    have hc1 : (Finsupp.single (0 : Fin 2) (s 0 + 1)) 1 = 0 := by simp
    have hsub : Finsupp.single (0 : Fin 2) (s 0 + 1) - Finsupp.single 0 1 =
        Finsupp.single 0 (s 0) := by
      ext i; fin_cases i <;> simp
    rw [hc0, hc1, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, add_zero, one_mul,
      hsub, hs_eq, MvPolynomial.smul_monomial, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ (by positivity)]
  · rw [monoInt, ite_eq_right hs1, map_sum]
    let j := s 0
    let k := s 1
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs1
    let step : ℕ → DiffPoly := fun r =>
      if r ≤ j then
        (((-1 : ℚ) ^ r * ((Nat.descFactorial j r : ℕ) : ℚ)) / ((k : ℚ) ^ r)) •
          MvPolynomial.monomial (Finsupp.single 0 (j - r) + Finsupp.single 1 k) 1
      else 0
    have hterm : ∀ r ∈ Finset.range (j + 1),
        polyD ((((-1 : ℚ) ^ r * ((Nat.descFactorial j r : ℕ) : ℚ)) / ((k : ℚ) ^ (r + 1))) •
          MvPolynomial.monomial (Finsupp.single 0 (j - r) + Finsupp.single 1 k) 1) =
        step r - step (r + 1) := by
      intro r hr
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [polyD.map_smul, polyD_monomial]
      have h0 :
          ((Finsupp.single (0 : Fin 2) (j - r) + Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 0) =
            j - r := by
        simp
      have h1 :
          ((Finsupp.single (0 : Fin 2) (j - r) + Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 1) =
            k := by
        simp
      rw [h0, h1, one_mul, one_mul, smul_add, MvPolynomial.smul_monomial,
        MvPolynomial.smul_monomial]
      have h2 :
          MvPolynomial.monomial (Finsupp.single 0 (j - r) + Finsupp.single 1 k)
            (((-1 : ℚ) ^ r * (j.descFactorial r : ℚ) / (k : ℚ) ^ (r + 1)) • (k : ℚ)) =
          step r := by
        simp only [step, ite_eq_left hrj, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        congr 1; rw [pow_succ]; field_simp [hk_ne]
      have h1term :
          MvPolynomial.monomial (Finsupp.single 0 (j - r) + Finsupp.single 1 k - Finsupp.single 0 1)
            (((-1 : ℚ) ^ r * (j.descFactorial r : ℚ) / (k : ℚ) ^ (r + 1)) •
              ((j - r : ℕ) : ℚ)) =
          -step (r + 1) := by
        rcases eq_or_lt_of_le hrj with rfl | hlt
        · simp [step]
        · have hsucc_le : r + 1 ≤ j := hlt
          have hsub_exp : Finsupp.single (0 : Fin 2) (j - r) + Finsupp.single 1 k -
              Finsupp.single 0 1 = Finsupp.single 0 (j - (r + 1)) + Finsupp.single 1 k := by
            ext i; fin_cases i <;> simp; omega
          rw [hsub_exp]
          simp only [step, ite_eq_left hsucc_le, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
            ← map_neg (MvPolynomial.monomial _)]
          congr 1; rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]; ring
      rw [h2, h1term, add_comm, sub_eq_add_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' step (j + 1)]
    have hs0 : step 0 = MvPolynomial.monomial s 1 := by simp [step, j, k, fin_two_single_sum]
    have hsj : step (j + 1) = 0 := by simp [step]
    rw [hs0, hsj, sub_zero]

/-- Explicit two-sided `ℚ`-linear antiderivative `intOp` on `ℚ[T, E]`. -/
noncomputable def polyIntOp : DiffPoly →ₗ[ℚ] DiffPoly where
  toFun p := ∑ s ∈ p.support, p.coeff s • monoInt s
  map_add' p q := by
    classical
    have hadd : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    rw [Finset.sum_subset hadd fun s _ hs => by
          rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul],
        Finset.sum_subset hp fun s _ hs => by
          rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul],
        Finset.sum_subset hq fun s _ hs => by
          rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul],
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [diffPoly_coeff_add, add_smul]
  map_smul' c p := by
    classical
    rw [RingHom.id_apply, Finset.smul_sum,
      Finset.sum_subset (MvPolynomial.support_smul : (c • p).support ⊆ p.support)
        fun s _ hs => by
          have h0 : (c • p).coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
          rw [h0, zero_smul]]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_smul, smul_assoc]

/-- Right-inverse property `polyD (polyIntOp a) = a` on all of `ℚ[T, E]`. -/
theorem polyD_polyIntOp (a : DiffPoly) : polyD (polyIntOp a) = a := by
  change polyD (∑ s ∈ a.support, a.coeff s • monoInt s) = a
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum a]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [polyD.map_smul, polyD_monoInt, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma coeff_monoInt_eq_zero_of_ne (t s : Fin 2 →₀ ℕ) (hne : t 1 ≠ s 1) :
    (monoInt t).coeff s = 0 := by
  rw [monoInt]
  split_ifs with ht
  · have hne_exp : Finsupp.single (0 : Fin 2) (t 0 + 1) ≠ s := by
      intro heq
      have hc := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp only [Finsupp.single_apply, Fin.reduceEq, ite_false] at hc
      exact hne (ht.trans hc)
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, ite_eq_right hne_exp,
      mul_zero]
  · rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne_exp : Finsupp.single (0 : Fin 2) (t 0 - r) + Finsupp.single 1 (t 1) ≠ s := by
      intro heq
      have hc := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, ite_true,
        zero_add] at hc
      exact hne hc
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, ite_eq_right hne_exp,
      mul_zero]

private lemma coeff_polyIntOp_eq_zero_of_one {p : DiffPoly} {s : Fin 2 →₀ ℕ}
    (hp : ∀ t : Fin 2 →₀ ℕ, t 1 = s 1 → p.coeff t = 0) :
    (polyIntOp p).coeff s = 0 := by
  change (∑ t ∈ p.support, p.coeff t • monoInt t).coeff s = 0
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hteq : t 1 = s 1
  · simp [hp t hteq]
  · simp [coeff_monoInt_eq_zero_of_ne t s hteq]

/-- `polyJ` is preserved by `polyIntOp`. -/
theorem polyJ_intOp : ∀ x ∈ polyJ, polyIntOp x ∈ polyJ := by
  intro x hx
  rw [mem_polyJ_iff] at hx ⊢
  intro s hs
  exact coeff_polyIntOp_eq_zero_of_one fun t ht => hx t (ht.trans hs)

/-- `polyIntOp` is a two-sided inverse to `polyD` on `polyJ`. -/
theorem polyJ_int_deriv : ∀ x ∈ polyJ, polyIntOp (polyD x) = x := by
  intro x hx
  have hdiff : x - polyIntOp (polyD x) ∈ polyJ :=
    polyJ.sub_mem hx (polyJ_intOp _ (polyJ_deriv x hx))
  have hker : polyD (x - polyIntOp (polyD x)) = 0 := by rw [map_sub, polyD_polyIntOp, sub_self]
  exact (sub_eq_zero.mp (polyD_inj_on_polyJ hdiff hker)).symm

/-- Predicate asserting that every monomial in `x` has `E`-degree at least `m`. -/
@[expose] def HasEDeg (m : ℕ) (x : DiffPoly) : Prop :=
  ∀ s : Fin 2 →₀ ℕ, s 1 < m → x.coeff s = 0

/-- Elements of `polyJ` have `E`-degree at least `1`. -/
theorem hasEDeg_one_of_mem {x : DiffPoly} (hx : x ∈ polyJ) : HasEDeg 1 x :=
  fun s hs => (mem_polyJ_iff x).mp hx s (by omega)

/-- Negation preserves `HasEDeg m`. -/
theorem hasEDeg_neg {m : ℕ} {x : DiffPoly} (hx : HasEDeg m x) : HasEDeg m (-x) :=
  fun s hs => by rw [MvPolynomial.coeff_neg, hx s hs, neg_zero]

/-- Multiplication adds `E`-degree lower bounds. -/
theorem hasEDeg_mul {m₁ m₂ : ℕ} {x y : DiffPoly} (hx : HasEDeg m₁ x) (hy : HasEDeg m₂ y) :
    HasEDeg (m₁ + m₂) (x * y) := by
  intro s hs
  rw [MvPolynomial.as_sum x, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hu1 : m₁ ≤ u 1 := by
    by_contra hlt; exact (MvPolynomial.mem_support_iff.mp hu) (hx u (by omega))
  rw [MvPolynomial.as_sum y, Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hv2 : m₂ ≤ v 1 := by
    by_contra hlt; exact (MvPolynomial.mem_support_iff.mp hv) (hy v (by omega))
  rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exfalso; have hc := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp at hc; omega
  · rfl

/-- `polyIntOp` preserves `HasEDeg m`. -/
theorem hasEDeg_polyIntOp {m : ℕ} {x : DiffPoly} (hx : HasEDeg m x) :
    HasEDeg m (polyIntOp x) := by
  intro s hs
  exact coeff_polyIntOp_eq_zero_of_one fun t ht => hx t (ht ▸ hs)

end DiffPolyAlgebra

section DressingOperators

private lemma coeff_polyJ_iterDeriv {x : DiffPoly} (hx : x ∈ polyJ) (j : ℕ) :
    iterDeriv polyD j x ∈ polyJ := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [iterDeriv_succ]; exact polyJ_deriv _ ih

/-- Predicate asserting that every coefficient of `P` lies in `polyJ`. -/
@[expose] def OpCoeffInJ (P : polyD.PseudoDiffOperator) : Prop :=
  ∀ i : ℤ, P.coeff i ∈ polyJ

/-- `ofCoeff polyD a` has coefficients in `polyJ` whenever `a ∈ polyJ`. -/
theorem opCoeffInJ_ofCoeff {a : DiffPoly} (ha : a ∈ polyJ) : OpCoeffInJ (ofCoeff polyD a) := by
  intro i
  rw [coeff_ofCoeff]
  split_ifs
  · exact ha
  · exact polyJ.zero_mem

/-- Addition preserves `OpCoeffInJ`. -/
theorem opCoeffInJ_add {P Q : polyD.PseudoDiffOperator}
    (hP : OpCoeffInJ P) (hQ : OpCoeffInJ Q) : OpCoeffInJ (P + Q) :=
  fun i => polyJ.add_mem (hP i) (hQ i)

/-- Left multiplication by an `OpCoeffInJ` operator remains in `OpCoeffInJ`. -/
theorem opCoeffInJ_mul_left {P : polyD.PseudoDiffOperator} (hP : OpCoeffInJ P)
    (Q : polyD.PseudoDiffOperator) : OpCoeffInJ (P * Q) := by
  intro k
  obtain ⟨N₁, hN₁⟩ := P.bddAbove
  obtain ⟨N₂, hN₂⟩ := Q.bddAbove
  rw [coeff_mul_eq hN₁ hN₂ k]
  refine polyJ.sum_mem fun j _ => polyJ.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact polyJ.mul_mem_left _ (polyJ.mul_mem_right _ (hP i))

/-- Right multiplication by an `OpCoeffInJ` operator remains in `OpCoeffInJ`. -/
theorem opCoeffInJ_mul_right (P : polyD.PseudoDiffOperator)
    {Q : polyD.PseudoDiffOperator} (hQ : OpCoeffInJ Q) : OpCoeffInJ (P * Q) := by
  intro k
  obtain ⟨N₁, hN₁⟩ := P.bddAbove
  obtain ⟨N₂, hN₂⟩ := Q.bddAbove
  rw [coeff_mul_eq hN₁ hN₂ k]
  refine polyJ.sum_mem fun j _ => polyJ.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact polyJ.mul_mem_left _ (polyJ.mul_mem_left _ (coeff_polyJ_iterDeriv (hQ _) j))

/-- Formal adjoint preserves `OpCoeffInJ`. -/
theorem opCoeffInJ_formalAdjoint {P : polyD.PseudoDiffOperator} (hP : OpCoeffInJ P) :
    OpCoeffInJ (formalAdjoint P) := by
  intro k
  obtain ⟨N, hN⟩ := P.bddAbove
  rw [coeff_formalAdjoint_eq hN k]
  refine polyJ.sum_mem fun j _ => ?_
  rw [Algebra.smul_def]
  exact polyJ.mul_mem_left _ (coeff_polyJ_iterDeriv (hP _) j)

private lemma coeff_del_mul (S : polyD.PseudoDiffOperator) (k : ℤ) :
    (del polyD * S).coeff k = S.coeff (k - 1) + polyD (S.coeff k) := by
  obtain ⟨N, hN⟩ := S.bddAbove
  have hdel : ∀ i : ℤ, (1 : ℤ) < i → (del polyD).coeff i = 0 := fun i hi => by
    rw [coeff_del, ite_eq_right (by omega)]
  rw [coeff_mul_eq hdel hN k]
  by_cases hk : k ≤ N + 1
  · have hsum_i : ∀ j : ℕ,
        (∑ i ∈ Finset.Icc (k - N) 1, genBinom i j •
          ((del polyD).coeff i * iterDeriv polyD j (S.coeff (k + j - i)))) =
        genBinom 1 j • iterDeriv polyD j (S.coeff (k + j - 1)) := fun j => by
      rw [Finset.sum_eq_single 1]
      · simp [coeff_del]
      · intro i _ hi; simp [coeff_del, hi]
      · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp_rw [hsum_i]
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · simp only [show (1 + N - (N + 1) + 1).toNat = 1 by omega, Finset.range_one,
        Finset.sum_singleton, genBinom_zero, iterDeriv_zero, one_smul, Nat.cast_zero, add_zero,
        add_sub_cancel_right]
      rw [hN (N + 1) (by omega), map_zero, add_zero]
    · have hlen : 2 ≤ (1 + N - k + 1).toNat := by omega
      have hj0 : ∀ j ∈ Finset.range (1 + N - k + 1).toNat, 1 < j →
          genBinom (1 : ℤ) j • iterDeriv polyD j (S.coeff (k + j - 1)) = 0 := fun j _ hj => by
        have hgb : genBinom (1 : ℤ) j = 0 := by
          have h := genBinom_natCast 1 j
          rwa [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero] at h
        rw [hgb, zero_smul]
      rw [← Finset.sum_subset (Finset.range_mono hlen) fun j hj1 hj2 =>
          hj0 j hj1 (by simp only [Finset.mem_range] at hj2; omega),
        Finset.sum_range_succ, Finset.sum_range_one]
      have hgb1 : genBinom (1 : ℤ) 1 = 1 := by simpa using genBinom_natCast 1 1
      simp [genBinom_zero, hgb1, add_sub_cancel_right]
  · have hlen : (1 + N - k + 1).toNat = 0 := by omega
    rw [hlen, Finset.range_zero, Finset.sum_empty, hN (k - 1) (by omega), hN k (by omega),
      map_zero, add_zero]

private lemma coeff_mul_del (S : polyD.PseudoDiffOperator) (k : ℤ) :
    (S * del polyD).coeff k = S.coeff (k - 1) := by
  obtain ⟨N, hN⟩ := S.bddAbove
  have hdel : ∀ i : ℤ, (1 : ℤ) < i → (del polyD).coeff i = 0 := fun i hi => by
    rw [coeff_del, ite_eq_right (by omega)]
  rw [coeff_mul_eq hN hdel k]
  by_cases hk : k ≤ N + 1
  · have hpos : 1 ≤ (N + 1 - k + 1).toNat := by omega
    have hj0 : ∀ j ∈ Finset.range (N + 1 - k + 1).toNat, 0 < j →
        ∑ i ∈ Finset.Icc (k - 1) N, genBinom i j •
          (S.coeff i * iterDeriv polyD j ((del polyD).coeff (k + j - i))) = 0 := by
      intro j _ hj
      refine Finset.sum_eq_zero fun i _ => ?_
      have hc : iterDeriv polyD j ((del polyD).coeff (k + j - i)) = 0 := by
        rw [coeff_del]
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        split_ifs
        · simpa using iterDeriv_algebraMap_succ polyD j' 1
        · simp
      rw [hc, mul_zero, smul_zero]
    rw [← Finset.sum_subset (Finset.range_mono hpos) fun j hj1 hj2 => by
        have hjlt : ¬ j < 1 := by simpa only [Finset.mem_range] using hj2
        exact hj0 j hj1 (by omega),
      Finset.sum_range_one, Finset.sum_eq_single (k - 1)]
    · simp [coeff_del, genBinom_zero]
    · intro i _ hi
      have hne : k - i ≠ 1 := by omega
      simp [coeff_del, hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · have hlen : (N + 1 - k + 1).toNat = 0 := by omega
    rw [hlen, Finset.range_zero, Finset.sum_empty, hN (k - 1) (by omega)]

private lemma coeff_del_mul_sub_mul_del (S : polyD.PseudoDiffOperator) (k : ℤ) :
    (del polyD * S - S * del polyD).coeff k = polyD (S.coeff k) := by
  rw [coeff_sub, coeff_del_mul, coeff_mul_del, add_sub_cancel_left]

private lemma mapDerivation_self_eq (S : polyD.PseudoDiffOperator) :
    mapDerivation (δ := polyD) (fun _ => rfl) S = del polyD * S - S * del polyD := by
  apply Derivation.PseudoDiffOperator.ext
  funext k
  rw [coeff_mapDerivation, coeff_del_mul_sub_mul_del]

private noncomputable def approxS (L : polyD.PseudoDiffOperator) : ℕ → polyD.PseudoDiffOperator
  | 0 => 1
  | n + 1 =>
    approxS L n +
      single polyD (polyIntOp (-((negPart L * approxS L n).coeff (-((n + 1 : ℕ) : ℤ)))))
        (-((n + 1 : ℕ) : ℤ))

private lemma approxS_bdd (L : polyD.PseudoDiffOperator) (n : ℕ) :
    ∀ i : ℤ, (0 : ℤ) < i → (approxS L n).coeff i = 0 := by
  induction n with
  | zero => intro i hi; rw [approxS, coeff_one, ite_eq_right (by omega)]
  | succ n ih =>
    intro i hi; rw [approxS, coeff_add, ih i hi, coeff_single, ite_eq_right (by omega), add_zero]

private lemma approxS_zero (L : polyD.PseudoDiffOperator) (n : ℕ) :
    (approxS L n).coeff 0 = 1 := by
  induction n with
  | zero => simp [approxS]
  | succ n ih => rw [approxS, coeff_add, ih, coeff_single, ite_eq_right (by omega), add_zero]

private lemma approxS_neg_of_lt (L : polyD.PseudoDiffOperator) (n r : ℕ) (hnr : n < r) :
    (approxS L n).coeff (-((r : ℕ) : ℤ)) = 0 := by
  induction n generalizing r with
  | zero => simp [approxS, show (-((r : ℕ) : ℤ)) ≠ 0 by omega]
  | succ n ih =>
    rw [approxS, coeff_add, coeff_single, ite_eq_right (by omega), add_zero]
    exact ih r (by omega)

private lemma approxS_stab_le (L : polyD.PseudoDiffOperator) {m n : ℕ} (hmn : m ≤ n) {i : ℤ}
    (hi : -((m : ℕ) : ℤ) ≤ i) :
    (approxS L n).coeff i = (approxS L m).coeff i := by
  induction hmn with
  | refl => rfl
  | @step k hk ih =>
    have hmk : m ≤ k := hk
    rw [approxS, coeff_add, coeff_single, ite_eq_right (by omega), add_zero, ih]

private lemma approxS_mem_polyJ (L : polyD.PseudoDiffOperator)
    (hL : ∀ i : ℤ, i < 0 → L.coeff i ∈ polyJ) (n : ℕ) :
    ∀ i : ℤ, i < 0 → (approxS L n).coeff i ∈ polyJ := by
  have hN : OpCoeffInJ (negPart L) := fun i => by
    rw [coeff_negPart]
    split_ifs with hi
    · exact hL i hi
    · exact polyJ.zero_mem
  induction n with
  | zero => intro i hi; rw [approxS, coeff_one, ite_eq_right (by omega)]; exact polyJ.zero_mem
  | succ n ih =>
    intro i hi; rw [approxS, coeff_add, coeff_single]
    refine polyJ.add_mem (ih i hi) ?_
    split_ifs
    · exact polyJ_intOp _ (polyJ.neg_mem (opCoeffInJ_mul_left hN (approxS L n) _))
    · exact polyJ.zero_mem

/-- Canonical triangular Sato dressing operator `S = 1 + S_-` constructed recursively over `polyJ`
solving `L * S = S * ∂` when `posPart L = ∂`. -/
noncomputable def dressedOp (L : polyD.PseudoDiffOperator) : polyD.PseudoDiffOperator where
  coeff k := if 0 < k then 0 else (approxS L (-k).toNat).coeff k
  bddAbove := ⟨0, fun _ hi => ite_eq_left hi⟩

private lemma dressedOp_coeff_eq_approxS (L : polyD.PseudoDiffOperator) {m : ℕ} {k : ℤ}
    (hk : -((m : ℕ) : ℤ) ≤ k) :
    (dressedOp L).coeff k = (approxS L m).coeff k := by
  change (if 0 < k then 0 else (approxS L (-k).toNat).coeff k) = (approxS L m).coeff k
  by_cases hpos : 0 < k
  · rw [ite_eq_left hpos, approxS_bdd L m k hpos]
  · rw [ite_eq_right hpos]
    have h1 : (-k).toNat ≤ m := by omega
    have h2 : -(((-k).toNat : ℕ) : ℤ) ≤ k := by omega
    exact (approxS_stab_le L h1 h2).symm

/-- The non-negative part of `dressedOp L` is `1`. -/
theorem dressedOp_posPart (L : polyD.PseudoDiffOperator) : posPart (dressedOp L) = 1 := by
  apply Derivation.PseudoDiffOperator.ext
  funext i
  rw [coeff_posPart, coeff_one]
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    rcases eq_or_lt_of_le hi with rfl | hpos
    · rw [dressedOp_coeff_eq_approxS L (m := 0) (by omega), approxS_zero, ite_eq_left rfl]
    · rw [dressedOp_coeff_eq_approxS L (m := 0) (by omega), approxS_bdd L 0 i hpos,
        ite_eq_right (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

private lemma dressedOp_sub_one_inJ (L : polyD.PseudoDiffOperator)
    (hL : ∀ i : ℤ, i < 0 → L.coeff i ∈ polyJ) :
    OpCoeffInJ (dressedOp L - 1) := by
  intro i; rw [coeff_sub]
  by_cases hi : i < 0
  · rw [coeff_one, ite_eq_right (by omega), sub_zero,
      dressedOp_coeff_eq_approxS L (m := (-i).toNat) (by omega)]
    exact approxS_mem_polyJ L hL (-i).toNat i hi
  · have hpos := congrArg (fun P => P.coeff i) (dressedOp_posPart L)
    rw [coeff_posPart, ite_eq_left (by omega)] at hpos
    rw [hpos, sub_self]; exact polyJ.zero_mem

private lemma dressedOp_mul_del {L : polyD.PseudoDiffOperator} (hL : posPart L = del polyD) :
    L * dressedOp L = dressedOp L * del polyD := by
  have hL_dec : L = del polyD + negPart L := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart L; rw [hL] at h; exact h.symm
  have hN_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (negPart L).coeff i = 0 := fun i hi => by
    rw [coeff_negPart, ite_eq_right (by omega)]
  have hS_bdd : ∀ i : ℤ, (0 : ℤ) < i → (dressedOp L).coeff i = 0 := fun i hi => by
    rw [dressedOp_coeff_eq_approxS L (m := 0) (by omega), approxS_bdd L 0 i hi]
  conv_lhs => arg 1; rw [hL_dec]
  rw [add_mul]
  refine eq_of_sub_eq_zero ?_
  apply Derivation.PseudoDiffOperator.ext
  funext k
  rw [coeff_zero, coeff_sub, coeff_add, add_sub_right_comm, ← coeff_sub, coeff_del_mul_sub_mul_del]
  by_cases hk : 0 ≤ k
  · rcases eq_or_lt_of_le hk with rfl | hpos
    · have h0 : (dressedOp L).coeff 0 = 1 := by
        rw [dressedOp_coeff_eq_approxS L (m := 0) (by omega), approxS_zero]
      rw [h0, polyD.map_one_eq_zero, coeff_mul_eq_zero_of_gt hN_bdd hS_bdd (by omega), add_zero]
    · rw [hS_bdd k hpos, map_zero, coeff_mul_eq_zero_of_gt hN_bdd hS_bdd (by omega), add_zero]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    subst hm
    have hdiff_bdd : ∀ i : ℤ, (-((m + 1 : ℕ) : ℤ)) < i →
        (dressedOp L - approxS L m).coeff i = 0 := fun i hi => by
      rw [coeff_sub, dressedOp_coeff_eq_approxS L (m := m) (by omega), sub_self]
    have hNS_eq : (negPart L * dressedOp L).coeff (-((m + 1 : ℕ) : ℤ)) =
        (negPart L * approxS L m).coeff (-((m + 1 : ℕ) : ℤ)) := by
      have hm_eq : negPart L * dressedOp L =
          negPart L * approxS L m + negPart L * (dressedOp L - approxS L m) := by noncomm_ring
      rw [hm_eq, coeff_add, coeff_mul_eq_zero_of_gt hN_bdd hdiff_bdd (by omega), add_zero]
    have hSk : (dressedOp L).coeff (-((m + 1 : ℕ) : ℤ)) =
        polyIntOp (-((negPart L * approxS L m).coeff (-((m + 1 : ℕ) : ℤ)))) := by
      rw [dressedOp_coeff_eq_approxS L (m := m + 1) (by omega), approxS, coeff_add, coeff_single,
        ite_eq_left rfl, approxS_neg_of_lt L m (m + 1) (by omega), zero_add]
    rw [hSk, polyD_polyIntOp, hNS_eq, neg_add_cancel]

/-- Dressing relation `kpDressedLax (dressedOp L) = L` when `posPart L = ∂`. -/
theorem kpDressedLax_dressedOp {L : polyD.PseudoDiffOperator} (hL : posPart L = del polyD) :
    kpDressedLax (dressedOp L) = L := by
  rw [kpDressedLax_def, ← dressedOp_mul_del hL, mul_assoc, mul_dressingInv (dressedOp_posPart L),
    mul_one]

private lemma dressedOp_comm_del_eq_zero {C : polyD.PseudoDiffOperator}
    (hC : OpCoeffInJ C) (hcomm : del polyD * C = C * del polyD) : C = 0 := by
  apply Derivation.PseudoDiffOperator.ext
  funext k
  rw [coeff_zero]
  have hc : (del polyD * C - C * del polyD).coeff k = 0 := by rw [hcomm, sub_self, coeff_zero]
  rw [coeff_del_mul_sub_mul_del] at hc
  exact polyD_inj_on_polyJ (hC k) hc

/-- CKP dressing condition `(dressedOp L)^* = (dressedOp L)⁻¹` when `L^* = -L` and `(L)_-` has
coefficients in `polyJ`. -/
theorem dressedOp_ckp_formalAdjoint {L : polyD.PseudoDiffOperator}
    (hL_pos : posPart L = del polyD) (hL_J : ∀ i : ℤ, i < 0 → L.coeff i ∈ polyJ)
    (hL_adj : formalAdjoint L = -L) :
    formalAdjoint (dressedOp L) = dressingInv (dressedOp L) := by
  let S := dressedOp L
  have hS_pos : posPart S = 1 := dressedOp_posPart L
  have hSd : L * S = S * del polyD := dressedOp_mul_del hL_pos
  have hcomm : del polyD * (formalAdjoint S * S - 1) = (formalAdjoint S * S - 1) * del polyD := by
    have h1 := congrArg formalAdjoint hSd
    rw [formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_del, hL_adj] at h1
    have hdel_Sadj : del polyD * formalAdjoint S = formalAdjoint S * L := by
      calc del polyD * formalAdjoint S = -((-del polyD) * formalAdjoint S) := by noncomm_ring
        _ = -(formalAdjoint S * (-L)) := by rw [← h1]
        _ = formalAdjoint S * L := by noncomm_ring
    calc del polyD * (formalAdjoint S * S - 1)
        = (del polyD * formalAdjoint S) * S - del polyD := by noncomm_ring
      _ = formalAdjoint S * (L * S) - del polyD := by rw [hdel_Sadj, mul_assoc]
      _ = formalAdjoint S * (S * del polyD) - del polyD := by rw [hSd]
      _ = (formalAdjoint S * S - 1) * del polyD := by noncomm_ring
  have hS1_J : OpCoeffInJ (S - 1) := dressedOp_sub_one_inJ L hL_J
  have hS1adj_J : OpCoeffInJ (formalAdjoint (S - 1)) := opCoeffInJ_formalAdjoint hS1_J
  have hC_J : OpCoeffInJ (formalAdjoint S * S - 1) := by
    have heq : formalAdjoint S * S - 1 =
        formalAdjoint (S - 1) + (S - 1) + formalAdjoint (S - 1) * (S - 1) := by
      have hS_dec : S = 1 + (S - 1) := by abel
      conv_lhs => rw [hS_dec, formalAdjoint_add, formalAdjoint_one]
      noncomm_ring
    rw [heq]
    exact opCoeffInJ_add (opCoeffInJ_add hS1adj_J hS1_J) (opCoeffInJ_mul_left hS1adj_J (S - 1))
  have hSS : formalAdjoint S * S = 1 := sub_eq_zero.mp (dressedOp_comm_del_eq_zero hC_J hcomm)
  calc formalAdjoint S = formalAdjoint S * (S * dressingInv S) := by
        rw [mul_dressingInv hS_pos, mul_one]
    _ = (formalAdjoint S * S) * dressingInv S := by rw [mul_assoc]
    _ = dressingInv S := by rw [hSS, one_mul]

/-- BKP dressing conditions `(dressedOp L)^* = ∂ (dressedOp L)⁻¹ ∂⁻¹` and
`((dressedOp L)⁻¹)^* = ∂ (dressedOp L) ∂⁻¹` when `L^* ∂ = -∂ L` and `(L)_-` has coefficients in
`polyJ`. -/
theorem dressedOp_bkp_formalAdjoint {L : polyD.PseudoDiffOperator}
    (hL_pos : posPart L = del polyD) (hL_J : ∀ i : ℤ, i < 0 → L.coeff i ∈ polyJ)
    (hL_bkp : formalAdjoint L * del polyD = -del polyD * L) :
    formalAdjoint (dressedOp L) = del polyD * dressingInv (dressedOp L) * delInv polyD ∧
      formalAdjoint (dressingInv (dressedOp L)) = del polyD * dressedOp L * delInv polyD := by
  let S := dressedOp L
  have hS_pos : posPart S = 1 := dressedOp_posPart L
  have hSd : L * S = S * del polyD := dressedOp_mul_del hL_pos
  have hcomm : del polyD * (formalAdjoint S * del polyD * S - del polyD) =
      (formalAdjoint S * del polyD * S - del polyD) * del polyD := by
    have h1 := congrArg formalAdjoint hSd
    rw [formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_del] at h1
    have h2 : (-del polyD) * (formalAdjoint S * del polyD) =
        -(formalAdjoint S * del polyD) * L := by
      calc (-del polyD) * (formalAdjoint S * del polyD)
          = ((-del polyD) * formalAdjoint S) * del polyD := by rw [mul_assoc]
        _ = (formalAdjoint S * formalAdjoint L) * del polyD := by rw [h1]
        _ = formalAdjoint S * (formalAdjoint L * del polyD) := by rw [mul_assoc]
        _ = formalAdjoint S * (-del polyD * L) := by rw [hL_bkp]
        _ = -(formalAdjoint S * del polyD) * L := by noncomm_ring
    have h3 : del polyD * (formalAdjoint S * del polyD) = (formalAdjoint S * del polyD) * L := by
      simpa [neg_mul] using congrArg Neg.neg h2
    calc del polyD * (formalAdjoint S * del polyD * S - del polyD)
        = (del polyD * (formalAdjoint S * del polyD)) * S - del polyD * del polyD := by
          noncomm_ring
      _ = (formalAdjoint S * del polyD) * (L * S) - del polyD * del polyD := by rw [h3, mul_assoc]
      _ = (formalAdjoint S * del polyD * S - del polyD) * del polyD := by rw [hSd]; noncomm_ring
  have hS1_J : OpCoeffInJ (S - 1) := dressedOp_sub_one_inJ L hL_J
  have hS1adj_J : OpCoeffInJ (formalAdjoint (S - 1)) := opCoeffInJ_formalAdjoint hS1_J
  have hC_J : OpCoeffInJ (formalAdjoint S * del polyD * S - del polyD) := by
    have heq : formalAdjoint S * del polyD * S - del polyD =
        formalAdjoint (S - 1) * del polyD + del polyD * (S - 1) +
          formalAdjoint (S - 1) * del polyD * (S - 1) := by
      have hS_dec : S = 1 + (S - 1) := by abel
      conv_lhs => rw [hS_dec, formalAdjoint_add, formalAdjoint_one]
      noncomm_ring
    rw [heq]
    exact opCoeffInJ_add
      (opCoeffInJ_add (opCoeffInJ_mul_left hS1adj_J (del polyD))
        (opCoeffInJ_mul_right (del polyD) hS1_J))
      (opCoeffInJ_mul_right (formalAdjoint (S - 1) * del polyD) hS1_J)
  have hrel : formalAdjoint S * del polyD * S = del polyD :=
    sub_eq_zero.mp (dressedOp_comm_del_eq_zero hC_J hcomm)
  have hSadj : formalAdjoint S = del polyD * dressingInv S * delInv polyD := by
    calc formalAdjoint S
        = (formalAdjoint S * del polyD * S) * dressingInv S * delInv polyD := by
          rw [mul_assoc (formalAdjoint S * del polyD) S, mul_dressingInv hS_pos, mul_one,
            mul_assoc, del_mul_delInv, mul_one]
      _ = del polyD * dressingInv S * delInv polyD := by rw [hrel]
  refine ⟨hSadj, ?_⟩
  have h1 := congrArg formalAdjoint hSadj
  rw [formalAdjoint_formalAdjoint, formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_del,
    formalAdjoint_delInv] at h1
  have hinvL : del polyD * delInv polyD = 1 := del_mul_delInv
  calc formalAdjoint (dressingInv S)
      = (del polyD * delInv polyD) * formalAdjoint (dressingInv S) *
          (del polyD * delInv polyD) := by rw [hinvL, one_mul, mul_one]
    _ = del polyD * ((-delInv polyD) * (formalAdjoint (dressingInv S) * (-del polyD))) *
          delInv polyD := by noncomm_ring
    _ = del polyD * S * delInv polyD := by rw [← h1]

/-- First KP/CKP/BKP flow identity `∂_{t₁} S = -(L)_ - S` with `∂_{t₁} = polyD`. -/
theorem dressedOp_t1_flow {L : polyD.PseudoDiffOperator} (hL : posPart L = del polyD) :
    mapDerivation (δ := polyD) (fun _ => rfl) (dressedOp L) =
      -negPart (kpDressedLax (dressedOp L) ^ (2 * 0 + 1)) * dressedOp L := by
  have hL_eq : kpDressedLax (dressedOp L) = L := kpDressedLax_dressedOp hL
  have hL_dec : del polyD - L = -negPart L := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart L
    rw [hL] at h
    exact eq_neg_of_add_eq_zero_left (by
      calc del polyD - L + negPart L = del polyD + negPart L - L := by abel
        _ = L - L := by rw [h]
        _ = 0 := sub_self L)
  rw [mapDerivation_self_eq, mul_zero, zero_add, pow_one, hL_eq, ← dressedOp_mul_del hL,
    ← sub_mul, hL_dec]

/-- For `posPart S = 1`, the Orlov–Shulman operator `M = S a S⁻¹` has `posPart M = a` and
vanishing `∂⁻¹`-coefficient `M.coeff (-1) = 0`. -/
theorem orlovShulmanM_coeff_zero_and_neg_one (S : polyD.PseudoDiffOperator)
    (hS : posPart S = 1) (a : DiffPoly) :
    posPart (orlovShulmanM S (ofCoeff polyD a)) = ofCoeff polyD a ∧
      (orlovShulmanM S (ofCoeff polyD a)).coeff (-1) = 0 := by
  have hS_bdd : ∀ i : ℤ, (0 : ℤ) < i → S.coeff i = 0 := fun i hi => by
    have hp := congrArg (fun P => P.coeff i) hS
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
    have hp := congrArg (fun P => P.coeff i) hSinv_pos
    rwa [coeff_posPart, ite_eq_left (by omega), coeff_one, ite_eq_right (by omega)] at hp
  have hSinv0 : (dressingInv S).coeff 0 = 1 := by
    simpa [coeff_posPart, coeff_one] using congrArg (fun P => P.coeff 0) hSinv_pos
  have hSinv_m1 : (dressingInv S).coeff (-1) = -S.coeff (-1) := by
    have hc := coeff_dressingInv_eq S (-1) (by decide : (-(-1 : ℤ)).toNat ≤ 1)
    rw [show (1 : ℕ) + 1 = 2 by rfl, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_one, coeff_one, ite_eq_right (by decide), zero_add,
      coeff_neg, coeff_negPart, ite_eq_left (by decide)] at hc
    exact hc
  have hG_bdd : ∀ i : ℤ, (0 : ℤ) < i → (ofCoeff polyD a).coeff i = 0 := fun i hi => by
    rw [coeff_ofCoeff, ite_eq_right (by omega)]
  have hSG_bdd : ∀ i : ℤ, (0 : ℤ) < i → (S * ofCoeff polyD a).coeff i = 0 := fun i hi =>
    coeff_mul_eq_zero_of_gt hS_bdd hG_bdd (by omega)
  have hSG0 : (S * ofCoeff polyD a).coeff 0 = a := by
    rw [coeff_mul_eq hS_bdd hG_bdd 0]; simp [hS0, genBinom_zero]
  have hSG_m1 : (S * ofCoeff polyD a).coeff (-1) = S.coeff (-1) * a := by
    rw [coeff_mul_eq hS_bdd hG_bdd (-1)]
    simp only [show (0 + 0 - (-1 : ℤ) + 1).toNat = 2 by decide, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    have hgb0 : genBinom (0 : ℤ) 1 = 0 := by simpa using genBinom_natCast 0 1
    have h01 : Finset.Icc (-1 - (0 : ℤ)) 0 = {-1, 0} := by decide
    rw [h01, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [genBinom_zero, hgb0, coeff_ofCoeff]
  have hM0 : (orlovShulmanM S (ofCoeff polyD a)).coeff 0 = a := by
    rw [orlovShulmanM_def, coeff_mul_eq hSG_bdd hSinv_bdd 0]
    simp [hSG0, hSinv0, genBinom_zero]
  have hM_m1 : (orlovShulmanM S (ofCoeff polyD a)).coeff (-1) = 0 := by
    rw [orlovShulmanM_def, coeff_mul_eq hSG_bdd hSinv_bdd (-1)]
    simp only [show (0 + 0 - (-1 : ℤ) + 1).toNat = 2 by decide, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    have hgb0 : genBinom (0 : ℤ) 1 = 0 := by simpa using genBinom_natCast 0 1
    have h01 : Finset.Icc (-1 - (0 : ℤ)) 0 = {-1, 0} := by decide
    rw [h01, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [genBinom_zero, hgb0, hSG0, hSG_m1, hSinv0, hSinv_m1, hSinv_bdd 1 (by decide)]; ring
  refine ⟨?_, hM_m1⟩
  apply Derivation.PseudoDiffOperator.ext
  funext i
  rw [coeff_posPart, coeff_ofCoeff]
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    rcases eq_or_lt_of_le hi with rfl | hpos
    · rw [hM0, ite_eq_left rfl]
    · rw [orlovShulmanM_def, coeff_mul_eq_zero_of_gt hSG_bdd hSinv_bdd (by omega),
        ite_eq_right (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

end DressingOperators

end Papers.arxiv_1007_2701

end
