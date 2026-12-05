module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Wang, Junbo Li, Ying Xu, "Derivations
   and automorphisms of twisted deformative Schrödinger-Virasoro Lie algebras",
   arXiv:1005.5506 (v2), https://arxiv.org/abs/1005.5506v2. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import «Papers».arxiv_1005_5506.Algebra

/-!
# Derivations of Twisted Deformative Schrödinger–Virasoro Lie Algebras: Degree-0 Analysis

This module formalizes the degree-0 decomposition and diagonal coordinate recurrences from
Section 2 of `arXiv:1005.5506v2` (`main.tex`, lines 104–598) under the standing parameter
condition `ValidParams lam mu` under standard Lean axioms (see `DerivationsClassification.lean`
for the explicit derivations and classification theorem):

* The degree-0 derivation submodule `derZeroSubmodule` (and Lie subalgebra `derZero`) preserving
  each homogeneous degree `TwistedDeformSV.gradeSubmodule lam mu n`, together with the
  decomposition `lemma1` (Lemma 2.1): $\mathrm{Der}(\mathscr{L}) = (\mathrm{Der}\,\mathscr{L})_0 +
  \mathrm{ad}(\mathscr{L})$.
* Reusable scalar recurrences `recurrence_fbar_g_mu_zero` and `recurrence_f_quad_mu_zero` at
  $\mu = 0$ (shared with automorphism classification).
* Diagonal coordinate formulas `derZero_lemma2` (Lemma 2.2), `derZero_lemma3` (Lemma 2.3), and
  `derZero_lemma4` (Lemma 2.4) for arbitrary degree-0 derivations.

## Main declarations

* `Papers.arxiv_1005_5506.derZeroSubmodule`, `derZero`, `mem_derZeroSubmodule_iff`
* `Papers.arxiv_1005_5506.lemma1`, `exists_add_ad_of_derivation`
* `Papers.arxiv_1005_5506.recurrence_fbar_g_mu_zero`, `recurrence_f_quad_mu_zero`
* `Papers.arxiv_1005_5506.derZero_lemma2`, `derZero_lemma3`, `derZero_lemma4`

## Source correspondence

* Section 2 (`arXiv:1005.5506v2`, `main.tex`, lines 104–598): Lemmas 2.1–2.4 (degree-0
  decomposition and diagonal coordinate recurrences for $\mathrm{Der}(\mathscr{L})$).

## Formalization notes

* None in this module (see `DerivationsClassification.lean` for Section 2 formalization notes).
-/

public section

namespace Papers.arxiv_1005_5506

open scoped BigOperators
open TwistedDeformSV

/-! ### 1. Degree-0 derivations and decomposition into `derZero + ad` -/

section DegreeZero

variable (lam mu : ℂ)

/-- The `ℂ`-submodule of degree-0 Lie derivations on `TwistedDeformSV lam mu`, consisting of
derivations preserving every homogeneous component `TwistedDeformSV.gradeSubmodule lam mu n`. -/
@[expose] def derZeroSubmodule :
    Submodule ℂ (LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) where
  carrier := {d | ∀ n : ℤ, ∀ x ∈ TwistedDeformSV.gradeSubmodule lam mu n,
    d x ∈ TwistedDeformSV.gradeSubmodule lam mu n}
  zero_mem' n x _ := by simp
  add_mem' {a b} ha hb n x hx := by
    rw [LieDerivation.add_apply]
    exact Submodule.add_mem _ (ha n x hx) (hb n x hx)
  smul_mem' c {a} ha n x hx := by
    rw [LieDerivation.smul_apply]
    exact Submodule.smul_mem _ c (ha n x hx)

/-- The Lie subalgebra of degree-0 Lie derivations on `TwistedDeformSV lam mu`. -/
@[expose] def derZero :
    LieSubalgebra ℂ (LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) :=
  { derZeroSubmodule lam mu with
    lie_mem' := fun {a b} ha hb n x hx ↦ by
      rw [LieDerivation.lie_apply]
      exact Submodule.sub_mem _ (ha n _ (hb n x hx)) (hb n _ (ha n x hx)) }

variable {lam mu}

@[simp, grind =]
lemma mem_derZeroSubmodule_iff
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)} :
    d ∈ derZeroSubmodule lam mu ↔
      ∀ n : ℤ, ∀ x ∈ TwistedDeformSV.gradeSubmodule lam mu n,
        d x ∈ TwistedDeformSV.gradeSubmodule lam mu n :=
  Iff.rfl

lemma derZero_toSubmodule :
    (derZero lam mu).toSubmodule = derZeroSubmodule lam mu :=
  rfl

@[simp, grind =]
lemma mem_derZero_iff
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)} :
    d ∈ derZero lam mu ↔
      ∀ n : ℤ, ∀ x ∈ TwistedDeformSV.gradeSubmodule lam mu n,
        d x ∈ TwistedDeformSV.gradeSubmodule lam mu n :=
  Iff.rfl

private lemma mem_derZeroSubmodule_iff_basis
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)} :
    d ∈ derZeroSubmodule lam mu ↔
      ∀ n : ℤ,
        d (basisL lam mu n) ∈ gradeSubmodule lam mu n ∧
        d (basisY lam mu n) ∈ gradeSubmodule lam mu n ∧
        d (basisM lam mu n) ∈ gradeSubmodule lam mu n := by
  constructor
  · intro hd n
    exact ⟨hd n _ (basisL_mem_gradeSubmodule n),
           hd n _ (basisY_mem_gradeSubmodule n),
           hd n _ (basisM_mem_gradeSubmodule n)⟩
  · intro h n x hx
    rw [mem_gradeSubmodule_eq_combination hx]
    simp only [map_add, map_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (h n).1
    · exact Submodule.smul_mem _ _ (h n).2.1
    · exact Submodule.smul_mem _ _ (h n).2.2

private lemma finset_sum_l (t : Finset ℤ) (f : ℤ → TwistedDeformSV lam mu) (k : ℤ) :
    (∑ n ∈ t, f n).l k = ∑ n ∈ t, (f n).l k := by
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma finset_sum_y (t : Finset ℤ) (f : ℤ → TwistedDeformSV lam mu) (k : ℤ) :
    (∑ n ∈ t, f n).y k = ∑ n ∈ t, (f n).y k := by
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma finset_sum_m (t : Finset ℤ) (f : ℤ → TwistedDeformSV lam mu) (k : ℤ) :
    (∑ n ∈ t, f n).m k = ∑ n ∈ t, (f n).m k := by
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_smul_basisL_l (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisL lam mu j).l k = if k ∈ s then c k else 0 := by
  classical
  rw [finset_sum_l]
  simp only [smul_l, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisL_l,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s k c

private lemma sum_smul_basisY_y (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisY lam mu j).y k = if k ∈ s then c k else 0 := by
  classical
  rw [finset_sum_y]
  simp only [smul_y, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisY_y,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s k c

private lemma sum_smul_basisM_m (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisM lam mu j).m k = if k ∈ s then c k else 0 := by
  classical
  rw [finset_sum_m]
  simp only [smul_m, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s k c

private lemma sum_smul_basisL_y (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisL lam mu j).y k = 0 := by
  rw [finset_sum_y]; simp

private lemma sum_smul_basisL_m (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisL lam mu j).m k = 0 := by
  rw [finset_sum_m]; simp

private lemma sum_smul_basisY_l (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisY lam mu j).l k = 0 := by
  rw [finset_sum_l]; simp

private lemma sum_smul_basisY_m (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisY lam mu j).m k = 0 := by
  rw [finset_sum_m]; simp

private lemma sum_smul_basisM_l (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisM lam mu j).l k = 0 := by
  rw [finset_sum_l]; simp

private lemma sum_smul_basisM_y (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisM lam mu j).y k = 0 := by
  rw [finset_sum_y]; simp

/-- Every derivation `d` on `TwistedDeformSV lam mu` decomposes as `d₀ + ad z` with
`d₀ ∈ derZeroSubmodule lam mu` and `z : TwistedDeformSV lam mu`, under `ValidParams lam mu`. -/
lemma exists_add_ad_of_derivation (hValid : ValidParams lam mu)
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) :
    ∃ d₀ ∈ derZeroSubmodule lam mu, ∃ z : TwistedDeformSV lam mu,
      d = d₀ + LieDerivation.ad ℂ (TwistedDeformSV lam mu) z := by
  classical
  let x₀ := d (basisL lam mu 0)
  let z : TwistedDeformSV lam mu :=
    (∑ k ∈ x₀.l.support.erase 0, (x₀.l k / (k : ℂ)) • basisL lam mu k) +
    (∑ k ∈ x₀.y.support.erase 0, (x₀.y k / ((k : ℂ) + mu)) • basisY lam mu k) +
    (∑ k ∈ x₀.m.support.erase 0, (x₀.m k / ((k : ℂ) + 2 * mu)) • basisM lam mu k)
  let d₀ := d + LieDerivation.ad ℂ (TwistedDeformSV lam mu) z
  have hL0 : d₀ (basisL lam mu 0) ∈ gradeSubmodule lam mu 0 := by
    have hval : d₀ (basisL lam mu 0) = x₀ - ⁅basisL lam mu 0, z⁆ := by
      dsimp only [d₀, x₀]
      rw [LieDerivation.add_apply, LieDerivation.ad_apply_apply, sub_eq_add_neg,
        lie_skew z (basisL lam mu 0)]
    rw [hval, mem_gradeSubmodule_iff]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [sub_l, Finsupp.coe_sub, Pi.sub_apply, lie_basisL_zero_l_coeff]
      have hzl : z.l k = if k ∈ x₀.l.support.erase 0 then x₀.l k / (k : ℂ) else 0 := by
        simp [z, sum_smul_basisL_l, sum_smul_basisY_l, sum_smul_basisM_l]
      rw [hzl]
      split_ifs with hmem
      · rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk), sub_self]
      · have hnot : k ∉ x₀.l.support := fun h ↦ hmem (Finset.mem_erase.mpr ⟨hk, h⟩)
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, sub_zero]
    · simp only [sub_y, Finsupp.coe_sub, Pi.sub_apply, lie_basisL_zero_y_coeff]
      have hzy : z.y k = if k ∈ x₀.y.support.erase 0 then x₀.y k / ((k : ℂ) + mu) else 0 := by
        simp [z, sum_smul_basisL_y, sum_smul_basisY_y, sum_smul_basisM_y]
      rw [hzy]
      split_ifs with hmem
      · rw [mul_div_cancel₀ _ (hValid.add_mu_ne_zero hk), sub_self]
      · have hnot : k ∉ x₀.y.support := fun h ↦ hmem (Finset.mem_erase.mpr ⟨hk, h⟩)
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, sub_zero]
    · simp only [sub_m, Finsupp.coe_sub, Pi.sub_apply, lie_basisL_zero_m_coeff]
      have hzm : z.m k = if k ∈ x₀.m.support.erase 0 then x₀.m k / ((k : ℂ) + 2 * mu) else 0 := by
        simp [z, sum_smul_basisL_m, sum_smul_basisY_m, sum_smul_basisM_m]
      rw [hzm]
      split_ifs with hmem
      · rw [mul_div_cancel₀ _ (hValid.add_two_mu_ne_zero hk), sub_self]
      · have hnot : k ∉ x₀.m.support := fun h ↦ hmem (Finset.mem_erase.mpr ⟨hk, h⟩)
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, sub_zero]
  have hd₀_mem : d₀ ∈ derZeroSubmodule lam mu := by
    rw [mem_derZeroSubmodule_iff_basis]
    intro n
    have hbr_mem : ∀ v ∈ gradeSubmodule lam mu n,
        ⁅d₀ (basisL lam mu 0), v⁆ ∈ gradeSubmodule lam mu n := fun v hv ↦ by
      simpa [vadd_eq_add, zero_add] using
        SetLike.GradedBracket.bracket_mem (ℒ := gradeSubmodule lam mu) hL0 hv
    refine ⟨?_, ?_, ?_⟩
    · have hL0Ln : ⁅basisL lam mu 0, basisL lam mu n⁆ = (n : ℂ) • basisL lam mu n := by
        simp
      have hleib := d₀.apply_lie_eq_add (basisL lam mu 0) (basisL lam mu n)
      rw [hL0Ln, map_smul] at hleib
      have hdeg := hbr_mem _ (basisL_mem_gradeSubmodule n)
      rw [mem_gradeSubmodule_iff] at hdeg ⊢
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l k) hleib
        simp only [smul_l, add_l, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_l_coeff, hdeg.1 k hk, add_zero] at hc
        have hnz : ((n - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk.symm)
        have hmul : ((n - k : ℤ) : ℂ) * (d₀ (basisL lam mu n)).l k = 0 := by
          push_cast; linear_combination hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y k) hleib
        simp only [smul_y, add_y, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_y_coeff, hdeg.2.1 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) + mu ≠ 0 := hValid.add_mu_ne_zero (sub_ne_zero.mpr hk)
        have hmul : (((k - n : ℤ) : ℂ) + mu) * (d₀ (basisL lam mu n)).y k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m k) hleib
        simp only [smul_m, add_m, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_m_coeff, hdeg.2.2 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) + 2 * mu ≠ 0 :=
          hValid.add_two_mu_ne_zero (sub_ne_zero.mpr hk)
        have hmul : (((k - n : ℤ) : ℂ) + 2 * mu) * (d₀ (basisL lam mu n)).m k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
    · have hL0Yn : ⁅basisL lam mu 0, basisY lam mu n⁆ = ((n : ℂ) + mu) • basisY lam mu n := by
        simp
      have hleib := d₀.apply_lie_eq_add (basisL lam mu 0) (basisY lam mu n)
      rw [hL0Yn, map_smul] at hleib
      have hdeg := hbr_mem _ (basisY_mem_gradeSubmodule n)
      rw [mem_gradeSubmodule_iff] at hdeg ⊢
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l k) hleib
        simp only [smul_l, add_l, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_l_coeff, hdeg.1 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) - mu ≠ 0 := hValid.sub_mu_ne_zero (sub_ne_zero.mpr hk)
        have hmul : (((k - n : ℤ) : ℂ) - mu) * (d₀ (basisY lam mu n)).l k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y k) hleib
        simp only [smul_y, add_y, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_y_coeff, hdeg.2.1 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk)
        have hmul : ((k - n : ℤ) : ℂ) * (d₀ (basisY lam mu n)).y k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m k) hleib
        simp only [smul_m, add_m, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_m_coeff, hdeg.2.2 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) + mu ≠ 0 := hValid.add_mu_ne_zero (sub_ne_zero.mpr hk)
        have hmul : (((k - n : ℤ) : ℂ) + mu) * (d₀ (basisY lam mu n)).m k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
    · have hL0Mn :
          ⁅basisL lam mu 0, basisM lam mu n⁆ = ((n : ℂ) + 2 * mu) • basisM lam mu n := by
        simp
      have hleib := d₀.apply_lie_eq_add (basisL lam mu 0) (basisM lam mu n)
      rw [hL0Mn, map_smul] at hleib
      have hdeg := hbr_mem _ (basisM_mem_gradeSubmodule n)
      rw [mem_gradeSubmodule_iff] at hdeg ⊢
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l k) hleib
        simp only [smul_l, add_l, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_l_coeff, hdeg.1 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) - 2 * mu ≠ 0 :=
          hValid.sub_two_mu_ne_zero (sub_ne_zero.mpr hk)
        have hmul : (((k - n : ℤ) : ℂ) - 2 * mu) * (d₀ (basisM lam mu n)).l k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y k) hleib
        simp only [smul_y, add_y, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_y_coeff, hdeg.2.1 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) - mu ≠ 0 := hValid.sub_mu_ne_zero (sub_ne_zero.mpr hk)
        have hmul : (((k - n : ℤ) : ℂ) - mu) * (d₀ (basisM lam mu n)).y k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
      · have hc := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m k) hleib
        simp only [smul_m, add_m, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, lie_basisL_zero_m_coeff, hdeg.2.2 k hk, add_zero] at hc
        have hnz : ((k - n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk)
        have hmul : ((k - n : ℤ) : ℂ) * (d₀ (basisM lam mu n)).m k = 0 := by
          push_cast; linear_combination -hc
        exact (mul_eq_zero.mp hmul).resolve_left hnz
  refine ⟨d₀, hd₀_mem, -z, ?_⟩
  dsimp only [d₀]
  rw [map_neg]
  abel

/-- Every Lie derivation on `TwistedDeformSV lam mu` is a sum of a degree-0 derivation and an
inner derivation under `ValidParams lam mu`. -/
theorem lemma1 {lam mu : ℂ} (hValid : ValidParams lam mu) :
    derZeroSubmodule lam mu ⊔
      (LieDerivation.ad ℂ (TwistedDeformSV lam mu)).idealRange.toSubmodule = ⊤ := by
  rw [eq_top_iff]
  intro d _
  obtain ⟨d₀, hd₀, z, rfl⟩ := exists_add_ad_of_derivation hValid d
  refine Submodule.add_mem_sup hd₀ ?_
  change LieDerivation.ad ℂ (TwistedDeformSV lam mu) z ∈
    (LieDerivation.ad ℂ (TwistedDeformSV lam mu)).idealRange
  exact LieDerivation.mem_ad_idealRange_iff.mpr ⟨z, rfl⟩

end DegreeZero

/-! ### 2. Diagonal coordinate recurrences for degree-0 derivations -/

section DiagonalRecurrences

private noncomputable def fL₁ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisL lam mu n)).l n

private noncomputable def fL₂ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisL lam mu n)).y n

private noncomputable def fL₃ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisL lam mu n)).m n

private noncomputable def fY₁ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisY lam mu n)).l n

private noncomputable def fY₂ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisY lam mu n)).y n

private noncomputable def fY₃ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisY lam mu n)).m n

private noncomputable def fM₁ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisM lam mu n)).l n

private noncomputable def fM₂ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisM lam mu n)).y n

private noncomputable def fM₃ {lam mu : ℂ}
    (d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)) (n : ℤ) : ℂ :=
  (d (basisM lam mu n)).m n

private lemma derZero_apply_basisL {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    d (basisL lam mu n) =
      fL₁ d n • basisL lam mu n + fL₂ d n • basisY lam mu n + fL₃ d n • basisM lam mu n :=
  mem_gradeSubmodule_eq_combination (hd n _ (basisL_mem_gradeSubmodule n))

private lemma derZero_apply_basisY {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    d (basisY lam mu n) =
      fY₁ d n • basisL lam mu n + fY₂ d n • basisY lam mu n + fY₃ d n • basisM lam mu n :=
  mem_gradeSubmodule_eq_combination (hd n _ (basisY_mem_gradeSubmodule n))

private lemma derZero_apply_basisM {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    d (basisM lam mu n) =
      fM₁ d n • basisL lam mu n + fM₂ d n • basisY lam mu n + fM₃ d n • basisM lam mu n :=
  mem_gradeSubmodule_eq_combination (hd n _ (basisM_mem_gradeSubmodule n))

private lemma eq_LL_l {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n m : ℤ) :
    ((m - n : ℤ) : ℂ) * (fL₁ d (n + m) - fL₁ d m - fL₁ d n) = 0 := by
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l (n + m))
    (d.apply_lie_eq_add (basisL lam mu n) (basisL lam mu m))
  rw [lie_basisL_basisL, map_smul, derZero_apply_basisL hd n, derZero_apply_basisL hd m,
    derZero_apply_basisL hd (n + m)] at h
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisY_basisL, lie_basisL_basisM, lie_basisM_basisL, smul_add, smul_smul, add_l, smul_l,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisL_l,
    basisY_l, basisM_l, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero,
    add_zero] at h
  linear_combination h

private lemma eq_LL_y {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n m : ℤ) :
    (2 * (m : ℂ) - (lam + 1) * n + 2 * mu) * fL₂ d m -
      (2 * (n : ℂ) - (lam + 1) * m + 2 * mu) * fL₂ d n =
        2 * ((m - n : ℤ) : ℂ) * fL₂ d (n + m) := by
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y (n + m))
    (d.apply_lie_eq_add (basisL lam mu n) (basisL lam mu m))
  rw [lie_basisL_basisL, map_smul, derZero_apply_basisL hd n, derZero_apply_basisL hd m,
    derZero_apply_basisL hd (n + m)] at h
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisY_basisL, lie_basisL_basisM, lie_basisM_basisL, smul_add, smul_smul, add_y, smul_y,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisL_y,
    basisY_y, basisM_y, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero,
    add_zero, zero_add] at h
  linear_combination -2 * h

private lemma eq_LL_m {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n m : ℤ) :
    ((m : ℂ) - lam * n + 2 * mu) * fL₃ d m - ((n : ℂ) - lam * m + 2 * mu) * fL₃ d n =
      ((m - n : ℤ) : ℂ) * fL₃ d (n + m) := by
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m (n + m))
    (d.apply_lie_eq_add (basisL lam mu n) (basisL lam mu m))
  rw [lie_basisL_basisL, map_smul, derZero_apply_basisL hd n, derZero_apply_basisL hd m,
    derZero_apply_basisL hd (n + m)] at h
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisY_basisL, lie_basisL_basisM, lie_basisM_basisL, smul_add, smul_smul, add_m, smul_m,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisL_m,
    basisY_m, basisM_m, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero,
    add_zero, zero_add] at h
  linear_combination -h

private lemma eq_LY_l {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n m : ℤ) :
    2 * ((m - n : ℤ) : ℂ) * fY₁ d m -
      (2 * (m : ℂ) - (1 + lam) * n + 2 * mu) * fY₁ d (n + m) = 0 := by
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l (n + m))
    (d.apply_lie_eq_add (basisL lam mu n) (basisY lam mu m))
  rw [lie_basisL_basisY, map_smul, derZero_apply_basisL hd n, derZero_apply_basisY hd m,
    derZero_apply_basisY hd (n + m)] at h
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisY_basisY, lie_basisM_basisY, lie_basisL_basisM, smul_add, smul_smul, add_l, smul_l,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisL_l, basisY_l, basisM_l,
    Finsupp.single_eq_same, mul_one, add_zero, smul_zero] at h
  linear_combination -2 * h

private lemma eq_LY_y {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n m : ℤ) :
    (2 * (m : ℂ) - (1 + lam) * n + 2 * mu) * (fY₂ d m - fY₂ d (n + m) + fL₁ d n) = 0 := by
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y (n + m))
    (d.apply_lie_eq_add (basisL lam mu n) (basisY lam mu m))
  rw [lie_basisL_basisY, map_smul, derZero_apply_basisL hd n, derZero_apply_basisY hd m,
    derZero_apply_basisY hd (n + m)] at h
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisY_basisY, lie_basisM_basisY, lie_basisL_basisM, smul_add, smul_smul, smul_zero,
    add_y, smul_y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, basisL_y, basisY_y, basisM_y,
    Finsupp.single_eq_same, mul_one, add_zero, zero_add] at h
  linear_combination -2 * h

private lemma eq_LY_m {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n m : ℤ) :
    2 * ((m - n : ℤ) : ℂ) * fL₂ d n + 2 * ((m : ℂ) - lam * n + 2 * mu) * fY₃ d m =
      (2 * (m : ℂ) - (1 + lam) * n + 2 * mu) * fY₃ d (n + m) := by
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m (n + m))
    (d.apply_lie_eq_add (basisL lam mu n) (basisY lam mu m))
  rw [lie_basisL_basisY, map_smul, derZero_apply_basisL hd n, derZero_apply_basisY hd m,
    derZero_apply_basisY hd (n + m)] at h
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisY_basisY, lie_basisM_basisY, lie_basisL_basisM, smul_add, smul_smul, add_m, smul_m,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisL_m,
    basisY_m, basisM_m, Finsupp.single_eq_same, mul_one, add_zero, zero_add, smul_zero] at h
  linear_combination -2 * h

private lemma linear_of_add_of_ne (g : ℤ → ℂ)
    (hg : ∀ m n : ℤ, m ≠ n → g (n + m) = g m + g n) :
    ∀ n : ℤ, g n = g 1 * (n : ℂ) := by
  have h0 : g 0 = 0 := by
    have := hg 1 0 (by omega)
    rw [zero_add] at this
    linear_combination -this
  have h2 : ∀ n : ℤ, g (2 * n) = 2 * g n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [h0]
    · have h3n : g (3 * n) = g (2 * n) + g n := by
        rw [show 3 * n = n + 2 * n by ring]; exact hg (2 * n) n (by omega)
      have hn2 : g (-n) = g (-2 * n) + g n := by
        rw [show -n = n + (-2 * n) by ring]; exact hg (-2 * n) n (by omega)
      have h3 : g (2 * n) = g (3 * n) + g (-n) := by
        rw [show 2 * n = (-n) + 3 * n by ring]; exact hg (3 * n) (-n) (by omega)
      have hneg : g (2 * n) + g (-2 * n) = 0 := by
        rw [← hg (2 * n) (-2 * n) (by omega), show -2 * n + 2 * n = 0 by ring, h0]
      linear_combination h3 + h3n + hn2 + hneg
  have hadd : ∀ m n : ℤ, g (n + m) = g m + g n := by
    intro m n
    by_cases hmn : m = n
    · subst hmn; rw [show m + m = 2 * m by ring, h2 m]; ring
    · exact hg m n hmn
  intro n
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n by ring, hadd n 1, ih]
    push_cast; ring
  | pred n ih =>
    have hpred := hadd (-(n : ℤ) - 1) 1
    rw [show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring, ih] at hpred
    push_cast at hpred ⊢
    linear_combination -hpred

/-- Under `ValidParams lam mu`, `mu = 0` implies `lam ≠ 0`. -/
lemma ValidParams.lam_ne_zero_of_mu_eq_zero {lam mu : ℂ} (hValid : ValidParams lam mu)
    (hmu : mu = 0) : lam ≠ 0 := by
  rcases hValid with ⟨_, hlam⟩ | h2
  · exact hlam
  · exact absurd (by simp [hmu]) (h2 0)

private lemma ValidParams.mu_ne_zero_of_not_int {mu : ℂ} (hnot : ¬ ∃ k : ℤ, mu = (k : ℂ)) :
    mu ≠ 0 :=
  fun h ↦ hnot ⟨0, by simp [h]⟩

/-- Under `ValidParams lam mu`, `mu ≠ 0` implies `mu ∉ ℤ`. -/
lemma ValidParams.not_int_of_mu_ne_zero {lam mu : ℂ} (hValid : ValidParams lam mu)
    (hmu : mu ≠ 0) : ¬ ∃ k : ℤ, mu = (k : ℂ) := by
  rintro ⟨k, rfl⟩
  rcases hValid with ⟨h0, _⟩ | h2
  · exact hmu h0
  · exact h2 (2 * k) (by push_cast; ring)

/-- Pure scalar recurrence at `mu = 0` determining `fbar` (`fL₂` / `\bar{f}`) and `g` (`fY₃` / `g`)
for both degree-0 derivations and automorphisms. -/
lemma recurrence_fbar_g_mu_zero (lam : ℂ) (fbar g : ℤ → ℂ)
    (h1 : ∀ n m : ℤ,
      (2 * (m : ℂ) - (lam + 1) * n) * fbar m - (2 * (n : ℂ) - (lam + 1) * m) * fbar n =
        2 * ((m - n : ℤ) : ℂ) * fbar (n + m))
    (h2 : ∀ n m : ℤ,
      2 * ((m - n : ℤ) : ℂ) * fbar n + 2 * ((m : ℂ) - lam * n) * g m =
        (2 * (m : ℂ) - (1 + lam) * n) * g (n + m)) :
    (∀ n : ℤ, fbar n = if lam = -1 then 0 else fbar 1 * (n : ℂ)) ∧
    (∀ n : ℤ, g n =
      if lam = -1 then g 1 * (n : ℂ)
      else if lam = 1 then fbar 1 * (n : ℂ) + g 0
      else 2 * fbar 1 / (1 + lam) * (n : ℂ)) := by
  have hpoly : ∀ m : ℤ,
      (lam - 1) * (2 * lam - (5 + lam) * m + 2) * fbar m =
        (m : ℂ) * (m - 2) * (4 * (1 + lam) * m - lam ^ 2 - 7) * fbar 1 +
          2 * m * (m - 1) * (4 - (lam + 1) * m) * fbar 2 := by
    intro m
    have e1 := h1 1 m
    have e2 := h1 2 m
    have e3 := h1 1 (m + 1)
    rw [show (1 : ℤ) + m = m + 1 by ring] at e1
    rw [show (2 : ℤ) + m = m + 2 by ring] at e2
    rw [show (1 : ℤ) + (m + 1) = m + 2 by ring] at e3
    push_cast at e1 e2 e3
    linear_combination
      -(2 * ((m : ℂ) - 1) * ((m : ℂ) - 2)) * e3 -
      (((m : ℂ) - 2) * (2 * (m : ℂ) - lam + 1)) * e1 +
      (2 * (m : ℂ) * ((m : ℂ) - 1)) * e2
  have h05 : ∀ a : ℤ, (1 + lam) * a * g a = 2 * a * fbar a + 2 * lam * a * g 0 := by
    intro a
    have h := h2 a 0
    simp only [Int.cast_zero, zero_sub, Int.cast_neg, add_zero, mul_zero] at h
    linear_combination h
  have h06 : ∀ a : ℤ, (lam + 3) * a * g 0 = 2 * (1 + lam) * a * g a + 4 * a * fbar (-a) := by
    intro a
    have h := h2 (-a) a
    rw [show -a + a = 0 by ring] at h
    push_cast at h
    linear_combination -h
  have h07 : ∀ a : ℤ, 3 * (1 - lam ^ 2) * a * g a =
      2 * (lam + 3) * a * fbar a + 8 * lam * a * fbar (-a) := by
    intro a
    linear_combination (lam + 3) * (h05 a) + (2 * lam) * (h06 a)
  have hL301 : (1 - lam) * (g 2 - 2 * g 1) = 0 := by
    have h := h2 1 1
    norm_num at h
    linear_combination -h
  have hmain : (lam + 3) * (fbar 2 - 2 * fbar 1) +
      4 * lam * (fbar (-2) - 2 * fbar (-1)) = 0 := by
    have h8 := h07 1
    have h9 := h07 2
    norm_num at h8 h9
    have hmul : 4 * ((lam + 3) * (fbar 2 - 2 * fbar 1) +
        4 * lam * (fbar (-2) - 2 * fbar (-1))) = 0 := by
      linear_combination (6 * (1 + lam)) * hL301 + 4 * h8 - h9
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hfbar : ∀ n : ℤ, fbar n = if lam = -1 then 0 else fbar 1 * (n : ℂ) := by
    intro n
    by_cases h1_eq : lam = -1
    · subst h1_eq
      rw [ite_eq_left rfl]
      have hm_ne : ∀ m : ℤ, m ≠ 0 → fbar m = (m - 1 : ℂ) * fbar 2 - (m - 2 : ℂ) * fbar 1 := by
        intro m hm
        have hp := hpoly m
        norm_num at hp
        have hmul : (8 * (m : ℂ)) *
            (fbar m - ((m - 1 : ℂ) * fbar 2 - (m - 2 : ℂ) * fbar 1)) = 0 := by
          linear_combination hp
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm)))
      have hneg1 := hm_ne (-1) (by omega)
      have hneg2 := hm_ne (-2) (by omega)
      have h0' : fbar 0 = -fbar 2 + 2 * fbar 1 := by
        have h := h1 1 (-1)
        norm_num at h
        linear_combination h / 4 + hneg1 / 2
      have h_all : ∀ m : ℤ, fbar m = (m - 1 : ℂ) * fbar 2 - (m - 2 : ℂ) * fbar 1 := by
        intro m
        by_cases hm : m = 0
        · subst hm; norm_num; linear_combination h0'
        · exact hm_ne m hm
      have h21 : fbar 2 = 2 * fbar 1 := by
        norm_num at hmain hneg1 hneg2
        linear_combination -hmain / 2 - 2 * hneg2 + 4 * hneg1
      have hlin : ∀ m : ℤ, fbar m = fbar 1 * (m : ℂ) := fun m ↦ by
        rw [h_all m, h21]; ring
      have hf1 : fbar 1 = 0 := by
        have h8 := h07 1
        have hneg1' := hlin (-1)
        norm_num at h8 hneg1'
        linear_combination -h8 / 12 + 2 * hneg1' / 3
      rw [hlin n, hf1, zero_mul]
    · rw [ite_eq_right h1_eq]
      by_cases hm5 : lam = -5
      · subst hm5
        have h_all : ∀ m : ℤ, fbar m =
            (m : ℂ) * (m - 1) * (m + 1) / 6 * fbar 2 -
              (m : ℂ) * (m - 2) * (m + 2) / 3 * fbar 1 := by
          intro m
          have hp := hpoly m
          norm_num at hp
          linear_combination hp / 48
        have hneg1 := h_all (-1)
        have hneg2 := h_all (-2)
        norm_num at hneg1 hneg2 hmain
        have h21 : fbar 2 = 2 * fbar 1 := by
          linear_combination hmain / 18 + (10 : ℂ) / 9 * hneg2 - (20 : ℂ) / 9 * hneg1
        rw [h_all n, h21]
        ring
      · by_cases hm3 : lam = -3
        · subst hm3
          have hm_ne : ∀ m : ℤ, m ≠ -2 → fbar m =
              (m : ℂ) * (m - 1) / 2 * fbar 2 - (m : ℂ) * (m - 2) * fbar 1 := by
            intro m hm
            have hp := hpoly m
            norm_num at hp
            have hmul : (8 * ((m : ℂ) + 2)) *
                (fbar m - ((m : ℂ) * (m - 1) / 2 * fbar 2 - (m : ℂ) * (m - 2) * fbar 1)) = 0 := by
              linear_combination hp
            have hnz : 8 * ((m : ℂ) + 2) ≠ 0 := by
              refine mul_ne_zero (by norm_num) ?_
              rw [show (m : ℂ) + 2 = ((m + 2 : ℤ) : ℂ) by push_cast; ring]
              exact Int.cast_ne_zero.mpr (by omega)
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
          have hneg1 := hm_ne (-1) (by omega)
          have h54 : fbar (-2) = fbar 1 + 3 * fbar (-1) := by
            have h := h1 (-2) 1
            norm_num at h
            linear_combination h / 2
          have hneg2 : fbar (-2) = 3 * fbar 2 - 8 * fbar 1 := by
            norm_num at hneg1; linear_combination h54 + 3 * hneg1
          have h_all : ∀ m : ℤ, fbar m =
              (m : ℂ) * (m - 1) / 2 * fbar 2 - (m : ℂ) * (m - 2) * fbar 1 := by
            intro m
            by_cases hm : m = -2
            · subst hm; norm_num; exact hneg2
            · exact hm_ne m hm
          have h21 : fbar 2 = 2 * fbar 1 := by
            norm_num at hmain hneg1
            linear_combination hmain - hneg2 + 2 * hneg1
          rw [h_all n, h21]
          ring
        · by_cases hp1 : lam = 1
          · subst hp1
            refine linear_of_add_of_ne fbar (fun m k hmk ↦ ?_) n
            have h := h1 k m
            push_cast at h
            have hnz : 2 * ((m : ℂ) - (k : ℂ)) ≠ 0 := by
              rw [← Int.cast_sub]
              exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk))
            have hmul : 2 * ((m : ℂ) - (k : ℂ)) * (fbar (k + m) - fbar m - fbar k) = 0 := by
              linear_combination -h
            linear_combination (mul_eq_zero.mp hmul).resolve_left hnz
          · have h0 : fbar 0 = 0 := by
              have h := h1 0 1
              norm_num at h
              rcases h with hc | h0
              · exact False.elim (h1_eq (by linear_combination -hc))
              · exact h0
            have hodd : ∀ m : ℤ, fbar (-m) = -fbar m := by
              intro m
              by_cases hm : m = 0
              · subst hm; simp [h0]
              · have h := h1 (-m) m
                rw [show -m + m = 0 by ring, h0] at h
                push_cast at h
                have hmul : ((lam + 3) * (m : ℂ)) * (fbar m + fbar (-m)) = 0 := by
                  linear_combination h
                have hnz : (lam + 3) * (m : ℂ) ≠ 0 :=
                  mul_ne_zero (fun hc ↦ hm3 (by linear_combination hc)) (Int.cast_ne_zero.mpr hm)
                exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hnz)
            have hpair : ∀ m : ℤ, (lam + 5) * (lam - 1) * (2 * fbar m - m * fbar 2) = 0 := by
              intro m
              have e9 := h1 2 m
              have e10 := h1 (-2) (m + 2)
              rw [show (2 : ℤ) + m = m + 2 by ring] at e9
              rw [show (-2 : ℤ) + (m + 2) = m by ring, hodd 2] at e10
              push_cast at e9 e10
              linear_combination -((m : ℂ) + lam + 3) * e9 - ((m : ℂ) - 2) * e10
            have hhalf : ∀ m : ℤ, fbar m = (m : ℂ) / 2 * fbar 2 := fun m ↦ by
              have hnz : (lam + 5) * (lam - 1) ≠ 0 :=
                mul_ne_zero (fun hc ↦ hm5 (by linear_combination hc))
                  (fun hc ↦ hp1 (by linear_combination hc))
              linear_combination (mul_eq_zero.mp (hpair m)).resolve_left hnz / 2
            have h21 : fbar 2 = 2 * fbar 1 := by
              have h := h1 (-1) 2
              rw [show (-1 : ℤ) + 2 = 1 by ring, hodd 1] at h
              norm_num at h
              have hmul : (lam + 5) * (fbar 2 - 2 * fbar 1) = 0 := by linear_combination h
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
                (fun hc ↦ hm5 (by linear_combination hc)))
            rw [hhalf n, h21]
            ring
  refine ⟨hfbar, fun n ↦ ?_⟩
  by_cases hm1 : lam = -1
  · subst hm1
    rw [ite_eq_left rfl]
    have h := h2 (n - 1) 1
    rw [hfbar (n - 1), ite_eq_left rfl, show n - 1 + 1 = n by ring] at h
    norm_num at h
    linear_combination -h / 2
  · rw [ite_eq_right hm1]
    by_cases hp1 : lam = 1
    · subst hp1
      rw [ite_eq_left rfl]
      by_cases hn : n = 0
      · subst hn; simp
      · have h := h2 n 0
        rw [hfbar n, ite_eq_right (by norm_num), add_zero] at h
        push_cast at h
        have hmul : (2 * (n : ℂ)) * (g n - (fbar 1 * n + g 0)) = 0 := by
          linear_combination h
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hn)))
    · rw [ite_eq_right hp1]
      have hnz_p : 1 + lam ≠ 0 := fun hc ↦ hm1 (by linear_combination hc)
      have hnz_m : 1 - lam ≠ 0 := fun hc ↦ hp1 (by linear_combination -hc)
      have hg0 : g 0 = 0 := by
        have hb := h2 (-1) 0
        have hc := h2 1 (-1)
        rw [hfbar (-1), ite_eq_right hm1] at hb
        rw [hfbar 1, ite_eq_right hm1] at hc
        norm_num at hb hc
        have hmul : (3 * (1 - lam)) * g 0 = 0 := by
          linear_combination hc - 2 * hb
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hnz_m)
      by_cases hn : n = 0
      · subst hn; simp [hg0]
      · have h := h2 n 0
        rw [hfbar n, ite_eq_right hm1, add_zero, hg0] at h
        push_cast at h
        have hdiv : (1 + lam) * (2 * fbar 1 / (1 + lam)) = 2 * fbar 1 :=
          mul_div_cancel₀ _ hnz_p
        have hmul : ((1 + lam) * (n : ℂ)) * (g n - 2 * fbar 1 / (1 + lam) * n) = 0 := by
          linear_combination h - ((n : ℂ) ^ 2) * hdiv
        have hnz : (1 + lam) * (n : ℂ) ≠ 0 := mul_ne_zero hnz_p (Int.cast_ne_zero.mpr hn)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)

/-- Polynomial solution of the quadratic scalar Lie-cocycle recurrence at `μ = 0` for
`lam ≠ 0` (assuming `b = 0` when `lam = -1`). -/
lemma recurrence_f_quad_mu_zero (lam b : ℂ) (hlam : lam ≠ 0) (hb : lam = -1 → b = 0)
    (f : ℤ → ℂ)
    (hf : ∀ n m : ℤ,
      ((m : ℂ) - lam * n) * f m - ((n : ℂ) - lam * m) * f n =
        ((m - n : ℤ) : ℂ) * (f (n + m) - b ^ 2 * n * m)) :
    ∀ n : ℤ, f n =
      if lam = -2 then
        f 2 / 6 * ((n : ℂ) ^ 3 - n) - f 1 / 3 * ((n : ℂ) ^ 3 - 4 * n) +
          b ^ 2 / 3 * n * (n - 2) * (n - 1)
      else if lam = -1 then
        f 2 / 2 * ((n : ℂ) ^ 2 - n) - f 1 * ((n : ℂ) ^ 2 - 2 * n)
      else
        f 1 * (n : ℂ) + b ^ 2 / (lam + 1) * n * (n - 1) := by
  have hpoly : ∀ m : ℤ,
      (lam - 1) * ((lam + 2) * m - 2 * lam) * f m -
        b ^ 2 * (lam - 2) * m * (m - 2) * (m - 1) =
        (m : ℂ) * (m - 1) * (lam * m - 2) * f 2 +
          (m : ℂ) * (m - 2) * (2 - lam + lam ^ 2 - 2 * lam * m) * f 1 := by
    intro m
    have e1 := hf 1 m
    have e2 := hf 2 m
    have e3 := hf 1 (m + 1)
    rw [show (1 : ℤ) + m = m + 1 by ring] at e1
    rw [show (2 : ℤ) + m = m + 2 by ring] at e2
    rw [show (1 : ℤ) + (m + 1) = m + 2 by ring] at e3
    push_cast at e1 e2 e3
    linear_combination
      (((m : ℂ) - 1) * ((m : ℂ) - 2)) * e3 +
      (((m : ℂ) - 2) * ((m : ℂ) + 1 - lam)) * e1 -
      ((m : ℂ) * ((m : ℂ) - 1)) * e2
  intro n
  by_cases hm2 : lam = -2
  · subst hm2
    rw [ite_eq_left rfl]
    have hp := hpoly n
    norm_num at hp
    linear_combination -hp / 12
  · rw [ite_eq_right hm2]
    by_cases hm1 : lam = -1
    · have hb0 : b = 0 := hb hm1
      subst hm1 hb0
      rw [ite_eq_left rfl]
      have hm_ne : ∀ m : ℤ, m ≠ -2 → f m =
          f 2 / 2 * ((m : ℂ) ^ 2 - m) - f 1 * ((m : ℂ) ^ 2 - 2 * m) := by
        intro m hm
        have hp := hpoly m
        norm_num at hp
        have hmul : (2 * ((m : ℂ) + 2)) *
            (f m - (f 2 / 2 * ((m : ℂ) ^ 2 - m) - f 1 * ((m : ℂ) ^ 2 - 2 * m))) = 0 := by
          linear_combination -hp
        have hnz : 2 * ((m : ℂ) + 2) ≠ 0 := by
          refine mul_ne_zero two_ne_zero ?_
          rw [show (m : ℂ) + 2 = ((m + 2 : ℤ) : ℂ) by push_cast; ring]
          exact Int.cast_ne_zero.mpr (by omega)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
      by_cases hn : n = -2
      · subst hn
        have hneg1 := hm_ne (-1) (by omega)
        have h47 : f (-2) = 3 * f (-1) + f 1 := by
          have h := hf 1 (-2)
          norm_num at h
          linear_combination -h
        norm_num at hneg1 ⊢
        linear_combination h47 + 3 * hneg1
      · exact hm_ne n hn
    · rw [ite_eq_right hm1]
      by_cases hp1 : lam = 1
      · subst hp1
        let q : ℤ → ℂ := fun m ↦ f m - b ^ 2 / 2 * (m : ℂ) * ((m : ℂ) - 1)
        have hq : ∀ m : ℤ, q m = q 1 * (m : ℂ) := by
          refine linear_of_add_of_ne q (fun m k hmk ↦ ?_)
          have h := hf k m
          push_cast at h
          have hnz : (m : ℂ) - (k : ℂ) ≠ 0 := by
            rw [← Int.cast_sub]
            exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)
          have hmul : ((m : ℂ) - (k : ℂ)) * (f (k + m) - f m - f k - b ^ 2 * k * m) = 0 := by
            linear_combination -h
          have hstep := (mul_eq_zero.mp hmul).resolve_left hnz
          simp only [q]
          push_cast
          linear_combination hstep
        have hqn := hq n
        simp only [q, Int.cast_one, sub_self, mul_zero, sub_zero] at hqn
        norm_num
        linear_combination hqn
      · have hf0 : f 0 = 0 := by
          have h := hf 1 0
          norm_num at h
          exact h.resolve_left hlam
        have h5513 : (1 + lam) * (f (-1) + f 1) = 2 * b ^ 2 := by
          have h := hf 1 (-1)
          rw [show (1 : ℤ) + (-1) = 0 by ring, hf0] at h
          norm_num at h
          linear_combination -h
        have h36 : ∀ m : ℤ, (1 - lam) * (1 + lam) * (2 + lam) * f m =
            (1 - lam) * (1 + lam) * (2 + lam) * m * f 1 +
              b ^ 2 * (1 - lam) * (2 + lam) * m * (m - 1) := by
          intro m
          have e1 := hf 1 m
          have e2 := hf (-1) (m + 1)
          rw [show (1 : ℤ) + m = m + 1 by ring] at e1
          rw [show (-1 : ℤ) + (m + 1) = m by ring] at e2
          push_cast at e1 e2
          linear_combination
            ((1 + lam) * ((m : ℂ) - 1)) * e2 +
            ((1 + lam) * ((m : ℂ) + 1 + lam)) * e1 -
            (((m : ℂ) - 1) * (lam * ((m : ℂ) + 1) + 1)) * h5513
        have hnz : (1 - lam) * (1 + lam) * (2 + lam) ≠ 0 :=
          mul_ne_zero
            (mul_ne_zero (fun hc ↦ hp1 (by linear_combination -hc))
              (fun hc ↦ hm1 (by linear_combination hc)))
            (fun hc ↦ hm2 (by linear_combination hc))
        have hnz1 : lam + 1 ≠ 0 := fun hc ↦ hm1 (by linear_combination hc)
        have hdiv : (lam + 1) * (b ^ 2 / (lam + 1)) = b ^ 2 := mul_div_cancel₀ _ hnz1
        have hmul : (1 - lam) * (1 + lam) * (2 + lam) *
            (f n - (f 1 * (n : ℂ) + b ^ 2 / (lam + 1) * n * (n - 1))) = 0 := by
          linear_combination (h36 n) - ((1 - lam) * (2 + lam) * (n : ℂ) * ((n : ℂ) - 1)) * hdiv
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)

private lemma derZero_fL1 {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    fL₁ d n = fL₁ d 1 * (n : ℂ) := by
  refine linear_of_add_of_ne (fL₁ d) (fun m k hmk ↦ ?_) n
  have h := eq_LL_l hd k m
  have hnz : ((m - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)
  have hz := (mul_eq_zero.mp h).resolve_left hnz
  linear_combination hz

private lemma derZero_fL2_fY3_mu_zero {lam : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam 0) (TwistedDeformSV lam 0)}
    (hd : d ∈ derZeroSubmodule lam 0) :
    (∀ n : ℤ, fL₂ d n = if lam = -1 then 0 else fL₂ d 1 * (n : ℂ)) ∧
    (∀ n : ℤ, fY₃ d n =
      if lam = -1 then fY₃ d 1 * (n : ℂ)
      else if lam = 1 then fL₂ d 1 * (n : ℂ) + fY₃ d 0
      else 2 * fL₂ d 1 / (1 + lam) * (n : ℂ)) :=
  recurrence_fbar_g_mu_zero lam (fL₂ d) (fY₃ d)
    (fun a b ↦ by simpa [mul_zero, add_zero] using eq_LL_y hd a b)
    (fun a b ↦ by simpa [mul_zero, add_zero] using eq_LY_m hd a b)

private lemma derZero_fL3_mu_zero {lam mu : ℂ} (hValid : ValidParams lam mu) (hmu : mu = 0)
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    fL₃ d n =
      if lam = -2 then fL₃ d 2 / 6 * ((n : ℂ) ^ 3 - n) - fL₃ d 1 / 3 * ((n : ℂ) ^ 3 - 4 * n)
      else if lam = -1 then fL₃ d 2 / 2 * ((n : ℂ) ^ 2 - n) - fL₃ d 1 * ((n : ℂ) ^ 2 - 2 * n)
      else fL₃ d 1 * (n : ℂ) := by
  have hlam0 : lam ≠ 0 := hValid.lam_ne_zero_of_mu_eq_zero hmu
  have hrec := recurrence_f_quad_mu_zero lam 0 hlam0 (fun _ ↦ rfl) (fL₃ d) fun a b ↦ by
    have h := eq_LL_m hd a b
    have h' : ((b : ℂ) - lam * a) * fL₃ d b - ((a : ℂ) - lam * b) * fL₃ d a =
        ((b - a : ℤ) : ℂ) * fL₃ d (a + b) := by
      linear_combination h - (2 * (fL₃ d b - fL₃ d a)) * hmu
    simpa [zero_pow two_ne_zero, zero_mul, sub_zero] using h'
  simpa [zero_pow two_ne_zero, zero_div, zero_mul, add_zero] using hrec n

/-- Diagonal coordinate formulas for a degree-0 derivation on basis elements `basisL lam mu n`. -/
lemma derZero_lemma2 {lam mu : ℂ} (hValid : ValidParams lam mu)
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) :
    let a := (d (basisL lam mu 1)).l 1
    let b := (d (basisL lam mu 1)).y 1
    let c := (d (basisL lam mu 2)).m 2
    let cbar := (d (basisL lam mu 1)).m 1
    let e := (d (basisL lam mu 0)).y 0
    let ebar := (d (basisL lam mu 0)).m 0
    (∀ n : ℤ, (d (basisL lam mu n)).l n = a * n) ∧
    (∀ n : ℤ,
      ((¬ ∃ k : ℤ, mu = (k : ℂ)) →
        (d (basisL lam mu n)).y n = e / (2 * mu) * (2 * mu - (lam + 1) * n)) ∧
      (mu = 0 →
        (d (basisL lam mu n)).y n = if lam = -1 then 0 else b * n)) ∧
    ((¬ ∃ k : ℤ, mu = (k : ℂ)) → ∀ n : ℤ,
      (d (basisL lam mu n)).m n = ebar / (2 * mu) * (2 * mu - lam * n)) ∧
    (mu = 0 → ∀ n : ℤ,
      (d (basisL lam mu n)).m n =
        if lam = -2 then c / 6 * ((n : ℂ) ^ 3 - n) - cbar / 3 * ((n : ℂ) ^ 3 - 4 * n)
        else if lam = -1 then c / 2 * ((n : ℂ) ^ 2 - n) - cbar * ((n : ℂ) ^ 2 - 2 * n)
        else cbar * n) := by
  refine ⟨fun n ↦ derZero_fL1 hd n, fun n ↦ ⟨fun hnot ↦ ?_, fun hmu ↦ ?_⟩,
    fun hnot n ↦ ?_, fun hmu n ↦ ?_⟩
  · have hmu0 : mu ≠ 0 := ValidParams.mu_ne_zero_of_not_int hnot
    have h2mu : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu0
    have h := eq_LL_y hd 0 n
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_sub, zero_add] at h
    have hmul : (2 * mu) * fL₂ d n = (2 * mu - (lam + 1) * n) * fL₂ d 0 := by
      linear_combination h
    calc
      (d (basisL lam mu n)).y n = fL₂ d n := rfl
      _ = ((2 * mu) * fL₂ d n) / (2 * mu) := (mul_div_cancel_left₀ _ h2mu).symm
      _ = ((2 * mu - (lam + 1) * n) * fL₂ d 0) / (2 * mu) := by rw [hmul]
      _ = fL₂ d 0 / (2 * mu) * (2 * mu - (lam + 1) * n) := by ring
  · subst hmu
    exact (derZero_fL2_fY3_mu_zero hd).1 n
  · have hmu0 : mu ≠ 0 := ValidParams.mu_ne_zero_of_not_int hnot
    have h2mu : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu0
    have h := eq_LL_m hd 0 n
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_sub, zero_add] at h
    have hmul : (2 * mu) * fL₃ d n = (2 * mu - lam * n) * fL₃ d 0 := by
      linear_combination h
    calc
      (d (basisL lam mu n)).m n = fL₃ d n := rfl
      _ = ((2 * mu) * fL₃ d n) / (2 * mu) := (mul_div_cancel_left₀ _ h2mu).symm
      _ = ((2 * mu - lam * n) * fL₃ d 0) / (2 * mu) := by rw [hmul]
      _ = fL₃ d 0 / (2 * mu) * (2 * mu - lam * n) := by ring
  · exact derZero_fL3_mu_zero hValid hmu hd n

private lemma derZero_fY1 {lam mu : ℂ}
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    fY₁ d n = 0 := by
  by_cases hmu : mu = 0
  · subst hmu
    have heq : ∀ a b : ℤ,
        2 * ((b - a : ℤ) : ℂ) * fY₁ d b - (2 * (b : ℂ) - (1 + lam) * a) * fY₁ d (a + b) = 0 := by
      intro a b
      simpa [mul_zero, add_zero] using eq_LY_l hd a b
    have h63 : ∀ a : ℤ, (1 + lam) * a * fY₁ d a = 2 * a * fY₁ d 0 := by
      intro a
      have h := heq a 0
      simp only [Int.cast_zero, zero_sub, Int.cast_neg, add_zero, mul_zero] at h
      linear_combination h
    by_cases hm1 : lam = -1
    · subst hm1
      have hf0 : fY₁ d 0 = 0 := by
        have h := h63 1
        norm_num at h
        exact h
      by_cases hn : n = 0
      · subst hn; exact hf0
      · have h := heq (-n) n
        rw [show -n + n = 0 by ring, hf0, mul_zero, sub_zero] at h
        push_cast at h
        have hmul : (4 * (n : ℂ)) * fY₁ d n = 0 := by linear_combination h
        exact (mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn))
    · by_cases hp1 : lam = 1
      · subst hp1
        have hconst : ∀ a : ℤ, fY₁ d a = fY₁ d 0 := by
          intro a
          by_cases ha : a = 0
          · subst ha; rfl
          · have h := heq a 0
            norm_num at h
            have hmul : (2 * (a : ℂ)) * (fY₁ d a - fY₁ d 0) = 0 := by linear_combination h
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
              (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr ha)))
        have hYM := congr_arg (fun u : TwistedDeformSV 1 0 ↦ u.m 5)
          (d.apply_lie_eq_add (basisY 1 0 2) (basisM 1 0 3))
        rw [lie_basisY_basisM, map_zero, derZero_apply_basisY hd 2,
          derZero_apply_basisM hd 3] at hYM
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisM, lie_basisY_basisM,
          lie_basisM_basisM, lie_basisY_basisL, lie_basisY_basisY, smul_smul, add_m,
          smul_m, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          basisY_m, basisM_m, add_zero, zero_add, smul_zero, zero_m, Finsupp.coe_zero,
          Pi.zero_apply] at hYM
        norm_num at hYM
        have hYY := congr_arg (fun u : TwistedDeformSV 1 0 ↦ u.y 3)
          (d.apply_lie_eq_add (basisY 1 0 1) (basisY 1 0 2))
        rw [lie_basisY_basisY, show (1 + 2 : ℤ) = 3 by rfl, map_smul,
          derZero_apply_basisY hd 1, derZero_apply_basisY hd 2,
          derZero_apply_basisM hd 3] at hYY
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisY, lie_basisY_basisL,
          lie_basisY_basisY, lie_basisM_basisY, lie_basisY_basisM, smul_smul, add_y,
          smul_y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          basisL_y, basisY_y, basisM_y, Finsupp.single_eq_same, mul_one, add_zero, zero_add,
          smul_zero] at hYY
        norm_num at hYY
        rw [hconst 2] at hYM
        rw [hconst 1, hconst 2] at hYY
        rw [hconst n]
        linear_combination -(hYM + hYY) / 3
      · have hf0 : fY₁ d 0 = 0 := by
          have h := heq 1 1
          rw [show (1 : ℤ) + 1 = 2 by rfl] at h
          push_cast at h
          have hf2 : fY₁ d 2 = 0 := by
            have hmul : (1 - lam) * fY₁ d 2 = 0 := by linear_combination -h
            exact (mul_eq_zero.mp hmul).resolve_left (fun hc ↦ hp1 (by linear_combination -hc))
          have h2 := h63 2
          rw [hf2, mul_zero] at h2
          push_cast at h2
          have hmul : 4 * fY₁ d 0 = 0 := by linear_combination -h2
          exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
        by_cases hn : n = 0
        · subst hn; exact hf0
        · have h := h63 n
          rw [hf0, mul_zero] at h
          have hnz : (1 + lam) * (n : ℂ) ≠ 0 :=
            mul_ne_zero (fun hc ↦ hm1 (by linear_combination hc)) (Int.cast_ne_zero.mpr hn)
          exact (mul_eq_zero.mp h).resolve_left hnz
  · have h := eq_LY_l hd 0 n
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h
    have hmul : (-2 * mu) * fY₁ d n = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hmu)

private lemma derZero_fY2 {lam mu : ℂ} (hValid : ValidParams lam mu)
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) (n : ℤ) :
    fY₂ d n = fL₁ d 1 * (n : ℂ) + fY₂ d 0 := by
  have heq : ∀ a b : ℤ,
      (2 * (b : ℂ) - (1 + lam) * a + 2 * mu) *
        (fY₂ d b - fY₂ d (a + b) + fL₁ d 1 * (a : ℂ)) = 0 := by
    intro a b
    have h := eq_LY_y hd a b
    rwa [derZero_fL1 hd a] at h
  by_cases hm1 : lam = -1
  · subst hm1
    have h1 := heq (n - 1) 1
    rw [show n - 1 + 1 = n by ring] at h1
    have hnz : (2 : ℂ) * ((1 : ℤ) : ℂ) + 2 * mu ≠ 0 := by
      have hmu1 := hValid.add_mu_ne_zero (k := 1) one_ne_zero
      intro hc
      apply hmu1
      push_cast at hc ⊢
      linear_combination hc / 2
    have h1' : (2 * ((1 : ℤ) : ℂ) + 2 * mu) *
        (fY₂ d 1 - fY₂ d n + fL₁ d 1 * ((n - 1 : ℤ) : ℂ)) = 0 := by
      simpa using h1
    have hdiff1 : fY₂ d 1 - fY₂ d n + fL₁ d 1 * ((n - 1 : ℤ) : ℂ) = 0 :=
      (mul_eq_zero.mp h1').resolve_left hnz
    have h0 := heq (-1) 1
    rw [show (-1 : ℤ) + 1 = 0 by ring] at h0
    have h0' : (2 * ((1 : ℤ) : ℂ) + 2 * mu) *
        (fY₂ d 1 - fY₂ d 0 + fL₁ d 1 * ((-1 : ℤ) : ℂ)) = 0 := by
      simpa using h0
    have hdiff0 : fY₂ d 1 - fY₂ d 0 + fL₁ d 1 * ((-1 : ℤ) : ℂ) = 0 :=
      (mul_eq_zero.mp h0').resolve_left hnz
    push_cast at hdiff1 hdiff0
    linear_combination hdiff0 - hdiff1
  · by_cases hmu : mu = 0
    · subst hmu
      by_cases hn : n = 0
      · subst hn; simp
      · have h := heq n 0
        rw [add_zero] at h
        have hnz : -((1 + lam) * (n : ℂ)) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (fun hc ↦ hm1 (by linear_combination hc))
            (Int.cast_ne_zero.mpr hn))
        have hmul : -((1 + lam) * (n : ℂ)) * (fY₂ d 0 - fY₂ d n + fL₁ d 1 * n) = 0 := by
          simpa [Int.cast_zero, mul_zero, zero_sub, add_zero] using h
        linear_combination -((mul_eq_zero.mp hmul).resolve_left hnz)
    · have h69 : ∀ m : ℤ,
          ((3 + lam) * m + 2 * mu) * (fY₂ d m - fL₁ d 1 * m - fY₂ d 0) = 0 := by
        intro m
        have h := heq (-m) m
        rw [show -m + m = 0 by ring] at h
        push_cast at h
        linear_combination h
      by_cases hzero : (3 + lam) * n + 2 * mu ≠ 0
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (h69 n)).resolve_left hzero) |> fun hr ↦
          by linear_combination hr
      · rw [not_ne_iff] at hzero
        have hlam3 : 3 + lam ≠ 0 := fun hc ↦ by
          apply hmu
          have : 2 * mu = 0 := by linear_combination hzero - hc * (n : ℂ)
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have hsucc : fY₂ d (n + 1) = fL₁ d 1 * ((n + 1 : ℤ) : ℂ) + fY₂ d 0 := by
          have h := h69 (n + 1)
          have hnz : (3 + lam) * ((n + 1 : ℤ) : ℂ) + 2 * mu ≠ 0 := by
            push_cast
            rw [show (3 + lam) * ((n : ℂ) + 1) + 2 * mu =
              ((3 + lam) * n + 2 * mu) + (3 + lam) by ring, hzero, zero_add]
            exact hlam3
          linear_combination (mul_eq_zero.mp h).resolve_left hnz
        have hstep : ((2 * n - (1 + lam) + 2 * mu) * (fY₂ d n - fL₁ d 1 * n - fY₂ d 0)) = 0 := by
          have h := heq 1 n
          rw [show (1 : ℤ) + n = n + 1 by ring, hsucc] at h
          push_cast at h ⊢
          linear_combination h
        by_cases hn1 : n = -1
        · subst hn1
          have h2mu : 2 * mu = 3 + lam := by push_cast at hzero; linear_combination hzero
          by_cases hm2 : lam = -2
          · exfalso
            rcases hValid with ⟨rfl, _⟩ | h2
            · exact hmu rfl
            · exact h2 1 (by push_cast; linear_combination h2mu + hm2)
          · have h := heq (-1) 0
            rw [show (-1 : ℤ) + 0 = -1 by ring] at h
            push_cast at h
            have hmul : (2 * (lam + 2)) *
                (fY₂ d (-1) - (fL₁ d 1 * (-1 : ℤ) + fY₂ d 0)) = 0 := by
              push_cast
              linear_combination -h + (fY₂ d 0 - fY₂ d (-1) - fL₁ d 1) * h2mu
            have hnz : 2 * (lam + 2) ≠ 0 :=
              mul_ne_zero two_ne_zero (fun hc ↦ hm2 (by linear_combination hc))
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
        · have hnz : 2 * (n : ℂ) - (1 + lam) + 2 * mu ≠ 0 := by
            have heq' : 2 * (n : ℂ) - (1 + lam) + 2 * mu = -(1 + lam) * ((n : ℂ) + 1) := by
              linear_combination hzero
            rw [heq']
            refine mul_ne_zero (neg_ne_zero.mpr (fun hc ↦ hm1 (by linear_combination hc))) ?_
            rw [show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
            exact Int.cast_ne_zero.mpr (by omega)
          linear_combination (mul_eq_zero.mp hstep).resolve_left hnz

/-- Diagonal coordinate formulas for a degree-0 derivation on basis elements `basisY lam mu n`. -/
lemma derZero_lemma3 {lam mu : ℂ} (hValid : ValidParams lam mu)
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) :
    let a := (d (basisL lam mu 1)).l 1
    let b := (d (basisL lam mu 1)).y 1
    let e := (d (basisL lam mu 0)).y 0
    let abar := (d (basisY lam mu 0)).y 0
    let bhat := (d (basisY lam mu 1)).m 1
    let bbar := (d (basisY lam mu 0)).m 0
    (∀ n : ℤ, (d (basisY lam mu n)).l n = 0) ∧
    (∀ n : ℤ, (d (basisY lam mu n)).y n = a * n + abar) ∧
    (mu ≠ 0 → ∀ n : ℤ, (d (basisY lam mu n)).m n = -(e / mu) * n) ∧
    (mu = 0 → ∀ n : ℤ,
      (d (basisY lam mu n)).m n =
        if lam = -1 then bhat * n
        else if lam = 1 then b * n + bbar
        else 2 * b / (1 + lam) * n) := by
  dsimp only
  refine ⟨fun n ↦ derZero_fY1 hd n, fun n ↦ derZero_fY2 hValid hd n,
    fun hmu n ↦ ?_, fun hmu n ↦ ?_⟩
  · have h := eq_LY_m hd 0 n
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h
    have hdiv : mu * (fL₂ d 0 / mu) = fL₂ d 0 := mul_div_cancel₀ _ hmu
    have hmul : (2 * mu) * (fY₃ d n + (fL₂ d 0 / mu) * (n : ℂ)) = 0 := by
      linear_combination h + 2 * (n : ℂ) * hdiv
    have hres := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hmu)
    change fY₃ d n = -(fL₂ d 0 / mu) * (n : ℂ)
    linear_combination hres
  · subst hmu
    exact (derZero_fL2_fY3_mu_zero hd).2 n

/-- Diagonal coordinate formulas for a degree-0 derivation on basis elements `basisM lam mu n`. -/
lemma derZero_lemma4 {lam mu : ℂ} (hValid : ValidParams lam mu)
    {d : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd : d ∈ derZeroSubmodule lam mu) :
    let a := (d (basisL lam mu 1)).l 1
    let abar := (d (basisY lam mu 0)).y 0
    ∀ n : ℤ,
      (d (basisM lam mu n)).l n = 0 ∧
      (d (basisM lam mu n)).y n = 0 ∧
      (d (basisM lam mu n)).m n = a * n + 2 * abar := by
  dsimp only
  have heq : ∀ a b : ℤ,
      ((b - a : ℤ) : ℂ) * fM₁ d (a + b) = 0 ∧
      ((b - a : ℤ) : ℂ) * fM₂ d (a + b) = 0 ∧
      ((b - a : ℤ) : ℂ) * (fM₃ d (a + b) - (fL₁ d 1 * (a + b : ℤ) + 2 * fY₂ d 0)) = 0 := by
    intro a b
    have h := d.apply_lie_eq_add (basisY lam mu a) (basisY lam mu b)
    rw [lie_basisY_basisY, map_smul, derZero_apply_basisY hd a, derZero_apply_basisY hd b,
      derZero_apply_basisM hd (a + b), derZero_fY1 hd a, derZero_fY1 hd b,
      derZero_fY2 hValid hd a, derZero_fY2 hValid hd b] at h
    simp only [zero_smul, zero_add, add_lie, lie_add, smul_lie, lie_smul, lie_basisY_basisY,
      lie_basisY_basisM, lie_basisM_basisY, smul_zero, add_zero, smul_smul] at h
    refine ⟨?_, ?_, ?_⟩
    · have hl := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l (a + b)) h
      simp only [add_l, smul_l, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, basisL_l, basisY_l, basisM_l, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_same, mul_one, mul_zero, add_zero] at hl
      linear_combination hl
    · have hy := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y (a + b)) h
      simp only [add_y, smul_y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, basisL_y, basisY_y, basisM_y, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_same, mul_one, mul_zero, add_zero, zero_add] at hy
      linear_combination hy
    · have hm := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m (a + b)) h
      simp only [add_m, smul_m, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, basisL_m, basisY_m, basisM_m, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_eq_same, mul_one, mul_zero, zero_add] at hm
      push_cast at hm ⊢
      linear_combination hm
  intro n
  by_cases hn : n = 0
  · subst hn
    obtain ⟨h1, h2, h3⟩ := heq (-1) 1
    norm_num at h1 h2 h3
    exact ⟨h1, h2, by dsimp [fM₃, fL₁, fY₂] at h3; push_cast at h3 ⊢; linear_combination h3⟩
  · obtain ⟨h1, h2, h3⟩ := heq 0 n
    rw [zero_add] at h1 h2 h3
    have hnz : ((n - 0 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact ⟨(mul_eq_zero.mp h1).resolve_left hnz,
           (mul_eq_zero.mp h2).resolve_left hnz,
           sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hnz)⟩

end DiagonalRecurrences

end Papers.arxiv_1005_5506
