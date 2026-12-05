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

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.SMul

/-!
# Twisted Deformative Schrödinger–Virasoro Lie Algebras: Carriers and Grading

This module constructs the twisted deformative Schrödinger–Virasoro Lie algebra
$\mathscr{L}(\lambda, \mu)$ over $\mathbb{C}$ with basis
$\{L_n, Y_n, M_n \mid n \in \mathbb{Z}\}$ and establishes its structural foundations:

* The admissibility predicate `ValidParams lam mu` encoding the standing parameter assumptions:
  either $\mu \notin \frac{1}{2}\mathbb{Z}$, or $\mu = 0$ with $\lambda \neq 0$.
* The concrete carrier `TwistedDeformSV lam mu` consisting of triples `(l, y, m)` of finitely
  supported functions `ℤ →₀ ℂ`, with its `AddCommGroup`, `Module ℂ`, `LieRing`, `LieAlgebra ℂ`,
  $\mathbb{Z}$-grading `gradeSubmodule lam mu` (`GradedLieAlgebra`), and basis vectors
  `basisL`, `basisY`, `basisM`.
* Scoped `Group (L ≃ₗ⁅R⁆ L)` instance (`instGroupLieEquiv`) with composition order
  `(f * g) x = f (g x)` matching `LinearEquiv.automorphismGroup`.

## Main declarations

* `Papers.arxiv_1005_5506.ValidParams`
* `Papers.arxiv_1005_5506.TwistedDeformSV`
* `Papers.arxiv_1005_5506.TwistedDeformSV.basisL`, `basisY`, `basisM`
* `Papers.arxiv_1005_5506.TwistedDeformSV.gradeSubmodule`
* `Papers.arxiv_1005_5506.instGroupLieEquiv`

## Source correspondence

* Section 1 (`arXiv:1005.5506v2`, `main.tex`, lines 77–100): parameter condition Eq. (1.1),
  Lie algebra $\mathscr{L}$, and $\mathbb{Z}$-grading.

## Formalization notes

* None in this module (see `Witt.lean` for Section 1 ideal uniqueness).
-/

public section

namespace Papers.arxiv_1005_5506

open scoped BigOperators
open Finsupp

/-! ### 1. Group structure on Lie automorphisms (paper-scoped) -/

section LieEquivGroup

/-- Scoped group structure on Lie algebra automorphisms `L ≃ₗ⁅R⁆ L` matching Mathlib's
`LinearEquiv.automorphismGroup` convention: `(f * g) x = f (g x)` (`g.trans f`). -/
scoped instance instGroupLieEquiv {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] : Group (L ≃ₗ⁅R⁆ L) where
  mul f g := g.trans f
  one := .refl
  inv f := f.symm
  mul_assoc _ _ _ := rfl
  one_mul f := LieEquiv.ext fun _ ↦ rfl
  mul_one f := LieEquiv.ext fun _ ↦ rfl
  inv_mul_cancel f := f.self_trans_symm

@[scoped simp, scoped grind =]
lemma lieEquiv_one_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x : L) :
    (1 : L ≃ₗ⁅R⁆ L) x = x :=
  rfl

@[scoped simp, scoped grind =]
lemma lieEquiv_mul_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f g : L ≃ₗ⁅R⁆ L) (x : L) :
    (f * g) x = f (g x) :=
  rfl

@[scoped simp, scoped grind =]
lemma lieEquiv_inv_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f : L ≃ₗ⁅R⁆ L) (x : L) :
    f⁻¹ x = f.symm x :=
  rfl

end LieEquivGroup

/-! ### 2. Admissible parameters -/

/-- Standing parameter assumption: either `μ ∉ (1/2) ℤ` (equivalently `2 * μ` is not an integer),
or `μ = 0` and `λ ≠ 0`. -/
@[expose] def ValidParams (lam mu : ℂ) : Prop :=
  (mu = 0 ∧ lam ≠ 0) ∨ ∀ k : ℤ, 2 * mu ≠ (k : ℂ)

lemma validParams_def (lam mu : ℂ) :
    ValidParams lam mu ↔ (mu = 0 ∧ lam ≠ 0) ∨ ∀ k : ℤ, 2 * mu ≠ (k : ℂ) :=
  Iff.rfl

lemma validParams_iff_not_halfInt (lam mu : ℂ) :
    ValidParams lam mu ↔
      (∀ k : ℤ, mu ≠ (k : ℂ) + (1 / 2 : ℂ)) ∧ (∀ k : ℤ, mu = (k : ℂ) → mu = 0 ∧ lam ≠ 0) := by
  rw [validParams_def]
  constructor
  · rintro (⟨rfl, hlam⟩ | hmu)
    · refine ⟨fun k hk ↦ ?_, fun _ _ ↦ ⟨rfl, hlam⟩⟩
      have h2 : (2 : ℂ) * (0 : ℂ) = 2 * ((k : ℂ) + 1 / 2) := by rw [hk]
      have h2' : ((2 * k + 1 : ℤ) : ℂ) = 0 := by
        push_cast; linear_combination -h2
      exact absurd (Int.cast_eq_zero.mp h2') (by omega)
    · refine ⟨fun k hk ↦ hmu (2 * k + 1) ?_, fun k hk ↦ False.elim (hmu (2 * k) ?_)⟩
      · push_cast; linear_combination 2 * hk
      · push_cast; linear_combination 2 * hk
  · rintro ⟨hhalf, hint⟩
    by_cases h2 : ∃ m : ℤ, 2 * mu = (m : ℂ)
    · obtain ⟨m, hm⟩ := h2
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left
        apply hint k
        have hkk : ((k + k : ℤ) : ℂ) = 2 * (k : ℂ) := by push_cast; ring
        have h2c : (2 : ℂ) * (mu - k) = 0 := by linear_combination hm + hkk
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2c).resolve_left two_ne_zero)
      · exfalso
        apply hhalf k
        have hkk : ((2 * k + 1 : ℤ) : ℂ) = 2 * (k : ℂ) + 1 := by push_cast; ring
        have h2c : (2 : ℂ) * (mu - ((k : ℂ) + 1 / 2)) = 0 := by linear_combination hm + hkk
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2c).resolve_left two_ne_zero)
    · right
      intro k hk
      exact h2 ⟨k, hk⟩

lemma ValidParams.add_mu_ne_zero {lam mu : ℂ} (h : ValidParams lam mu) {k : ℤ} (hk : k ≠ 0) :
    (k : ℂ) + mu ≠ 0 := by
  intro heq
  rcases h with ⟨rfl, _⟩ | hmu
  · rw [add_zero] at heq
    exact hk (Int.cast_eq_zero.mp heq)
  · apply hmu (-2 * k)
    push_cast
    linear_combination 2 * heq

lemma ValidParams.add_two_mu_ne_zero {lam mu : ℂ} (h : ValidParams lam mu) {k : ℤ} (hk : k ≠ 0) :
    (k : ℂ) + 2 * mu ≠ 0 := by
  intro heq
  rcases h with ⟨rfl, _⟩ | hmu
  · rw [mul_zero, add_zero] at heq
    exact hk (Int.cast_eq_zero.mp heq)
  · apply hmu (-k)
    push_cast
    linear_combination heq

lemma ValidParams.sub_mu_ne_zero {lam mu : ℂ} (h : ValidParams lam mu) {k : ℤ} (hk : k ≠ 0) :
    (k : ℂ) - mu ≠ 0 := by
  intro heq
  apply h.add_mu_ne_zero (k := -k) (neg_ne_zero.mpr hk)
  push_cast
  linear_combination -heq

lemma ValidParams.sub_two_mu_ne_zero {lam mu : ℂ} (h : ValidParams lam mu) {k : ℤ} (hk : k ≠ 0) :
    (k : ℂ) - 2 * mu ≠ 0 := by
  intro heq
  apply h.add_two_mu_ne_zero (k := -k) (neg_ne_zero.mpr hk)
  push_cast
  linear_combination -heq

lemma ValidParams.two_mul_add_mu_ne_zero {lam mu : ℂ} (h : ValidParams lam mu) {k : ℤ}
    (hk : k ≠ 0) :
    2 * (k : ℂ) + mu ≠ 0 := by
  intro heq
  rcases h with ⟨rfl, _⟩ | hmu
  · rw [add_zero] at heq
    have hk' : ((k : ℂ) = 0) := (mul_eq_zero.mp heq).resolve_left two_ne_zero
    exact hk (Int.cast_eq_zero.mp hk')
  · apply hmu (-4 * k)
    push_cast
    linear_combination 2 * heq

/-! ### 3. Twisted deformative Schrödinger–Virasoro Lie algebra `TwistedDeformSV` -/

/-- Carrier of the twisted deformative Schrödinger–Virasoro Lie algebra
$\mathscr{L}(\lambda, \mu) = \bigoplus_{n \in \mathbb{Z}}
(\mathbb{C} L_n \oplus \mathbb{C} Y_n \oplus \mathbb{C} M_n)$,
represented by triples of finitely supported functions `ℤ →₀ ℂ`. -/
@[ext]
structure TwistedDeformSV (lam mu : ℂ) where
  /-- Coefficients of the Virasoro basis elements `L_n`. -/
  l : ℤ →₀ ℂ
  /-- Coefficients of the primary/fermionic-spin basis elements `Y_n`. -/
  y : ℤ →₀ ℂ
  /-- Coefficients of the central-extension-type basis elements `M_n`. -/
  m : ℤ →₀ ℂ

namespace TwistedDeformSV

section LinearStructure

variable {lam mu : ℂ}

instance : Zero (TwistedDeformSV lam mu) := ⟨⟨0, 0, 0⟩⟩
instance : Inhabited (TwistedDeformSV lam mu) := ⟨0⟩
noncomputable instance : Add (TwistedDeformSV lam mu) :=
  ⟨fun x z ↦ ⟨x.l + z.l, x.y + z.y, x.m + z.m⟩⟩
noncomputable instance : Neg (TwistedDeformSV lam mu) :=
  ⟨fun x ↦ ⟨-x.l, -x.y, -x.m⟩⟩
noncomputable instance : Sub (TwistedDeformSV lam mu) :=
  ⟨fun x z ↦ ⟨x.l - z.l, x.y - z.y, x.m - z.m⟩⟩
noncomputable instance : SMul ℕ (TwistedDeformSV lam mu) :=
  ⟨fun n x ↦ ⟨n • x.l, n • x.y, n • x.m⟩⟩
noncomputable instance : SMul ℤ (TwistedDeformSV lam mu) :=
  ⟨fun n x ↦ ⟨n • x.l, n • x.y, n • x.m⟩⟩
noncomputable instance : SMul ℂ (TwistedDeformSV lam mu) :=
  ⟨fun c x ↦ ⟨c • x.l, c • x.y, c • x.m⟩⟩

@[simp, grind =] lemma zero_l : (0 : TwistedDeformSV lam mu).l = 0 := rfl
@[simp, grind =] lemma zero_y : (0 : TwistedDeformSV lam mu).y = 0 := rfl
@[simp, grind =] lemma zero_m : (0 : TwistedDeformSV lam mu).m = 0 := rfl

@[simp, grind =] lemma add_l (x z : TwistedDeformSV lam mu) : (x + z).l = x.l + z.l := rfl
@[simp, grind =] lemma add_y (x z : TwistedDeformSV lam mu) : (x + z).y = x.y + z.y := rfl
@[simp, grind =] lemma add_m (x z : TwistedDeformSV lam mu) : (x + z).m = x.m + z.m := rfl

@[simp, grind =] lemma neg_l (x : TwistedDeformSV lam mu) : (-x).l = -x.l := rfl
@[simp, grind =] lemma neg_y (x : TwistedDeformSV lam mu) : (-x).y = -x.y := rfl
@[simp, grind =] lemma neg_m (x : TwistedDeformSV lam mu) : (-x).m = -x.m := rfl

@[simp, grind =] lemma sub_l (x z : TwistedDeformSV lam mu) : (x - z).l = x.l - z.l := rfl
@[simp, grind =] lemma sub_y (x z : TwistedDeformSV lam mu) : (x - z).y = x.y - z.y := rfl
@[simp, grind =] lemma sub_m (x z : TwistedDeformSV lam mu) : (x - z).m = x.m - z.m := rfl

@[simp, grind =] lemma nsmul_l (n : ℕ) (x : TwistedDeformSV lam mu) : (n • x).l = n • x.l := rfl
@[simp, grind =] lemma nsmul_y (n : ℕ) (x : TwistedDeformSV lam mu) : (n • x).y = n • x.y := rfl
@[simp, grind =] lemma nsmul_m (n : ℕ) (x : TwistedDeformSV lam mu) : (n • x).m = n • x.m := rfl

@[simp, grind =] lemma zsmul_l (n : ℤ) (x : TwistedDeformSV lam mu) : (n • x).l = n • x.l := rfl
@[simp, grind =] lemma zsmul_y (n : ℤ) (x : TwistedDeformSV lam mu) : (n • x).y = n • x.y := rfl
@[simp, grind =] lemma zsmul_m (n : ℤ) (x : TwistedDeformSV lam mu) : (n • x).m = n • x.m := rfl

@[simp, grind =] lemma smul_l (c : ℂ) (x : TwistedDeformSV lam mu) : (c • x).l = c • x.l := rfl
@[simp, grind =] lemma smul_y (c : ℂ) (x : TwistedDeformSV lam mu) : (c • x).y = c • x.y := rfl
@[simp, grind =] lemma smul_m (c : ℂ) (x : TwistedDeformSV lam mu) : (c • x).m = c • x.m := rfl

noncomputable instance : AddCommGroup (TwistedDeformSV lam mu) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_smul, one_smul]
  zsmul_neg' n x := by ext <;> simp [add_smul, one_smul]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

noncomputable instance : Module ℂ (TwistedDeformSV lam mu) where
  one_smul x := by ext <;> simp
  mul_smul c₁ c₂ x := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c x z := by ext <;> simp [smul_add]
  add_smul c₁ c₂ x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

/-- Componentwise linear equivalence between `TwistedDeformSV lam mu` and
`(ℤ →₀ ℂ) × (ℤ →₀ ℂ) × (ℤ →₀ ℂ)`. -/
@[expose] noncomputable def equivProd :
    TwistedDeformSV lam mu ≃ₗ[ℂ] (ℤ →₀ ℂ) × (ℤ →₀ ℂ) × (ℤ →₀ ℂ) where
  toFun x := (x.l, x.y, x.m)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨l, y, m⟩; rfl
  map_add' x z := rfl
  map_smul' c x := rfl

variable (lam mu) in
/-- Basis element `L_n` in `TwistedDeformSV lam mu`. -/
@[expose] noncomputable def basisL (n : ℤ) : TwistedDeformSV lam mu := ⟨single n 1, 0, 0⟩

variable (lam mu) in
/-- Basis element `Y_n` in `TwistedDeformSV lam mu`. -/
@[expose] noncomputable def basisY (n : ℤ) : TwistedDeformSV lam mu := ⟨0, single n 1, 0⟩

variable (lam mu) in
/-- Basis element `M_n` in `TwistedDeformSV lam mu`. -/
@[expose] noncomputable def basisM (n : ℤ) : TwistedDeformSV lam mu := ⟨0, 0, single n 1⟩

@[simp, grind =] lemma basisL_l (n : ℤ) : (basisL lam mu n).l = single n 1 := rfl
@[simp, grind =] lemma basisL_y (n : ℤ) : (basisL lam mu n).y = 0 := rfl
@[simp, grind =] lemma basisL_m (n : ℤ) : (basisL lam mu n).m = 0 := rfl

@[simp, grind =] lemma basisY_l (n : ℤ) : (basisY lam mu n).l = 0 := rfl
@[simp, grind =] lemma basisY_y (n : ℤ) : (basisY lam mu n).y = single n 1 := rfl
@[simp, grind =] lemma basisY_m (n : ℤ) : (basisY lam mu n).m = 0 := rfl

@[simp, grind =] lemma basisM_l (n : ℤ) : (basisM lam mu n).l = 0 := rfl
@[simp, grind =] lemma basisM_y (n : ℤ) : (basisM lam mu n).y = 0 := rfl
@[simp, grind =] lemma basisM_m (n : ℤ) : (basisM lam mu n).m = single n 1 := rfl

lemma basisL_ne_zero (n : ℤ) : basisL lam mu n ≠ 0 := by
  intro h; have := congr_arg TwistedDeformSV.l h; simp at this

lemma basisY_ne_zero (n : ℤ) : basisY lam mu n ≠ 0 := by
  intro h; have := congr_arg TwistedDeformSV.y h; simp at this

lemma basisM_ne_zero (n : ℤ) : basisM lam mu n ≠ 0 := by
  intro h; have := congr_arg TwistedDeformSV.m h; simp at this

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

/-- Explicit finite-sum expansion of any element of `TwistedDeformSV lam mu` in the basis
`{L_n, Y_n, M_n | n ∈ ℤ}`. -/
lemma eq_sum_basis (x : TwistedDeformSV lam mu) :
    x = (∑ n ∈ x.l.support, x.l n • basisL lam mu n) +
        (∑ n ∈ x.y.support, x.y n • basisY lam mu n) +
        (∑ n ∈ x.m.support, x.m n • basisM lam mu n) := by
  ext k
  · simp only [add_l, Finsupp.coe_add, Pi.add_apply, finset_sum_l, smul_l,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisL_l, basisY_l, basisM_l,
      Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hk : k ∈ x.l.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; rw [single_eq_of_ne hnk.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [notMem_support_iff.mp hk, Finset.sum_eq_zero]
      intro n hn
      have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
      rw [single_eq_of_ne hkn, mul_zero]
  · simp only [add_y, Finsupp.coe_add, Pi.add_apply, finset_sum_y, smul_y,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisL_y, basisY_y, basisM_y,
      Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    by_cases hk : k ∈ x.y.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; rw [single_eq_of_ne hnk.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [notMem_support_iff.mp hk, Finset.sum_eq_zero]
      intro n hn
      have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
      rw [single_eq_of_ne hkn, mul_zero]
  · simp only [add_m, Finsupp.coe_add, Pi.add_apply, finset_sum_m, smul_m,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisL_m, basisY_m, basisM_m,
      Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    by_cases hk : k ∈ x.m.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; rw [single_eq_of_ne hnk.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [notMem_support_iff.mp hk, Finset.sum_eq_zero]
      intro n hn
      have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
      rw [single_eq_of_ne hkn, mul_zero]

/-- Sum-free `Finsupp.sum` expansion of any element of `TwistedDeformSV lam mu`. -/
lemma eq_finsupp_sum (x : TwistedDeformSV lam mu) :
    x = x.l.sum (fun n c ↦ c • basisL lam mu n) +
        x.y.sum (fun n c ↦ c • basisY lam mu n) +
        x.m.sum (fun n c ↦ c • basisM lam mu n) := by
  simpa [Finsupp.sum] using eq_sum_basis x

/-- Induction principle on `TwistedDeformSV lam mu` via the basis `{L_n, Y_n, M_n}`. -/
lemma induction_on {P : TwistedDeformSV lam mu → Prop}
    (hzero : P 0)
    (hadd : ∀ x z, P x → P z → P (x + z))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x))
    (hL : ∀ n, P (basisL lam mu n))
    (hY : ∀ n, P (basisY lam mu n))
    (hM : ∀ n, P (basisM lam mu n))
    (x : TwistedDeformSV lam mu) : P x := by
  rw [eq_sum_basis x]
  refine hadd _ _ (hadd _ _ ?_ ?_) ?_
  · exact Finset.sum_induction _ _ hadd hzero fun n _ ↦ hsmul _ _ (hL n)
  · exact Finset.sum_induction _ _ hadd hzero fun n _ ↦ hsmul _ _ (hY n)
  · exact Finset.sum_induction _ _ hadd hzero fun n _ ↦ hsmul _ _ (hM n)

/-! #### Lie bracket construction via bilinear maps on `ℤ →₀ ℂ` -/

/-- Weighted convolution bilinear map `(f, g) ↦ ∑ i, j, f(i) g(j) w(i, j) e_{i+j}` on
`ℤ →₀ ℂ`. Exposed for internal use within this paper's Lie-bracket and Witt modules. -/
noncomputable def basisBracket (w : ℤ → ℤ → ℂ) :
    (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun i ↦ LinearMap.smulRight (LinearMap.id (R := ℂ) (M := ℂ))
    (Finsupp.lsum ℂ fun j ↦ LinearMap.smulRight (LinearMap.id (R := ℂ) (M := ℂ))
      (w i j • single (i + j) (1 : ℂ)))

lemma basisBracket_single_single (w : ℤ → ℤ → ℂ) (i j : ℤ) (a b : ℂ) :
    basisBracket w (single i a) (single j b) = (a * b * w i j) • single (i + j) 1 := by
  simp only [basisBracket, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    LinearMap.smul_apply, smul_smul]
  ring_nf

lemma basisBracket_apply_coeff (w : ℤ → ℤ → ℂ) (f g : ℤ →₀ ℂ) (k : ℤ) :
    (basisBracket w f g) k =
      f.sum fun i a ↦ g.sum fun j b ↦ if i + j = k then a * b * w i j else 0 := by
  simp only [basisBracket, Finsupp.lsum_apply]
  change (Finsupp.sum f (fun i ↦ LinearMap.smulRight (LinearMap.id (R := ℂ) (M := ℂ))
    (Finsupp.lsum ℂ fun j ↦ LinearMap.smulRight (LinearMap.id (R := ℂ) (M := ℂ))
      (w i j • single (i + j) (1 : ℂ)))) g) k = _
  rw [LinearMap.finsupp_sum_apply, Finsupp.sum_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.lsum_apply, Finsupp.sum_apply,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  split_ifs
  · ring
  · ring

private lemma basisBracket_single_left (w : ℤ → ℤ → ℂ) (i : ℤ) (g : ℤ →₀ ℂ) (k : ℤ) :
    (basisBracket w (single i 1) g) k = g (k - i) * w i (k - i) := by
  rw [basisBracket_apply_coeff, Finsupp.sum_single_index]
  · simp only [one_mul, Finsupp.sum]
    by_cases hmem : k - i ∈ g.support
    · rw [Finset.sum_eq_single (k - i)]
      · simp
      · intro j _ hj; split_ifs with h <;> [omega; rfl]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with h
      · have : j = k - i := by omega
        subst this; exact absurd hj hmem
      · rfl
  · simp

/-- Bilinear Lie-bracket homomorphism for `TwistedDeformSV lam mu`. -/
noncomputable def svBracketHom (lam mu : ℂ) :
    TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu :=
  let wLL : ℤ → ℤ → ℂ := fun i j ↦ (j - i : ℤ)
  let wLY : ℤ → ℤ → ℂ := fun i j ↦ (j : ℂ) - ((lam + 1) / 2) * i + mu
  let wYL : ℤ → ℤ → ℂ := fun i j ↦ -((i : ℂ) - ((lam + 1) / 2) * j + mu)
  let wYY : ℤ → ℤ → ℂ := fun i j ↦ (j - i : ℤ)
  let wLM : ℤ → ℤ → ℂ := fun i j ↦ (j : ℂ) - lam * i + 2 * mu
  let wML : ℤ → ℤ → ℂ := fun i j ↦ -((i : ℂ) - lam * j + 2 * mu)
  { toFun := fun x ↦
      { toFun := fun z ↦
          ⟨basisBracket wLL x.l z.l,
           basisBracket wLY x.l z.y + basisBracket wYL x.y z.l,
           basisBracket wLM x.l z.m + basisBracket wML x.m z.l +
             basisBracket wYY x.y z.y⟩
        map_add' := fun z₁ z₂ ↦ by
          ext <;> simp only [add_l, add_y, add_m, map_add] <;> abel_nf
        map_smul' := fun c z ↦ by
          ext <;> simp only [smul_l, smul_y, smul_m, map_smul, RingHom.id_apply, smul_add] }
    map_add' := fun x₁ x₂ ↦ by
      ext z <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, add_l, add_y, add_m, map_add,
        LinearMap.add_apply] <;> abel_nf
    map_smul' := fun c x ↦ by
      ext z <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_l, smul_y, smul_m, map_smul,
        LinearMap.smul_apply, RingHom.id_apply, smul_add] }

noncomputable instance : Bracket (TwistedDeformSV lam mu) (TwistedDeformSV lam mu) :=
  ⟨fun x z ↦ svBracketHom lam mu x z⟩

private lemma bracket_def (x z : TwistedDeformSV lam mu) :
    ⁅x, z⁆ = svBracketHom lam mu x z :=
  rfl

@[simp, grind =]
lemma lie_basisL_basisL (n m : ℤ) :
    ⁅basisL lam mu n, basisL lam mu m⁆ = ((m - n : ℤ) : ℂ) • basisL lam mu (n + m) := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom, basisBracket_single_single]

@[simp, grind =]
lemma lie_basisL_basisY (n m : ℤ) :
    ⁅basisL lam mu n, basisY lam mu m⁆ =
      ((m : ℂ) - ((lam + 1) / 2) * n + mu) • basisY lam mu (n + m) := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom, basisBracket_single_single]

@[simp, grind =]
lemma lie_basisY_basisL (n m : ℤ) :
    ⁅basisY lam mu n, basisL lam mu m⁆ =
      -((n : ℂ) - ((lam + 1) / 2) * m + mu) • basisY lam mu (n + m) := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom, basisBracket_single_single]

@[simp, grind =]
lemma lie_basisY_basisY (n m : ℤ) :
    ⁅basisY lam mu n, basisY lam mu m⁆ = ((m - n : ℤ) : ℂ) • basisM lam mu (n + m) := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom, basisBracket_single_single]

@[simp, grind =]
lemma lie_basisL_basisM (n m : ℤ) :
    ⁅basisL lam mu n, basisM lam mu m⁆ =
      ((m : ℂ) - lam * n + 2 * mu) • basisM lam mu (n + m) := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom, basisBracket_single_single]

@[simp, grind =]
lemma lie_basisM_basisL (n m : ℤ) :
    ⁅basisM lam mu n, basisL lam mu m⁆ =
      -((n : ℂ) - lam * m + 2 * mu) • basisM lam mu (n + m) := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom, basisBracket_single_single]

@[simp, grind =]
lemma lie_basisY_basisM (n m : ℤ) :
    ⁅basisY lam mu n, basisM lam mu m⁆ = 0 := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom]

@[simp, grind =]
lemma lie_basisM_basisY (n m : ℤ) :
    ⁅basisM lam mu n, basisY lam mu m⁆ = 0 := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom]

@[simp, grind =]
lemma lie_basisM_basisM (n m : ℤ) :
    ⁅basisM lam mu n, basisM lam mu m⁆ = 0 := by
  rw [bracket_def]
  ext k <;> simp [svBracketHom]

private lemma bracket_add_left (x₁ x₂ z : TwistedDeformSV lam mu) :
    ⁅x₁ + x₂, z⁆ = ⁅x₁, z⁆ + ⁅x₂, z⁆ := by
  simp [bracket_def]

private lemma bracket_add_right (x z₁ z₂ : TwistedDeformSV lam mu) :
    ⁅x, z₁ + z₂⁆ = ⁅x, z₁⁆ + ⁅x, z₂⁆ := by
  simp [bracket_def]

private lemma bracket_smul_left (c : ℂ) (x z : TwistedDeformSV lam mu) :
    ⁅c • x, z⁆ = c • ⁅x, z⁆ := by
  simp [bracket_def]

private lemma bracket_smul_right (c : ℂ) (x z : TwistedDeformSV lam mu) :
    ⁅x, c • z⁆ = c • ⁅x, z⁆ := by
  simp [bracket_def]

private lemma bracket_zero_left (z : TwistedDeformSV lam mu) :
    ⁅(0 : TwistedDeformSV lam mu), z⁆ = 0 := by
  rw [bracket_def]; simp

private lemma bracket_zero_right (x : TwistedDeformSV lam mu) :
    ⁅x, (0 : TwistedDeformSV lam mu)⁆ = 0 := by
  rw [bracket_def]; simp

private lemma bracket_skew_basis (a b : TwistedDeformSV lam mu)
    (ha : (∃ n, a = basisL lam mu n) ∨ (∃ n, a = basisY lam mu n) ∨ (∃ n, a = basisM lam mu n))
    (hb : (∃ m, b = basisL lam mu m) ∨ (∃ m, b = basisY lam mu m) ∨ (∃ m, b = basisM lam mu m)) :
    ⁅a, b⁆ = -⁅b, a⁆ := by
  rcases ha with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    rcases hb with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  all_goals
    simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
      lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
      lie_basisM_basisM, neg_zero]
  · rw [add_comm n m, ← neg_smul]; congr 1; push_cast; ring
  · rw [add_comm n m, neg_smul, neg_neg]
  · rw [add_comm n m, neg_smul, neg_neg]
  · rw [add_comm n m, ← neg_smul]
  · rw [add_comm n m, ← neg_smul]; congr 1; push_cast; ring
  · rw [add_comm n m, ← neg_smul]

private lemma bracket_self_aux (x : TwistedDeformSV lam mu) : ⁅x, x⁆ = 0 := by
  rw [eq_sum_basis x]
  have add_diag : ∀ u v : TwistedDeformSV lam mu, ⁅u, u⁆ = 0 → ⁅v, v⁆ = 0 → ⁅u, v⁆ = -⁅v, u⁆ →
      ⁅u + v, u + v⁆ = 0 := by
    intro u v hu hv hskew
    rw [bracket_add_left, bracket_add_right, bracket_add_right, hu, hv, hskew]
    abel
  have hskew : ∀ u v : TwistedDeformSV lam mu, ⁅u, v⁆ = -⁅v, u⁆ := by
    intro u
    induction u using TwistedDeformSV.induction_on with
    | hzero => intro v; simp [bracket_zero_left, bracket_zero_right]
    | hadd u₁ u₂ ih₁ ih₂ =>
      intro v; simp [bracket_add_left, bracket_add_right, ih₁ v, ih₂ v]; abel
    | hsmul c u₁ ih =>
      intro v; simp [bracket_smul_left, bracket_smul_right, ih v]
    | hL n =>
      intro v
      induction v using TwistedDeformSV.induction_on with
      | hzero => simp [bracket_zero_left, bracket_zero_right]
      | hadd v₁ v₂ ih₁ ih₂ => simp [bracket_add_left, bracket_add_right, ih₁, ih₂]; abel
      | hsmul c v₁ ih => simp [bracket_smul_left, bracket_smul_right, ih]
      | hL m => exact bracket_skew_basis _ _ (Or.inl ⟨n, rfl⟩) (Or.inl ⟨m, rfl⟩)
      | hY m => exact bracket_skew_basis _ _ (Or.inl ⟨n, rfl⟩) (Or.inr (Or.inl ⟨m, rfl⟩))
      | hM m => exact bracket_skew_basis _ _ (Or.inl ⟨n, rfl⟩) (Or.inr (Or.inr ⟨m, rfl⟩))
    | hY n =>
      intro v
      induction v using TwistedDeformSV.induction_on with
      | hzero => simp [bracket_zero_left, bracket_zero_right]
      | hadd v₁ v₂ ih₁ ih₂ => simp [bracket_add_left, bracket_add_right, ih₁, ih₂]; abel
      | hsmul c v₁ ih => simp [bracket_smul_left, bracket_smul_right, ih]
      | hL m => exact bracket_skew_basis _ _ (Or.inr (Or.inl ⟨n, rfl⟩)) (Or.inl ⟨m, rfl⟩)
      | hY m => exact bracket_skew_basis _ _ (Or.inr (Or.inl ⟨n, rfl⟩)) (Or.inr (Or.inl ⟨m, rfl⟩))
      | hM m => exact bracket_skew_basis _ _ (Or.inr (Or.inl ⟨n, rfl⟩)) (Or.inr (Or.inr ⟨m, rfl⟩))
    | hM n =>
      intro v
      induction v using TwistedDeformSV.induction_on with
      | hzero => simp [bracket_zero_left, bracket_zero_right]
      | hadd v₁ v₂ ih₁ ih₂ => simp [bracket_add_left, bracket_add_right, ih₁, ih₂]; abel
      | hsmul c v₁ ih => simp [bracket_smul_left, bracket_smul_right, ih]
      | hL m => exact bracket_skew_basis _ _ (Or.inr (Or.inr ⟨n, rfl⟩)) (Or.inl ⟨m, rfl⟩)
      | hY m => exact bracket_skew_basis _ _ (Or.inr (Or.inr ⟨n, rfl⟩)) (Or.inr (Or.inl ⟨m, rfl⟩))
      | hM m => exact bracket_skew_basis _ _ (Or.inr (Or.inr ⟨n, rfl⟩)) (Or.inr (Or.inr ⟨m, rfl⟩))
  have hsum : ∀ (s : Finset ℤ) (f : ℤ → TwistedDeformSV lam mu),
      (∀ n, ⁅f n, f n⁆ = 0) → ⁅∑ n ∈ s, f n, ∑ n ∈ s, f n⁆ = 0 := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simp [bracket_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_diag _ _ (hf a) ih (hskew _ _)
  refine add_diag _ _ (add_diag _ _ (hsum _ _ fun n ↦ ?_) (hsum _ _ fun n ↦ ?_) (hskew _ _))
    (hsum _ _ fun n ↦ ?_) (hskew _ _)
  · rw [bracket_smul_left, bracket_smul_right, lie_basisL_basisL]; simp
  · rw [bracket_smul_left, bracket_smul_right, lie_basisY_basisY]; simp
  · rw [bracket_smul_left, bracket_smul_right, lie_basisM_basisM]; simp

private lemma bracket_leibniz_basis (a b c : TwistedDeformSV lam mu)
    (ha : (∃ n, a = basisL lam mu n) ∨ (∃ n, a = basisY lam mu n) ∨ (∃ n, a = basisM lam mu n))
    (hb : (∃ m, b = basisL lam mu m) ∨ (∃ m, b = basisY lam mu m) ∨ (∃ m, b = basisM lam mu m))
    (hc : (∃ k, c = basisL lam mu k) ∨ (∃ k, c = basisY lam mu k) ∨ (∃ k, c = basisM lam mu k)) :
    ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ := by
  rcases ha with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    rcases hb with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  all_goals
    simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
      lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
      lie_basisM_basisM, bracket_smul_left, bracket_smul_right, bracket_zero_left,
      bracket_zero_right, smul_zero, add_zero]
  all_goals
    simp only [smul_smul]
    rw [show n + (m + k) = n + m + k by omega, show m + (n + k) = n + m + k by omega,
      ← add_smul]
    congr 1
    push_cast
    ring

private lemma bracket_leibniz_of_basis_two (a b : TwistedDeformSV lam mu)
    (ha : (∃ n, a = basisL lam mu n) ∨ (∃ n, a = basisY lam mu n) ∨ (∃ n, a = basisM lam mu n))
    (hb : (∃ m, b = basisL lam mu m) ∨ (∃ m, b = basisY lam mu m) ∨ (∃ m, b = basisM lam mu m))
    (w : TwistedDeformSV lam mu) :
    ⁅a, ⁅b, w⁆⁆ = ⁅⁅a, b⁆, w⁆ + ⁅b, ⁅a, w⁆⁆ := by
  induction w using TwistedDeformSV.induction_on with
  | hzero => simp [bracket_zero_right]
  | hadd w₁ w₂ ih₁ ih₂ => simp [bracket_add_right, ih₁, ih₂]; abel
  | hsmul c w₁ ih => simp [bracket_smul_right, ih, smul_add]
  | hL k => exact bracket_leibniz_basis _ _ _ ha hb (Or.inl ⟨k, rfl⟩)
  | hY k => exact bracket_leibniz_basis _ _ _ ha hb (Or.inr (Or.inl ⟨k, rfl⟩))
  | hM k => exact bracket_leibniz_basis _ _ _ ha hb (Or.inr (Or.inr ⟨k, rfl⟩))

private lemma bracket_leibniz_of_basis_one (a z w : TwistedDeformSV lam mu)
    (ha : (∃ n, a = basisL lam mu n) ∨ (∃ n, a = basisY lam mu n) ∨ (∃ n, a = basisM lam mu n)) :
    ⁅a, ⁅z, w⁆⁆ = ⁅⁅a, z⁆, w⁆ + ⁅z, ⁅a, w⁆⁆ := by
  induction z using TwistedDeformSV.induction_on with
  | hzero => simp [bracket_zero_left, bracket_zero_right]
  | hadd z₁ z₂ ih₁ ih₂ => simp [bracket_add_left, bracket_add_right, ih₁, ih₂]; abel
  | hsmul c z₁ ih => simp [bracket_smul_left, bracket_smul_right, ih, smul_add]
  | hL m => exact bracket_leibniz_of_basis_two a _ ha (Or.inl ⟨m, rfl⟩) w
  | hY m => exact bracket_leibniz_of_basis_two a _ ha (Or.inr (Or.inl ⟨m, rfl⟩)) w
  | hM m => exact bracket_leibniz_of_basis_two a _ ha (Or.inr (Or.inr ⟨m, rfl⟩)) w

private lemma bracket_leibniz_aux (x z w : TwistedDeformSV lam mu) :
    ⁅x, ⁅z, w⁆⁆ = ⁅⁅x, z⁆, w⁆ + ⁅z, ⁅x, w⁆⁆ := by
  induction x using TwistedDeformSV.induction_on with
  | hzero => simp [bracket_zero_left, bracket_zero_right]
  | hadd x₁ x₂ ih₁ ih₂ =>
    simp only [bracket_add_left, bracket_add_right, ih₁, ih₂]
    abel
  | hsmul c x₁ ih =>
    simp only [bracket_smul_left, bracket_smul_right, ih, smul_add]
  | hL n => exact bracket_leibniz_of_basis_one _ z w (Or.inl ⟨n, rfl⟩)
  | hY n => exact bracket_leibniz_of_basis_one _ z w (Or.inr (Or.inl ⟨n, rfl⟩))
  | hM n => exact bracket_leibniz_of_basis_one _ z w (Or.inr (Or.inr ⟨n, rfl⟩))

noncomputable instance : LieRing (TwistedDeformSV lam mu) where
  add_lie := by exact bracket_add_left
  lie_add := by exact bracket_add_right
  lie_self := by exact bracket_self_aux
  leibniz_lie := by exact bracket_leibniz_aux

noncomputable instance : LieAlgebra ℂ (TwistedDeformSV lam mu) where
  lie_smul := by exact bracket_smul_right

/-- Exact `l`-coordinate formula for the Lie bracket of arbitrary elements of
`TwistedDeformSV lam mu`. -/
lemma lie_l_apply (x z : TwistedDeformSV lam mu) (k : ℤ) :
    ⁅x, z⁆.l k =
      x.l.sum fun i a ↦ z.l.sum fun j b ↦ if i + j = k then a * b * (j - i : ℤ) else 0 := by
  rw [bracket_def]
  simp [svBracketHom, basisBracket_apply_coeff]

lemma lie_y_apply (x z : TwistedDeformSV lam mu) (k : ℤ) :
    ⁅x, z⁆.y k =
      (x.l.sum fun i a ↦ z.y.sum fun j b ↦
        if i + j = k then a * b * ((j : ℂ) - ((lam + 1) / 2) * i + mu) else 0) +
      (x.y.sum fun i a ↦ z.l.sum fun j b ↦
        if i + j = k then a * b * (-((i : ℂ) - ((lam + 1) / 2) * j + mu)) else 0) := by
  rw [bracket_def]
  simp [svBracketHom, basisBracket_apply_coeff]

lemma lie_m_apply (x z : TwistedDeformSV lam mu) (k : ℤ) :
    ⁅x, z⁆.m k =
      (x.l.sum fun i a ↦ z.m.sum fun j b ↦
        if i + j = k then a * b * ((j : ℂ) - lam * i + 2 * mu) else 0) +
      (x.m.sum fun i a ↦ z.l.sum fun j b ↦
        if i + j = k then a * b * (-((i : ℂ) - lam * j + 2 * mu)) else 0) +
      (x.y.sum fun i a ↦ z.y.sum fun j b ↦
        if i + j = k then a * b * (j - i : ℤ) else 0) := by
  rw [bracket_def]
  simp [svBracketHom, basisBracket_apply_coeff]

@[simp]
lemma lie_basisL_zero_l_coeff (x : TwistedDeformSV lam mu) (k : ℤ) :
    ⁅basisL lam mu 0, x⁆.l k = (k : ℂ) * x.l k := by
  rw [lie_l_apply]
  simp only [basisL_l]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, zero_add, sub_zero, Finsupp.sum]
  by_cases hk : k ∈ x.l.support
  · rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd hk h
  · rw [notMem_support_iff.mp hk, mul_zero, Finset.sum_eq_zero]
    intro j hj
    split_ifs with h
    · subst h; exact absurd hj hk
    · rfl

@[simp]
lemma lie_basisL_zero_y_coeff (x : TwistedDeformSV lam mu) (k : ℤ) :
    ⁅basisL lam mu 0, x⁆.y k = ((k : ℂ) + mu) * x.y k := by
  rw [lie_y_apply]
  simp only [basisL_l, basisL_y, Finsupp.sum_zero_index, add_zero]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, zero_add, Int.cast_zero, mul_zero, sub_zero, Finsupp.sum]
  by_cases hk : k ∈ x.y.support
  · rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd hk h
  · rw [notMem_support_iff.mp hk, mul_zero, Finset.sum_eq_zero]
    intro j hj
    split_ifs with h
    · subst h; exact absurd hj hk
    · rfl

@[simp]
lemma lie_basisL_zero_m_coeff (x : TwistedDeformSV lam mu) (k : ℤ) :
    ⁅basisL lam mu 0, x⁆.m k = ((k : ℂ) + 2 * mu) * x.m k := by
  rw [lie_m_apply]
  simp only [basisL_l, basisL_y, basisL_m, Finsupp.sum_zero_index, add_zero]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, zero_add, Int.cast_zero, mul_zero, sub_zero, Finsupp.sum]
  by_cases hk : k ∈ x.m.support
  · rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd hk h
  · rw [notMem_support_iff.mp hk, mul_zero, Finset.sum_eq_zero]
    intro j hj
    split_ifs with h
    · subst h; exact absurd hj hk
    · rfl

/-- Extensionality on `TwistedDeformSV lam mu` for `ℂ`-linear maps via `{L_n, Y_n, M_n}`. -/
lemma linearMap_ext {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : TwistedDeformSV lam mu →ₗ[ℂ] E}
    (hL : ∀ n, f (basisL lam mu n) = g (basisL lam mu n))
    (hY : ∀ n, f (basisY lam mu n) = g (basisY lam mu n))
    (hM : ∀ n, f (basisM lam mu n) = g (basisM lam mu n)) : f = g := by
  ext x
  induction x using TwistedDeformSV.induction_on with
  | hzero => simp
  | hadd x z hx hz => simp [map_add, hx, hz]
  | hsmul c x hx => simp [map_smul, hx]
  | hL n => exact hL n
  | hY n => exact hY n
  | hM n => exact hM n

/-- Extensionality on `TwistedDeformSV lam mu` for Lie homomorphisms via `{L_n, Y_n, M_n}`. -/
lemma lieHom_ext {L' : Type*} [LieRing L'] [LieAlgebra ℂ L']
    {f g : TwistedDeformSV lam mu →ₗ⁅ℂ⁆ L'}
    (hL : ∀ n, f (basisL lam mu n) = g (basisL lam mu n))
    (hY : ∀ n, f (basisY lam mu n) = g (basisY lam mu n))
    (hM : ∀ n, f (basisM lam mu n) = g (basisM lam mu n)) : f = g :=
  LieHom.ext (LinearMap.congr_fun (linearMap_ext hL hY hM))

/-- Extensionality on `TwistedDeformSV lam mu` for Lie equivalences via `{L_n, Y_n, M_n}`. -/
lemma lieEquiv_ext {L' : Type*} [LieRing L'] [LieAlgebra ℂ L']
    {f g : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ L'}
    (hL : ∀ n, f (basisL lam mu n) = g (basisL lam mu n))
    (hY : ∀ n, f (basisY lam mu n) = g (basisY lam mu n))
    (hM : ∀ n, f (basisM lam mu n) = g (basisM lam mu n)) : f = g :=
  LieEquiv.ext (LinearMap.congr_fun
    (linearMap_ext (f := f.toLinearEquiv.toLinearMap)
      (g := g.toLinearEquiv.toLinearMap) hL hY hM))

end LinearStructure

/-! ### 4. `ℤ`-grading of `TwistedDeformSV lam mu` -/

section Grading

variable (lam mu : ℂ)

/-- Homogeneous degree-`n` subspace `ℂ L_n ⊕ ℂ Y_n ⊕ ℂ M_n` of `TwistedDeformSV lam mu`. -/
@[expose] def gradeSubmodule (n : ℤ) : Submodule ℂ (TwistedDeformSV lam mu) where
  carrier := {x | (∀ k, k ≠ n → x.l k = 0) ∧ (∀ k, k ≠ n → x.y k = 0) ∧ (∀ k, k ≠ n → x.m k = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' := fun {a b} ha hb ↦
    ⟨fun k hk ↦ by simp [ha.1 k hk, hb.1 k hk],
     fun k hk ↦ by simp [ha.2.1 k hk, hb.2.1 k hk],
     fun k hk ↦ by simp [ha.2.2 k hk, hb.2.2 k hk]⟩
  smul_mem' := fun c {a} ha ↦
    ⟨fun k hk ↦ by simp [ha.1 k hk],
     fun k hk ↦ by simp [ha.2.1 k hk],
     fun k hk ↦ by simp [ha.2.2 k hk]⟩

variable {lam mu}

@[simp, grind =]
lemma mem_gradeSubmodule_iff {n : ℤ} {x : TwistedDeformSV lam mu} :
    x ∈ gradeSubmodule lam mu n ↔
      (∀ k, k ≠ n → x.l k = 0) ∧ (∀ k, k ≠ n → x.y k = 0) ∧ (∀ k, k ≠ n → x.m k = 0) :=
  Iff.rfl

lemma basisL_mem_gradeSubmodule (n : ℤ) : basisL lam mu n ∈ gradeSubmodule lam mu n := by
  refine ⟨fun k hk ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp [hk.symm]

lemma basisY_mem_gradeSubmodule (n : ℤ) : basisY lam mu n ∈ gradeSubmodule lam mu n := by
  refine ⟨fun _ _ ↦ rfl, fun k hk ↦ ?_, fun _ _ ↦ rfl⟩
  simp [hk.symm]

lemma basisM_mem_gradeSubmodule (n : ℤ) : basisM lam mu n ∈ gradeSubmodule lam mu n := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k hk ↦ ?_⟩
  simp [hk.symm]

lemma mem_gradeSubmodule_eq_combination {n : ℤ} {x : TwistedDeformSV lam mu}
    (hx : x ∈ gradeSubmodule lam mu n) :
    x = x.l n • basisL lam mu n + x.y n • basisY lam mu n + x.m n • basisM lam mu n := by
  ext k
  · by_cases hk : k = n <;> simp [hk, hx.1 k]
  · by_cases hk : k = n <;> simp [hk, hx.2.1 k]
  · by_cases hk : k = n <;> simp [hk, hx.2.2 k]

/-- Homogeneous projection of `x` onto degree `n`. -/
noncomputable def gradeProj (n : ℤ) : TwistedDeformSV lam mu →ₗ[ℂ] gradeSubmodule lam mu n where
  toFun x :=
    ⟨⟨single n (x.l n), single n (x.y n), single n (x.m n)⟩,
      ⟨fun k hk ↦ single_eq_of_ne hk,
       fun k hk ↦ single_eq_of_ne hk,
       fun k hk ↦ single_eq_of_ne hk⟩⟩
  map_add' x z := by ext <;> simp [single_add]
  map_smul' c x := by ext <;> simp

@[simp, grind =]
lemma gradeProj_apply_val (n : ℤ) (x : TwistedDeformSV lam mu) :
    (gradeProj (lam := lam) (mu := mu) n x : TwistedDeformSV lam mu) =
      x.l n • basisL lam mu n + x.y n • basisY lam mu n + x.m n • basisM lam mu n := by
  ext k
  · simp [gradeProj]
  · simp [gradeProj]
  · simp [gradeProj]

lemma gradeProj_eq_zero_of_notMem {n : ℤ} {x : TwistedDeformSV lam mu}
    (hl : n ∉ x.l.support) (hy : n ∉ x.y.support) (hm : n ∉ x.m.support) :
    gradeProj (lam := lam) (mu := mu) n x = 0 := by
  ext k
  · simp [gradeProj, notMem_support_iff.mp hl]
  · simp [gradeProj, notMem_support_iff.mp hy]
  · simp [gradeProj, notMem_support_iff.mp hm]

/-- Direct-sum decomposition map for the `ℤ`-grading of `TwistedDeformSV lam mu`. -/
noncomputable def gradeDecompose (lam mu : ℂ) :
    TwistedDeformSV lam mu →ₗ[ℂ] DirectSum ℤ (fun n ↦ gradeSubmodule lam mu n) where
  toFun x :=
    ∑ n ∈ (x.l.support ∪ x.y.support ∪ x.m.support),
      DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n (gradeProj n x)
  map_add' x z := by
    classical
    let s := (x.l.support ∪ x.y.support ∪ x.m.support) ∪
      (z.l.support ∪ z.y.support ∪ z.m.support) ∪
      ((x + z).l.support ∪ (x + z).y.support ∪ (x + z).m.support)
    have expand : ∀ u : TwistedDeformSV lam mu, ∀ t : Finset ℤ,
        (u.l.support ∪ u.y.support ∪ u.m.support) ⊆ t →
        (∑ n ∈ u.l.support ∪ u.y.support ∪ u.m.support,
          DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n (gradeProj n u)) =
        ∑ n ∈ t, DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n (gradeProj n u) := by
      intro u t ht
      refine Finset.sum_subset ht ?_
      intro n _ hn
      simp only [Finset.mem_union, not_or] at hn
      rw [gradeProj_eq_zero_of_notMem hn.1.1 hn.1.2 hn.2, map_zero]
    rw [expand (x + z) s Finset.subset_union_right,
      expand x s (Finset.subset_union_left.trans Finset.subset_union_left),
      expand z s (Finset.subset_union_right.trans Finset.subset_union_left),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by
      rw [map_add, (DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n).map_add]
  map_smul' c x := by
    classical
    by_cases hc : c = 0
    · subst hc; simp [zero_smul]
    · let s := x.l.support ∪ x.y.support ∪ x.m.support
      have hs : (c • x).l.support ∪ (c • x).y.support ∪ (c • x).m.support = s := by
        ext k; simp [s, mem_support_iff, hc]
      change (∑ n ∈ (c • x).l.support ∪ (c • x).y.support ∪ (c • x).m.support,
        DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n (gradeProj n (c • x))) =
        c • ∑ n ∈ s, DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n (gradeProj n x)
      rw [hs, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul]
      exact DirectSum.of_smul ℂ (M := fun n ↦ gradeSubmodule lam mu n) n c (gradeProj n x)

/-- Direct-sum decomposition of `TwistedDeformSV lam mu` into `gradeSubmodule lam mu`. -/
noncomputable instance instDirectSumDecomposition :
    DirectSum.Decomposition (gradeSubmodule lam mu) :=
  DirectSum.Decomposition.ofLinearMap (gradeSubmodule lam mu) (gradeDecompose lam mu)
    (LinearMap.ext fun x ↦ by
      classical
      change (DirectSum.coeLinearMap (gradeSubmodule lam mu)) (gradeDecompose lam mu x) = x
      simp only [gradeDecompose, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        DirectSum.coeLinearMap_of, gradeProj_apply_val]
      let s := x.l.support ∪ x.y.support ∪ x.m.support
      have expand : ∀ (f : ℤ →₀ ℂ) (v : ℤ → TwistedDeformSV lam mu),
          f.support ⊆ s →
          (∑ n ∈ s, f n • v n) = ∑ n ∈ f.support, f n • v n := by
        intro f v hsub
        refine (Finset.sum_subset hsub ?_).symm
        intro n _ hn
        rw [notMem_support_iff.mp hn, zero_smul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      conv_rhs => rw [eq_sum_basis x]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact expand x.l (basisL lam mu)
          (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact expand x.y (basisY lam mu)
          (Finset.subset_union_right.trans Finset.subset_union_left)
      · exact expand x.m (basisM lam mu) Finset.subset_union_right)
    (LinearMap.ext fun y ↦ by
      classical
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i yi =>
        obtain ⟨xi, hxi⟩ := yi
        change gradeDecompose lam mu ((DirectSum.coeLinearMap (gradeSubmodule lam mu))
          (DirectSum.of (fun n ↦ gradeSubmodule lam mu n) i ⟨xi, hxi⟩)) =
          DirectSum.of (fun n ↦ gradeSubmodule lam mu n) i ⟨xi, hxi⟩
        simp only [DirectSum.coeLinearMap_of, gradeDecompose,
          LinearMap.coe_mk, AddHom.coe_mk]
        let s := xi.l.support ∪ xi.y.support ∪ xi.m.support
        have hsub : s ⊆ {i} := by
          intro k hk
          simp only [s, Finset.mem_union, mem_support_iff] at hk
          by_contra hki
          simp only [Finset.mem_singleton] at hki
          rcases hk with (hl | hy) | hm
          · exact hl (hxi.1 k hki)
          · exact hy (hxi.2.1 k hki)
          · exact hm (hxi.2.2 k hki)
        have hsum : (∑ n ∈ s, DirectSum.of (fun n ↦ gradeSubmodule lam mu n) n (gradeProj n xi)) =
            DirectSum.of (fun n ↦ gradeSubmodule lam mu n) i (gradeProj i xi) := by
          by_cases hi : i ∈ s
          · exact Finset.sum_eq_single i
              (fun n hns _ ↦ absurd (hsub hns)
                (Finset.notMem_singleton.mpr (by intro h; contradiction)))
              (fun hni ↦ absurd hi hni)
          · have hempty : s = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ by
              have := hsub hk; rw [Finset.mem_singleton] at this; subst this; exact hi hk
            rw [hempty, Finset.sum_empty]
            simp only [s, Finset.mem_union, not_or] at hi
            rw [gradeProj_eq_zero_of_notMem hi.1.1 hi.1.2 hi.2, map_zero]
        rw [hsum]
        congr 1
        apply Subtype.ext
        rw [gradeProj_apply_val]
        exact (mem_gradeSubmodule_eq_combination hxi).symm
      | add a b ha hb => simp only [LinearMap.comp_apply, map_add] at ha hb ⊢; rw [ha, hb])

/-- `ℤ`-graded Lie algebra structure on `TwistedDeformSV lam mu` via `gradeSubmodule lam mu`. -/
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (gradeSubmodule lam mu) where
  bracket_mem := by
    intro i j gi hj hgi hhj
    rw [mem_gradeSubmodule_eq_combination hgi, mem_gradeSubmodule_eq_combination hhj]
    rw [mem_gradeSubmodule_iff]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
      lie_basisY_basisL, lie_basisY_basisY, lie_basisL_basisM, lie_basisM_basisL,
      lie_basisY_basisM, lie_basisM_basisY, lie_basisM_basisM, smul_zero, add_zero]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;>
      · rw [vadd_eq_add] at hk
        simp [show i + j ≠ k from hk.symm]

end Grading

end TwistedDeformSV

end Papers.arxiv_1005_5506
