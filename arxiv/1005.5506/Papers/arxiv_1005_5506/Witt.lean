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

public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import «Papers».arxiv_1005_5506.Algebra

/-!
# Witt Subalgebra, Solvable Radical, and Ideal Uniqueness Counterexample

This module develops the centerless Virasoro (Witt) algebra `WittAlg`, its automorphism group, and
the distinguished subalgebras and ideals of `TwistedDeformSV lam mu`:

* `WittAlg`, its simplicity (`WittAlg.eq_top_of_ideal_ne_bot`), non-solvability
  (`WittAlg.not_isSolvable`), and full automorphism classification
  (`WittAlg.lieEquiv_classification`).
* The Witt subalgebra `wittSubalgebra`
  ($\mathcal{L} = \bigoplus_{n \in \mathbb{Z}} \mathbb{C} L_n$), the solvable ideal `idealI`
  ($\mathcal{I} = \mathcal{Y} \oplus \mathcal{M}$), and its center `idealM` ($\mathcal{M}$).
* Characterization of `idealI` as the unique maximal solvable ideal (`idealI_eq_radical_solvable`)
  and invariance of `idealI` and `idealM` under all Lie automorphisms (`lieEquiv_preserves_idealI`,
  `lieEquiv_preserves_idealM`).
* Concrete counterexample `idealI_not_unique_maximal_at_negThree_zero` proving that `idealI` is not
  the unique maximal ideal of `TwistedDeformSV (-3) 0`.

## Main declarations

* `Papers.arxiv_1005_5506.WittAlg`, `WittAlg.basis`, `WittAlg.lieEquiv_classification`
* `Papers.arxiv_1005_5506.TwistedDeformSV.wittSubalgebra`, `idealI`, `idealM`
* `Papers.arxiv_1005_5506.TwistedDeformSV.idealI_eq_radical_solvable`
* `Papers.arxiv_1005_5506.TwistedDeformSV.idealI_not_unique_maximal_at_negThree_zero`
* `Papers.arxiv_1005_5506.TwistedDeformSV.lieEquiv_preserves_idealI`
* `Papers.arxiv_1005_5506.TwistedDeformSV.lieEquiv_preserves_idealM`

## Source correspondence

* Section 1 (`arXiv:1005.5506v2`, `main.tex`, lines 89–93): $\mathcal{L}$, $\mathcal{I}$,
  $\mathcal{M}$, and structural properties of `idealI` and `idealM`.
* Auxiliary $\mathrm{Aut}(\mathcal{L})$ classification used in Section 3.

## Formalization notes

* **Formalization note 1**: Section 1 asserts that $\mathcal{I} = \mathcal{Y} \oplus \mathcal{M}$
  is the unique maximal ideal of $\mathscr{L}$. This fails for $(\lambda, \mu) = (-3, 0)$
  (admissible under `ValidParams`), where $[\mathscr{L}, \mathscr{L}]$ is a distinct
  codimension-$1$ maximal ideal missing $Y_0$; `idealI` is instead the unique maximal solvable
  ideal, which still yields invariance under $\mathrm{Aut}(\mathscr{L})$.
-/

public section

namespace Papers.arxiv_1005_5506

open scoped BigOperators
open Finsupp

/-! ### 1. Centerless Virasoro (Witt) Lie algebra and its automorphisms -/

/-- The centerless Virasoro (Witt) Lie algebra
$\mathcal{L} = \bigoplus_{n \in \mathbb{Z}} \mathbb{C} L_n$
with bracket $[L_n, L_m] = (m - n) L_{n+m}$. -/
@[ext]
structure WittAlg where
  /-- Coefficient vector in `ℤ →₀ ℂ`. -/
  coeffs : ℤ →₀ ℂ

namespace WittAlg

instance : Zero WittAlg := ⟨⟨0⟩⟩
instance : Inhabited WittAlg := ⟨0⟩
noncomputable instance : Add WittAlg := ⟨fun x y ↦ ⟨x.coeffs + y.coeffs⟩⟩
noncomputable instance : Neg WittAlg := ⟨fun x ↦ ⟨-x.coeffs⟩⟩
noncomputable instance : Sub WittAlg := ⟨fun x y ↦ ⟨x.coeffs - y.coeffs⟩⟩
noncomputable instance : SMul ℕ WittAlg := ⟨fun n x ↦ ⟨n • x.coeffs⟩⟩
noncomputable instance : SMul ℤ WittAlg := ⟨fun n x ↦ ⟨n • x.coeffs⟩⟩
noncomputable instance : SMul ℂ WittAlg := ⟨fun c x ↦ ⟨c • x.coeffs⟩⟩

@[simp, grind =] lemma zero_coeffs : (0 : WittAlg).coeffs = 0 := rfl
@[simp, grind =] lemma add_coeffs (x y : WittAlg) : (x + y).coeffs = x.coeffs + y.coeffs := rfl
@[simp, grind =] lemma neg_coeffs (x : WittAlg) : (-x).coeffs = -x.coeffs := rfl
@[simp, grind =] lemma sub_coeffs (x y : WittAlg) : (x - y).coeffs = x.coeffs - y.coeffs := rfl
@[simp, grind =] lemma nsmul_coeffs (n : ℕ) (x : WittAlg) : (n • x).coeffs = n • x.coeffs := rfl
@[simp, grind =] lemma zsmul_coeffs (n : ℤ) (x : WittAlg) : (n • x).coeffs = n • x.coeffs := rfl
@[simp, grind =] lemma smul_coeffs (c : ℂ) (x : WittAlg) : (c • x).coeffs = c • x.coeffs := rfl

noncomputable instance : AddCommGroup WittAlg where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [succ_nsmul]
  zsmul n x := n • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul, one_smul]
  zsmul_neg' n x := by ext; simp [add_smul, one_smul]
  neg_add_cancel a := by ext; simp
  add_comm a b := by ext; simp [add_comm]
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]

noncomputable instance : Module ℂ WittAlg where
  one_smul x := by ext; simp
  mul_smul c₁ c₂ x := by ext; simp [mul_smul]
  smul_zero c := by ext; simp
  smul_add c x y := by ext; simp [smul_add]
  add_smul c₁ c₂ x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

/-- Standard basis element `L_n` of `WittAlg`. -/
@[expose] noncomputable def basis (n : ℤ) : WittAlg := ⟨single n 1⟩

@[simp, grind =] lemma basis_coeffs (n : ℤ) : (basis n).coeffs = single n 1 := rfl

lemma basis_ne_zero (n : ℤ) : basis n ≠ 0 := by
  intro h; have := congr_arg WittAlg.coeffs h; simp at this

/-- Bilinear Lie-bracket homomorphism for `WittAlg`. -/
noncomputable def wittBracketHom : WittAlg →ₗ[ℂ] WittAlg →ₗ[ℂ] WittAlg where
  toFun x :=
    { toFun := fun y ↦
        ⟨TwistedDeformSV.basisBracket (fun i j ↦ (j - i : ℤ)) x.coeffs y.coeffs⟩
      map_add' := fun y₁ y₂ ↦ by ext; simp [add_coeffs, map_add]
      map_smul' := fun c y ↦ by ext; simp [smul_coeffs, map_smul] }
  map_add' x₁ x₂ := by ext y; simp [add_coeffs, map_add]
  map_smul' c x := by ext y; simp [smul_coeffs, map_smul]

noncomputable instance : Bracket WittAlg WittAlg := ⟨fun x y ↦ wittBracketHom x y⟩

@[simp, grind =]
lemma lie_basis (n m : ℤ) : ⁅basis n, basis m⁆ = ((m - n : ℤ) : ℂ) • basis (n + m) := by
  change wittBracketHom (basis n) (basis m) = _
  ext k
  simp [wittBracketHom, TwistedDeformSV.basisBracket_single_single]

private noncomputable def toTD0 (x : WittAlg) : TwistedDeformSV 0 0 := ⟨x.coeffs, 0, 0⟩

private lemma toTD0_injective : Function.Injective toTD0 := by
  intro x y h
  ext k
  exact congr_arg (fun z : TwistedDeformSV 0 0 ↦ z.l k) h

private lemma toTD0_add (x y : WittAlg) : toTD0 (x + y) = toTD0 x + toTD0 y := by
  ext k <;> simp [toTD0]

private lemma toTD0_smul (c : ℂ) (x : WittAlg) : toTD0 (c • x) = c • toTD0 x := by
  ext k <;> simp [toTD0]

private lemma toTD0_bracket (x y : WittAlg) : toTD0 ⁅x, y⁆ = ⁅toTD0 x, toTD0 y⁆ := by
  change (⟨(wittBracketHom x y).coeffs, 0, 0⟩ : TwistedDeformSV 0 0) =
    ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV 0 0), (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV 0 0)⁆
  ext k
  · change (TwistedDeformSV.basisBracket _ x.coeffs y.coeffs) k =
      ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV 0 0), (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV 0 0)⁆.l k
    rw [TwistedDeformSV.lie_l_apply, TwistedDeformSV.basisBracket_apply_coeff]
  · change 0 = ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV 0 0),
      (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV 0 0)⁆.y k
    rw [TwistedDeformSV.lie_y_apply]; simp
  · change 0 = ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV 0 0),
      (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV 0 0)⁆.m k
    rw [TwistedDeformSV.lie_m_apply]; simp

noncomputable instance : LieRing WittAlg where
  add_lie x₁ x₂ y := by
    apply toTD0_injective
    simp only [toTD0_add, toTD0_bracket]
    exact add_lie _ _ _
  lie_add x y₁ y₂ := by
    apply toTD0_injective
    simp only [toTD0_add, toTD0_bracket]
    exact lie_add _ _ _
  lie_self x := by
    apply toTD0_injective
    change toTD0 ⁅x, x⁆ = toTD0 0
    rw [toTD0_bracket, lie_self]; rfl
  leibniz_lie x y z := by
    apply toTD0_injective
    simp only [toTD0_add, toTD0_bracket]
    exact leibniz_lie _ _ _

noncomputable instance : LieAlgebra ℂ WittAlg where
  lie_smul c x y := by
    apply toTD0_injective
    simp only [toTD0_smul, toTD0_bracket]
    exact lie_smul _ _ _

/-- Canonical Lie embedding of `WittAlg` into `TwistedDeformSV lam mu` as the `L`-summand. -/
noncomputable def toTwistedDeformSV (lam mu : ℂ) : WittAlg →ₗ⁅ℂ⁆ TwistedDeformSV lam mu where
  toFun x := ⟨x.coeffs, 0, 0⟩
  map_add' x y := by ext k <;> simp
  map_smul' c x := by ext k <;> simp
  map_lie' {x y} := by
    ext k
    · change ⁅x, y⁆.coeffs k =
        ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV lam mu),
          (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV lam mu)⁆.l k
      rw [TwistedDeformSV.lie_l_apply, ← TwistedDeformSV.basisBracket_apply_coeff]
      rfl
    · change 0 = ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV lam mu),
        (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV lam mu)⁆.y k
      rw [TwistedDeformSV.lie_y_apply]; simp
    · change 0 = ⁅(⟨x.coeffs, 0, 0⟩ : TwistedDeformSV lam mu),
        (⟨y.coeffs, 0, 0⟩ : TwistedDeformSV lam mu)⁆.m k
      rw [TwistedDeformSV.lie_m_apply]; simp

@[simp, grind =]
lemma toTwistedDeformSV_basis (lam mu : ℂ) (n : ℤ) :
    toTwistedDeformSV lam mu (basis n) = TwistedDeformSV.basisL lam mu n := by
  ext k <;> rfl

lemma toTwistedDeformSV_injective (lam mu : ℂ) :
    Function.Injective (toTwistedDeformSV lam mu) := by
  intro x y h
  ext k
  have h' := congr_arg (fun z : TwistedDeformSV lam mu ↦ z.l k) h
  exact h'

private lemma finset_sum_coeffs (t : Finset ℤ) (f : ℤ → WittAlg) (k : ℤ) :
    (∑ n ∈ t, f n).coeffs k = ∑ n ∈ t, (f n).coeffs k := by
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

lemma eq_sum_basis (x : WittAlg) :
    x = ∑ n ∈ x.coeffs.support, x.coeffs n • basis n := by
  ext k
  simp only [finset_sum_coeffs, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    basis_coeffs]
  by_cases hk : k ∈ x.coeffs.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hnk; rw [single_eq_of_ne hnk.symm, mul_zero]
    · intro h; exact absurd hk h
  · rw [notMem_support_iff.mp hk, Finset.sum_eq_zero]
    intro n hn
    have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
    rw [single_eq_of_ne hkn, mul_zero]

@[simp]
lemma lie_basis_zero_coeff (x : WittAlg) (k : ℤ) :
    ⁅basis 0, x⁆.coeffs k = (k : ℂ) * x.coeffs k := by
  have h := congr_arg (fun z : TwistedDeformSV 0 0 ↦ z.l k)
    ((toTwistedDeformSV 0 0).map_lie (basis 0) x)
  have hl : (toTwistedDeformSV 0 0 ⁅basis 0, x⁆).l k = ⁅basis 0, x⁆.coeffs k := rfl
  have hr : ⁅toTwistedDeformSV 0 0 (basis 0), toTwistedDeformSV 0 0 x⁆.l k =
      (k : ℂ) * x.coeffs k := by
    rw [toTwistedDeformSV_basis, TwistedDeformSV.lie_basisL_zero_l_coeff]
    rfl
  exact hl.symm.trans (h.trans hr)

/-- Every `ad (basis 0)` eigenspace of `WittAlg` is `1`-dimensional; if `u` commutes with
`basis 0`, it is a scalar multiple of `basis 0`. -/
lemma eq_smul_basis_zero_of_lie_zero {u : WittAlg} (h : ⁅basis 0, u⁆ = 0) :
    u = u.coeffs 0 • basis 0 := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · have hcoeff := congr_arg (fun z : WittAlg ↦ z.coeffs k) h
    simp only [lie_basis_zero_coeff, zero_coeffs, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hu : u.coeffs k = 0 := (mul_eq_zero.mp hcoeff).resolve_left hk'
    simp [hu, hk]

/-- Any nonzero Lie ideal of `WittAlg` equals `⊤`. -/
theorem eq_top_of_ideal_ne_bot (I : LieIdeal ℂ WittAlg) (hI : I ≠ ⊥) : I = ⊤ := by
  classical
  have hex : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    exact h x hx
  let P : ℕ → Prop := fun n ↦ ∃ x ∈ I, x ≠ 0 ∧ x.coeffs.support.card = n
  have hP : ∃ n, P n := by
    obtain ⟨x, hxI, hx0⟩ := hex
    exact ⟨x.coeffs.support.card, x, hxI, hx0, rfl⟩
  let n₀ := Nat.find hP
  obtain ⟨x, hxI, hx0, hcard⟩ := Nat.find_spec hP
  have hn₀_pos : 0 < n₀ := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    dsimp only [n₀] at h0
    rw [h0, Finset.card_eq_zero, Finsupp.support_eq_empty] at hcard
    exact hx0 (by ext k; simp [hcard])
  have hne : x.coeffs.support.Nonempty := Finset.card_pos.mp (hcard ▸ hn₀_pos)
  obtain ⟨k₀, hk₀⟩ := hne
  have hx_single : x = x.coeffs k₀ • basis k₀ := by
    by_contra hne_single
    let y := ⁅basis 0, x⁆ - (k₀ : ℂ) • x
    have hyI : y ∈ I := I.sub_mem (I.lie_mem hxI) (I.smul_mem _ hxI)
    have hy_coeff : ∀ k, y.coeffs k = ((k : ℂ) - k₀) * x.coeffs k := by
      intro k
      simp only [y, sub_coeffs, Finsupp.coe_sub, Pi.sub_apply, lie_basis_zero_coeff,
        smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hy_sub : y.coeffs.support ⊆ x.coeffs.support.erase k₀ := by
      intro k hk
      rw [Finsupp.mem_support_iff, hy_coeff] at hk
      have hkne : k ≠ k₀ := by
        intro heq; subst heq; simp at hk
      exact Finset.mem_erase.mpr ⟨hkne, Finsupp.mem_support_iff.mpr fun h0 ↦ hk (by simp [h0])⟩
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      apply hne_single
      ext k
      by_cases hk : k = k₀
      · subst hk; simp
      · have hk' : (k : ℂ) - k₀ ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hk)
        have hc := congr_arg (fun z : WittAlg ↦ z.coeffs k) hy0
        rw [hy_coeff, zero_coeffs, Finsupp.coe_zero, Pi.zero_apply] at hc
        have hxk := (mul_eq_zero.mp hc).resolve_left hk'
        simp [hxk, hk]
    have hlt : y.coeffs.support.card < n₀ := by
      calc
        y.coeffs.support.card ≤ (x.coeffs.support.erase k₀).card := Finset.card_le_card hy_sub
        _ = x.coeffs.support.card - 1 := Finset.card_erase_of_mem hk₀
        _ < n₀ := by omega
    exact Nat.find_min hP hlt ⟨y, hyI, hy_ne0, rfl⟩
  have hcx : x.coeffs k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
  have hbk₀ : basis k₀ ∈ I := by
    have h1 : (x.coeffs k₀)⁻¹ • x ∈ I := I.smul_mem (x.coeffs k₀)⁻¹ hxI
    have h2 : (x.coeffs k₀)⁻¹ • x = basis k₀ := by
      conv_lhs => arg 2; rw [hx_single]
      rw [smul_smul, inv_mul_cancel₀ hcx, one_smul]
    exact h2 ▸ h1
  have hb0 : basis 0 ∈ I := by
    by_cases h0 : k₀ = 0
    · rwa [h0] at hbk₀
    · have hbr := I.lie_mem (x := basis (-k₀)) hbk₀
      rw [lie_basis, neg_add_cancel] at hbr
      have hne0 : (((k₀ - -k₀ : ℤ) : ℂ)) ≠ 0 := by
        push_cast; rw [show (k₀ : ℂ) - -(k₀ : ℂ) = 2 * k₀ by ring]
        exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr h0)
      have h' := I.smul_mem (((k₀ - -k₀ : ℤ) : ℂ))⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h'
  -- Obtain all `basis n ∈ I` from `[L_n, L_0] = -n L_n` (for `n ≠ 0`) and `L_0 ∈ I`.
  have hbn : ∀ n : ℤ, basis n ∈ I := by
    intro n
    by_cases hn : n = 0
    · rwa [hn]
    · have hbr := I.lie_mem (x := basis n) hb0
      rw [lie_basis, add_zero, zero_sub] at hbr
      have hne0 : ((-n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hn)
      have h' := I.smul_mem ((-n : ℤ) : ℂ)⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h'
  rw [eq_top_iff]
  intro z _
  rw [eq_sum_basis z]
  exact Submodule.sum_mem _ fun n _ ↦ I.smul_mem _ (hbn n)

/-- The derived ideal of `WittAlg` equals `⊤` (so `WittAlg` is non-abelian). -/
theorem derivedSeries_one_eq_top : LieAlgebra.derivedSeries ℂ WittAlg 1 = ⊤ := by
  refine eq_top_of_ideal_ne_bot _ fun hbot ↦ ?_
  have h1 : ⁅basis 0, basis 1⁆ ∈ LieAlgebra.derivedSeries ℂ WittAlg 1 :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [lie_basis, zero_add, sub_zero, Int.cast_one, one_smul, hbot, LieSubmodule.mem_bot] at h1
  exact basis_ne_zero 1 h1

lemma not_isSolvable : ¬ LieAlgebra.IsSolvable WittAlg := by
  intro h
  obtain ⟨k, hk⟩ := h.solvable (R := ℂ)
  have htop : LieAlgebra.derivedSeries ℂ WittAlg k = ⊤ :=
    LieIdeal.derivedSeries_eq_top k derivedSeries_one_eq_top
  have hmem : (basis 0 : WittAlg) ∈ (⊥ : LieIdeal ℂ WittAlg) := by
    rw [← hk, htop]
    exact LieSubmodule.mem_top _
  rw [LieSubmodule.mem_bot] at hmem
  exact basis_ne_zero 0 hmem

private lemma wittBracket_apply_coeff (x y : WittAlg) (k : ℤ) :
    ⁅x, y⁆.coeffs k =
      x.coeffs.sum fun i ci ↦ y.coeffs.sum fun j cj ↦
        if i + j = k then ci * cj * ((j - i : ℤ) : ℂ) else 0 := by
  change (TwistedDeformSV.basisBracket (fun i j ↦ (j - i : ℤ)) x.coeffs y.coeffs) k = _
  exact TwistedDeformSV.basisBracket_apply_coeff _ x.coeffs y.coeffs k

/-- Every Lie automorphism `τ : WittAlg ≃ₗ⁅ℂ⁆ WittAlg` is of the form
`τ (basis n) = ε • α ^ n • basis (ε * n)` for unique `ε ∈ {1, -1}` and `α ∈ ℂˣ`. -/
theorem lieEquiv_classification (τ : WittAlg ≃ₗ⁅ℂ⁆ WittAlg) :
    ∃ (eps : ℤ) (_ : eps = 1 ∨ eps = -1) (alpha : ℂˣ),
      ∀ n : ℤ, τ (basis n) = ((eps : ℂ) * (alpha : ℂ) ^ n) • basis (eps * n) := by
  let z0 := τ (basis 0)
  have hz0_ne : z0 ≠ 0 := fun h ↦ basis_ne_zero 0 (τ.injective (h.trans (map_zero τ).symm))
  have hsupp_ne : z0.coeffs.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    intro h; exact hz0_ne (by ext k; simp [h])
  let r := z0.coeffs.support.min' hsupp_ne
  let s := z0.coeffs.support.max' hsupp_ne
  have hr_mem : r ∈ z0.coeffs.support := Finset.min'_mem _ _
  have hs_mem : s ∈ z0.coeffs.support := Finset.max'_mem _ _
  have hr_coeff : z0.coeffs r ≠ 0 := Finsupp.mem_support_iff.mp hr_mem
  have hs_coeff : z0.coeffs s ≠ 0 := Finsupp.mem_support_iff.mp hs_mem
  have h_bounds : ∀ k, z0.coeffs k ≠ 0 → r ≤ k ∧ k ≤ s := fun k hk ↦
    ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hk),
     Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hk)⟩
  have bracket_coeff_min : ∀ (x : WittAlg) (a : ℤ),
      (∀ k, x.coeffs k ≠ 0 → a ≤ k) →
      ⁅z0, x⁆.coeffs (r + a) = z0.coeffs r * x.coeffs a * ((a - r : ℤ) : ℂ) := by
    intro x a ha
    rw [wittBracket_apply_coeff]
    by_cases ha_mem : a ∈ x.coeffs.support
    · rw [Finsupp.sum, Finset.sum_eq_single r]
      · rw [Finsupp.sum, Finset.sum_eq_single a]
        · simp
        · intro j hj hja
          rw [Finsupp.mem_support_iff] at hj
          split_ifs with hij
          · exfalso; exact hja (by omega)
          · rfl
        · intro hna; exact absurd ha_mem hna
      · intro i hi hir
        rw [Finsupp.mem_support_iff] at hi
        have hri := (h_bounds i hi).1
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finsupp.mem_support_iff] at hj
        have haj := ha j hj
        split_ifs with hij
        · exfalso; exact hir (by omega)
        · rfl
      · intro hnr; exact absurd hr_mem hnr
    · rw [Finsupp.notMem_support_iff.mp ha_mem, mul_zero, zero_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finsupp.mem_support_iff] at hi
      have hri := (h_bounds i hi).1
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finsupp.mem_support_iff] at hj
      have haj := ha j hj
      split_ifs with hij
      · exfalso
        have hja : j = a := by omega
        subst hja; exact ha_mem (Finsupp.mem_support_iff.mpr hj)
      · rfl
  have bracket_coeff_max : ∀ (x : WittAlg) (b : ℤ),
      (∀ k, x.coeffs k ≠ 0 → k ≤ b) →
      ⁅z0, x⁆.coeffs (s + b) = z0.coeffs s * x.coeffs b * ((b - s : ℤ) : ℂ) := by
    intro x b hb
    rw [wittBracket_apply_coeff]
    by_cases hb_mem : b ∈ x.coeffs.support
    · rw [Finsupp.sum, Finset.sum_eq_single s]
      · rw [Finsupp.sum, Finset.sum_eq_single b]
        · simp
        · intro j hj hjb
          rw [Finsupp.mem_support_iff] at hj
          split_ifs with hij
          · exfalso; exact hjb (by omega)
          · rfl
        · intro hnb; exact absurd hb_mem hnb
      · intro i hi his
        rw [Finsupp.mem_support_iff] at hi
        have his' := (h_bounds i hi).2
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finsupp.mem_support_iff] at hj
        have hbj := hb j hj
        split_ifs with hij
        · exfalso; exact his (by omega)
        · rfl
      · intro hns; exact absurd hs_mem hns
    · rw [Finsupp.notMem_support_iff.mp hb_mem, mul_zero, zero_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finsupp.mem_support_iff] at hi
      have his' := (h_bounds i hi).2
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finsupp.mem_support_iff] at hj
      have hbj := hb j hj
      split_ifs with hij
      · exfalso
        have hjb : j = b := by omega
        subst hjb; exact hb_mem (Finsupp.mem_support_iff.mpr hj)
      · rfl
  have bracket_lt_min : ∀ (x : WittAlg) (a k : ℤ),
      (∀ j, x.coeffs j ≠ 0 → a ≤ j) → k < r + a → ⁅z0, x⁆.coeffs k = 0 := by
    intro x a k ha hk
    rw [wittBracket_apply_coeff, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finsupp.mem_support_iff] at hi
    have hri := (h_bounds i hi).1
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finsupp.mem_support_iff] at hj
    have haj := ha j hj
    split_ifs with hij
    · omega
    · rfl
  have bracket_gt_max : ∀ (x : WittAlg) (b k : ℤ),
      (∀ j, x.coeffs j ≠ 0 → j ≤ b) → s + b < k → ⁅z0, x⁆.coeffs k = 0 := by
    intro x b k hb hk
    rw [wittBracket_apply_coeff, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finsupp.mem_support_iff] at hi
    have his' := (h_bounds i hi).2
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finsupp.mem_support_iff] at hj
    have hbj := hb j hj
    split_ifs with hij
    · omega
    · rfl
  have eigen_extrema : ∀ (n : ℤ), n ≠ 0 →
      ∃ (a b : ℤ), a ∈ (τ (basis n)).coeffs.support ∧ b ∈ (τ (basis n)).coeffs.support ∧
        (∀ k, (τ (basis n)).coeffs k ≠ 0 → a ≤ k) ∧
        (∀ k, (τ (basis n)).coeffs k ≠ 0 → k ≤ b) ∧
        r ≤ 0 ∧ 0 ≤ s ∧
        (r < 0 → (τ (basis n)).coeffs a = 0 ∨ a = r) ∧
        (0 < s → (τ (basis n)).coeffs b = 0 ∨ b = s) := by
    intro n hn
    let x := τ (basis n)
    have hx_ne : x ≠ 0 := fun h ↦ basis_ne_zero n (τ.injective (h.trans (map_zero τ).symm))
    have hx_supp : x.coeffs.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
      intro h; exact hx_ne (by ext k; simp [h])
    let a := x.coeffs.support.min' hx_supp
    let b := x.coeffs.support.max' hx_supp
    have ha_mem : a ∈ x.coeffs.support := Finset.min'_mem _ _
    have hb_mem : b ∈ x.coeffs.support := Finset.max'_mem _ _
    have ha_le : ∀ k, x.coeffs k ≠ 0 → a ≤ k :=
      fun k hk ↦ Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hk)
    have hb_le : ∀ k, x.coeffs k ≠ 0 → k ≤ b :=
      fun k hk ↦ Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hk)
    have ha_coeff : x.coeffs a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
    have hb_coeff : x.coeffs b ≠ 0 := Finsupp.mem_support_iff.mp hb_mem
    have heig : ⁅z0, x⁆ = (n : ℂ) • x := by
      change ⁅τ (basis 0), τ (basis n)⁆ = (n : ℂ) • τ (basis n)
      rw [← LieEquiv.map_lie, lie_basis, zero_add, sub_zero, map_smul]
    have hr_le : r ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hca := congr_arg (fun z : WittAlg ↦ z.coeffs a) heig
      rw [bracket_lt_min x a a ha_le (by omega), smul_coeffs, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul] at hca
      exact mul_ne_zero (Int.cast_ne_zero.mpr hn) ha_coeff hca.symm
    have hs_ge : 0 ≤ s := by
      by_contra hlt
      push Not at hlt
      have hcb := congr_arg (fun z : WittAlg ↦ z.coeffs b) heig
      rw [bracket_gt_max x b b hb_le (by omega), smul_coeffs, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul] at hcb
      exact mul_ne_zero (Int.cast_ne_zero.mpr hn) hb_coeff hcb.symm
    refine ⟨a, b, ha_mem, hb_mem, ha_le, hb_le, hr_le, hs_ge, fun hr0 ↦ ?_, fun hs0 ↦ ?_⟩
    · have hcra := congr_arg (fun z : WittAlg ↦ z.coeffs (r + a)) heig
      rw [bracket_coeff_min x a ha_le, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hcra
      have hxra : x.coeffs (r + a) = 0 := by
        by_contra hne0
        have := ha_le (r + a) hne0
        omega
      rw [hxra, mul_zero] at hcra
      have hdiff : ((a - r : ℤ) : ℂ) = 0 :=
        ((mul_eq_zero.mp hcra).resolve_left (mul_ne_zero hr_coeff ha_coeff))
      right
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hdiff)
    · have hcsb := congr_arg (fun z : WittAlg ↦ z.coeffs (s + b)) heig
      rw [bracket_coeff_max x b hb_le, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hcsb
      have hxsb : x.coeffs (s + b) = 0 := by
        by_contra hne0
        have := hb_le (s + b) hne0
        omega
      rw [hxsb, mul_zero] at hcsb
      have hdiff : ((b - s : ℤ) : ℂ) = 0 :=
        ((mul_eq_zero.mp hcsb).resolve_left (mul_ne_zero hs_coeff hb_coeff))
      right
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hdiff)
  obtain ⟨_, _, _, _, _, _, hr_le, hs_ge, _, _⟩ := eigen_extrema 1 one_ne_zero
  have hr_eq : r = 0 := by
    by_contra hr0
    have hrlt : r < 0 := lt_of_le_of_ne hr_le hr0
    have hge_basis : ∀ n : ℤ, ∀ k < r, (τ (basis n)).coeffs k = 0 := by
      intro n k hk
      by_cases hn : n = 0
      · subst hn
        by_contra hne0
        have := (h_bounds k hne0).1
        omega
      · obtain ⟨a, _, ha_mem, _, ha_le, _, _, _, h_rlt_n, _⟩ := eigen_extrema n hn
        have ha_coeff : (τ (basis n)).coeffs a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
        have ha_eq : a = r := (h_rlt_n hrlt).resolve_left ha_coeff
        by_contra hne0
        have hle : a ≤ k := ha_le k hne0
        omega
    have hge_all : ∀ u : WittAlg, ∀ k < r, (τ u).coeffs k = 0 := by
      intro u k hk
      rw [eq_sum_basis u]
      change (τ.toLinearEquiv (∑ n ∈ u.coeffs.support, u.coeffs n • basis n)).coeffs k = 0
      rw [map_sum τ.toLinearEquiv, finset_sum_coeffs]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      change (τ (u.coeffs n • basis n)).coeffs k = 0
      rw [map_smul, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hge_basis n k hk, mul_zero]
    have hsurj := congr_arg (fun z : WittAlg ↦ z.coeffs (r - 1))
      (τ.apply_symm_apply (basis (r - 1)))
    rw [hge_all (τ.symm (basis (r - 1))) (r - 1) (by omega), basis_coeffs,
      single_eq_same] at hsurj
    exact one_ne_zero hsurj.symm
  have hs_eq : s = 0 := by
    by_contra hs0
    have hsgt : 0 < s := lt_of_le_of_ne hs_ge (Ne.symm hs0)
    have hle_basis : ∀ n : ℤ, ∀ k, s < k → (τ (basis n)).coeffs k = 0 := by
      intro n k hk
      by_cases hn : n = 0
      · subst hn
        by_contra hne0
        have := (h_bounds k hne0).2
        omega
      · obtain ⟨_, b, _, hb_mem, _, hb_le, _, _, _, h_sgt_n⟩ := eigen_extrema n hn
        have hb_coeff : (τ (basis n)).coeffs b ≠ 0 := Finsupp.mem_support_iff.mp hb_mem
        have hb_eq : b = s := (h_sgt_n hsgt).resolve_left hb_coeff
        by_contra hne0
        have hle : k ≤ b := hb_le k hne0
        omega
    have hle_all : ∀ u : WittAlg, ∀ k, s < k → (τ u).coeffs k = 0 := by
      intro u k hk
      rw [eq_sum_basis u]
      change (τ.toLinearEquiv (∑ n ∈ u.coeffs.support, u.coeffs n • basis n)).coeffs k = 0
      rw [map_sum τ.toLinearEquiv, finset_sum_coeffs]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      change (τ (u.coeffs n • basis n)).coeffs k = 0
      rw [map_smul, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hle_basis n k hk, mul_zero]
    have hsurj := congr_arg (fun z : WittAlg ↦ z.coeffs (s + 1))
      (τ.apply_symm_apply (basis (s + 1)))
    rw [hle_all (τ.symm (basis (s + 1))) (s + 1) (by omega), basis_coeffs,
      single_eq_same] at hsurj
    exact one_ne_zero hsurj.symm
  have hz0_single : z0 = z0.coeffs 0 • basis 0 := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · have hk0 : z0.coeffs k = 0 := by
        by_contra hne0
        have hb := h_bounds k hne0
        omega
      simp [hk, hk0]
  set c0 := z0.coeffs 0
  have hc0_ne : c0 ≠ 0 := show z0.coeffs 0 ≠ 0 from hr_eq ▸ hr_coeff
  -- Each `τ (basis n)` is supported on the unique integer `k` solving `c0 * k = n`.
  have hsingle_n : ∀ n : ℤ, ∀ k : ℤ, (τ (basis n)).coeffs k ≠ 0 → c0 * (k : ℂ) = (n : ℂ) := by
    intro n k hk
    have heig : ⁅z0, τ (basis n)⁆ = (n : ℂ) • τ (basis n) := by
      change ⁅τ (basis 0), τ (basis n)⁆ = _
      rw [← LieEquiv.map_lie, lie_basis, zero_add, sub_zero, map_smul]
    have hc := congr_arg (fun z : WittAlg ↦ z.coeffs k) heig
    rw [hz0_single, smul_lie, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      lie_basis_zero_coeff, smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hc
    have hc' : (c0 * (k : ℂ) - (n : ℂ)) * (τ (basis n)).coeffs k = 0 := by
      linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_right hk)
  have hc0_int : ∃ m : ℤ, c0 = (m : ℂ) := by
    let u := τ.symm (basis 1)
    have hu_ne : u ≠ 0 := fun h ↦
      basis_ne_zero 1 (τ.symm.injective (h.trans (map_zero τ.symm).symm))
    have hu_supp : u.coeffs.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
      intro h; exact hu_ne (by ext k; simp [h])
    obtain ⟨m, hm⟩ := hu_supp
    have hm_coeff : u.coeffs m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hb0_pre : τ.symm (basis 0) = c0⁻¹ • basis 0 := by
      apply τ.injective
      change τ (τ.symm (basis 0)) = τ (c0⁻¹ • basis 0)
      rw [τ.apply_symm_apply, map_smul]
      change basis 0 = c0⁻¹ • z0
      rw [hz0_single, smul_smul, inv_mul_cancel₀ hc0_ne, one_smul]
    have hbr : ⁅τ.symm (basis 0), u⁆ = u := by
      change ⁅τ.symm (basis 0), τ.symm (basis 1)⁆ = τ.symm (basis 1)
      rw [← LieEquiv.map_lie, lie_basis, zero_add, sub_zero, Int.cast_one, one_smul]
    rw [hb0_pre, smul_lie] at hbr
    have hcm := congr_arg (fun z : WittAlg ↦ z.coeffs m) hbr
    rw [smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, lie_basis_zero_coeff] at hcm
    have hm_eq : (c0⁻¹ * (m : ℂ) - 1) * u.coeffs m = 0 := by linear_combination hcm
    have hc0m : c0⁻¹ * (m : ℂ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hm_eq).resolve_right hm_coeff)
    refine ⟨m, ?_⟩
    calc
      c0 = c0 * (c0⁻¹ * (m : ℂ)) := by rw [hc0m, mul_one]
      _ = (m : ℂ) := by rw [← mul_assoc, mul_inv_cancel₀ hc0_ne, one_mul]
  obtain ⟨m, hm_eq⟩ := hc0_int
  have hm_unit : m = 1 ∨ m = -1 := by
    have h1_ne : τ (basis 1) ≠ 0 := fun h ↦
      basis_ne_zero 1 (τ.injective (h.trans (map_zero τ).symm))
    have h1_supp : (τ (basis 1)).coeffs.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
      intro h; exact h1_ne (by ext k; simp [h])
    obtain ⟨k, hk⟩ := h1_supp
    have hck := hsingle_n 1 k (Finsupp.mem_support_iff.mp hk)
    rw [hm_eq] at hck
    have hmk : m * k = 1 := by
      rw [← Int.cast_mul, ← Int.cast_one] at hck
      exact Int.cast_injective hck
    exact Int.eq_one_or_neg_one_of_mul_eq_one hmk
  -- Thus `c0 = eps ∈ {1, -1}` and `τ (basis n)` is supported at `eps * n`.
  have hsingle_exact : ∀ n : ℤ, ∃ d : ℂ, d ≠ 0 ∧ τ (basis n) = d • basis (m * n) := by
    intro n
    have hn_ne : τ (basis n) ≠ 0 := fun h ↦
      basis_ne_zero n (τ.injective (h.trans (map_zero τ).symm))
    refine ⟨(τ (basis n)).coeffs (m * n), ?_, ?_⟩
    · intro h0
      apply hn_ne
      ext k
      by_cases hk : k = m * n
      · subst hk; simp [h0]
      · by_contra hne0
        have hck := hsingle_n n k hne0
        rw [hm_eq, ← Int.cast_mul] at hck
        have hmk : m * k = n := Int.cast_injective hck
        rcases hm_unit with rfl | rfl <;> omega
    · ext k
      by_cases hk : k = m * n
      · subst hk; simp
      · have h0 : (τ (basis n)).coeffs k = 0 := by
          by_contra hne0
          have hck := hsingle_n n k hne0
          rw [hm_eq, ← Int.cast_mul] at hck
          have hmk : m * k = n := Int.cast_injective hck
          rcases hm_unit with rfl | rfl <;> omega
        simp [hk, h0]
  -- Write `τ (basis n) = d n • basis (m * n)` and deduce multiplicativity of `m * d n`.
  choose d hd_ne hd_eq using hsingle_exact
  have hd_mul : ∀ n l : ℤ, n ≠ l → (m : ℂ) * d n * d l = d (n + l) := by
    intro n l hnl
    have hbr := congr_arg (fun z : WittAlg ↦ z.coeffs (m * (n + l)))
      (LieEquiv.map_lie τ (basis n) (basis l))
    rw [hd_eq n, hd_eq l, lie_basis, map_smul, hd_eq (n + l), smul_lie, lie_smul, lie_basis,
      smul_smul, smul_smul, show m * n + m * l = m * (n + l) by ring] at hbr
    simp only [smul_coeffs, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basis_coeffs,
      single_eq_same, mul_one] at hbr
    have hdiff : ((l - n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hnl.symm)
    have hml : ((m * l - m * n : ℤ) : ℂ) = (m : ℂ) * ((l - n : ℤ) : ℂ) := by
      push_cast; ring
    rw [hml] at hbr
    have hmul : ((m : ℂ) * d n * d l - d (n + l)) * ((l - n : ℤ) : ℂ) = 0 := by
      linear_combination -hbr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff)
  have hd0 : d 0 = (m : ℂ) := by
    have := hd_mul 0 1 zero_ne_one
    rw [zero_add] at this
    have h0' : ((m : ℂ) * d 0 - 1) * d 1 = 0 := by linear_combination this
    have hm_d0 : (m : ℂ) * d 0 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_right (hd_ne 1))
    have hm_sq : (m : ℂ) * (m : ℂ) = 1 := by
      rcases hm_unit with rfl | rfl <;> norm_num
    calc
      d 0 = ((m : ℂ) * (m : ℂ)) * d 0 := by rw [hm_sq, one_mul]
      _ = (m : ℂ) * ((m : ℂ) * d 0) := by rw [mul_assoc]
      _ = (m : ℂ) := by rw [hm_d0, mul_one]
  -- Define `g n := m * d n`, showing `g (n + l) = g n * g l` for all `n, l : ℤ`.
  let g : ℤ → ℂ := fun n ↦ (m : ℂ) * d n
  have hm_sq : (m : ℂ) * (m : ℂ) = 1 := by rcases hm_unit with rfl | rfl <;> norm_num
  have hg0 : g 0 = 1 := by simp [g, hd0, hm_sq]
  have hg_add_ne : ∀ n l : ℤ, n ≠ l → g (n + l) = g n * g l := by
    intro n l hnl
    simp only [g]
    have h := hd_mul n l hnl
    calc
      (m : ℂ) * d (n + l) = (m : ℂ) * ((m : ℂ) * d n * d l) := by rw [h]
      _ = ((m : ℂ) * d n) * ((m : ℂ) * d l) := by ring
  have hg_neg : ∀ n : ℤ, n ≠ 0 → g (-n) = (g n)⁻¹ := by
    intro n hn
    have h := hg_add_ne n (-n) (by omega)
    rw [add_neg_cancel, hg0] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hg_two : ∀ n : ℤ, g (2 * n) = g n * g n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [hg0]
    · have h1 := hg_add_ne (3 * n) (-n) (by omega)
      have h2 := hg_add_ne (2 * n) n (by omega)
      have h3 := hg_add_ne (-2 * n) n (by omega)
      rw [show 3 * n + -n = 2 * n by ring] at h1
      rw [show 2 * n + n = 3 * n by ring] at h2
      rw [show -2 * n + n = -n by ring] at h3
      have hg2n_ne : g (2 * n) ≠ 0 :=
        mul_ne_zero (by rcases hm_unit with rfl | rfl <;> norm_num) (hd_ne (2 * n))
      rw [h2, h3, show -2 * n = -(2 * n) by ring, hg_neg (2 * n) (by omega)] at h1
      calc
        g (2 * n) = g (2 * n) * (g (2 * n))⁻¹ * (g n * g n) := by
          linear_combination h1
        _ = g n * g n := by rw [mul_inv_cancel₀ hg2n_ne, one_mul]
  have hg_add : ∀ n l : ℤ, g (n + l) = g n * g l := by
    intro n l
    by_cases h : n = l
    · subst h; simpa [two_mul] using hg_two n
    · exact hg_add_ne n l h
  have hg_pow : ∀ n : ℤ, g n = g 1 ^ n := by
    intro n
    have hnat : ∀ k : ℕ, g (k : ℤ) = g 1 ^ k := by
      intro k
      induction k with
      | zero => simp [hg0]
      | succ k ih =>
        rw [Nat.cast_succ, hg_add, ih, pow_succ]
    rcases Int.natAbs_eq n with hn | hn
    · rw [hn, hnat n.natAbs, zpow_natCast]
    · have hneg := hg_add n (n.natAbs : ℤ)
      rw [show n + (n.natAbs : ℤ) = 0 by omega, hg0, hnat] at hneg
      have hneg' : g (-(n.natAbs : ℤ)) * g 1 ^ n.natAbs = 1 := by rw [← hn]; exact hneg.symm
      rw [hn, zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left hneg'
  let alpha : ℂˣ := Units.mk0 (g 1)
    (mul_ne_zero (by rcases hm_unit with rfl | rfl <;> norm_num) (hd_ne 1))
  refine ⟨m, hm_unit, alpha, fun n ↦ ?_⟩
  rw [hd_eq n]
  congr 1
  calc
    d n = (m : ℂ) * ((m : ℂ) * d n) := by rw [← mul_assoc, hm_sq, one_mul]
    _ = (m : ℂ) * g n := rfl
    _ = (m : ℂ) * (alpha : ℂ) ^ n := by rw [hg_pow n]; rfl

end WittAlg

/-! ### 2. Subalgebras `L`, `I`, `M`, unique maximal solvable ideal, and counterexample -/

namespace TwistedDeformSV

section IdealsAndSubalgebras

variable (lam mu : ℂ)

/-- The Witt subalgebra `ℒ = ⨁_{n ∈ ℤ} ℂ L_n` of `TwistedDeformSV lam mu`. -/
noncomputable def wittSubalgebra : LieSubalgebra ℂ (TwistedDeformSV lam mu) :=
  (WittAlg.toTwistedDeformSV lam mu).range

/-- Canonical Lie isomorphism `WittAlg ≃ₗ⁅ℂ⁆ wittSubalgebra lam mu`. -/
noncomputable def wittEquivWittSubalgebra : WittAlg ≃ₗ⁅ℂ⁆ wittSubalgebra lam mu :=
  LieEquiv.ofInjective (WittAlg.toTwistedDeformSV lam mu)
    (WittAlg.toTwistedDeformSV_injective lam mu)

/-- The ideal `ℐ = 𝒴 ⊕ ℳ` consisting of elements with vanishing `L`-component. -/
def idealI : LieIdeal ℂ (TwistedDeformSV lam mu) where
  carrier := {x | x.l = 0}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb ↦ by
    change a.l = 0 at ha; change b.l = 0 at hb; change a.l + b.l = 0; simp [ha, hb]
  smul_mem' := fun c {a} ha ↦ by
    change a.l = 0 at ha; change c • a.l = 0; simp [ha]
  lie_mem := fun {x y} hy ↦ by
    change y.l = 0 at hy
    change ⁅x, y⁆.l = 0
    ext k
    rw [lie_l_apply]
    simp [hy]

/-- The central ideal `ℳ = ⨁_{n ∈ ℤ} ℂ M_n` consisting of elements with vanishing `L` and `Y`
components. -/
def idealM : LieIdeal ℂ (TwistedDeformSV lam mu) where
  carrier := {x | x.l = 0 ∧ x.y = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun {a b} ha hb ↦ by
    change a.l = 0 ∧ a.y = 0 at ha; change b.l = 0 ∧ b.y = 0 at hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' := fun c {a} ha ↦ by
    change a.l = 0 ∧ a.y = 0 at ha
    exact ⟨by simp [ha.1], by simp [ha.2]⟩
  lie_mem := fun {x y} hy ↦ by
    change y.l = 0 ∧ y.y = 0 at hy
    refine ⟨?_, ?_⟩ <;> ext k
    · rw [lie_l_apply]; simp [hy.1]
    · rw [lie_y_apply]; simp [hy.1, hy.2]

variable {lam mu}

@[simp, grind =]
lemma mem_idealI_iff {x : TwistedDeformSV lam mu} : x ∈ idealI lam mu ↔ x.l = 0 := by
  exact Iff.rfl

@[simp, grind =]
lemma mem_idealM_iff {x : TwistedDeformSV lam mu} :
    x ∈ idealM lam mu ↔ x.l = 0 ∧ x.y = 0 := by
  exact Iff.rfl

lemma basisY_mem_idealI (n : ℤ) : basisY lam mu n ∈ idealI lam mu := by
  rw [mem_idealI_iff]; rfl

lemma basisM_mem_idealI (n : ℤ) : basisM lam mu n ∈ idealI lam mu := by
  rw [mem_idealI_iff]; rfl

lemma basisM_mem_idealM (n : ℤ) : basisM lam mu n ∈ idealM lam mu := by
  rw [mem_idealM_iff]; exact ⟨rfl, rfl⟩

lemma basisL_notMem_idealI (n : ℤ) : basisL lam mu n ∉ idealI lam mu := by
  intro h
  rw [mem_idealI_iff] at h
  have := congr_arg (fun f : ℤ →₀ ℂ ↦ f n) h
  simp at this

lemma basisY_notMem_idealM (n : ℤ) : basisY lam mu n ∉ idealM lam mu := by
  intro h
  rw [mem_idealM_iff] at h
  have := congr_arg (fun f : ℤ →₀ ℂ ↦ f n) h.2
  simp at this

lemma mem_wittSubalgebra_iff {x : TwistedDeformSV lam mu} :
    x ∈ wittSubalgebra lam mu ↔ x.y = 0 ∧ x.m = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hy, hm⟩
    refine ⟨⟨x.l⟩, ?_⟩
    ext k <;> simp [WittAlg.toTwistedDeformSV, hy, hm]

lemma idealM_le_idealI : idealM lam mu ≤ idealI lam mu := by
  intro x h
  rw [mem_idealM_iff] at h
  rw [mem_idealI_iff]
  exact h.1

/-- `idealM` is the exact center of `idealI`. -/
theorem center_idealI_eq_idealM :
    (LieAlgebra.center ℂ (idealI lam mu)).map (idealI lam mu).incl = idealM lam mu := by
  refine le_antisymm ?_ ?_
  · rw [LieIdeal.map_le_iff_le_comap]
    intro x hxZ
    rw [LieModule.mem_maxTrivSubmodule] at hxZ
    change (x : TwistedDeformSV lam mu) ∈ idealM lam mu
    have hxI : (x : TwistedDeformSV lam mu).l = 0 := (mem_idealI_iff).mp x.2
    rw [mem_idealM_iff]
    refine ⟨hxI, ?_⟩
    ext n
    by_contra hxn
    have hk_ex : ∃ k : ℤ, k ≠ n := ⟨n + 1, by omega⟩
    obtain ⟨k, hkn⟩ := hk_ex
    have h0 := congr_arg (fun z : idealI lam mu ↦ (z : TwistedDeformSV lam mu).m (k + n))
      (hxZ ⟨basisY lam mu k, basisY_mem_idealI k⟩)
    change ⁅basisY lam mu k, x.1⁆.m (k + n) = 0 at h0
    rw [lie_m_apply] at h0
    simp only [basisY_l, basisY_y, basisY_m, hxI, Finsupp.sum_zero_index, add_zero, zero_add] at h0
    rw [Finsupp.sum_single_index (by simp)] at h0
    have hsum : (x.1.y.sum fun j b ↦ if k + j = k + n then 1 * b * ((j - k : ℤ) : ℂ) else 0) =
        x.1.y n * ((n - k : ℤ) : ℂ) := by
      rw [Finsupp.sum]
      by_cases hn_supp : n ∈ x.1.y.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hjn; split_ifs with h <;> [omega; rfl]
        · intro h; exact absurd hn_supp h
      · exact absurd (Finsupp.mem_support_iff.mpr hxn) hn_supp
    rw [hsum] at h0
    have hdiff : ((n - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkn.symm)
    exact mul_ne_zero hxn hdiff h0
  · intro x hxM
    have hxI : x ∈ idealI lam mu := idealM_le_idealI hxM
    rw [mem_idealM_iff] at hxM
    have hxZ : (⟨x, hxI⟩ : idealI lam mu) ∈ LieAlgebra.center ℂ (idealI lam mu) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro z
      apply Subtype.ext
      have hzl : z.1.l = 0 := mem_idealI_iff.mp z.2
      ext k <;> simp [lie_l_apply, lie_y_apply, lie_m_apply, hxM.1, hxM.2, hzl]
    simpa [LieIdeal.incl_apply] using LieIdeal.mem_map (f := (idealI lam mu).incl) hxZ

/-- `idealI lam mu` satisfies `[I, I] ≤ idealM lam mu`. -/
lemma idealI_bracket_self_le_idealM :
    ⁅idealI lam mu, idealI lam mu⁆ ≤ idealM lam mu := by
  rw [LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [mem_idealI_iff] at hx hy
  rw [mem_idealM_iff]
  refine ⟨?_, ?_⟩ <;> ext k <;> simp [lie_l_apply, lie_y_apply, hx, hy]

lemma idealI_isSolvable : LieAlgebra.IsSolvable (idealI lam mu) := by
  refine LieAlgebra.IsSolvable.mk (R := ℂ) (k := 2) ?_
  rw [LieIdeal.derivedSeries_eq_bot_iff (R := ℂ), eq_bot_iff]
  intro x hx
  rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero] at hx
  have h1 : ⁅idealI lam mu, idealI lam mu⁆ ≤ idealM lam mu := idealI_bracket_self_le_idealM
  have h2 : ⁅⁅idealI lam mu, idealI lam mu⁆, ⁅idealI lam mu, idealI lam mu⁆⁆ ≤
      ⁅idealM lam mu, idealM lam mu⁆ := LieSubmodule.mono_lie h1 h1
  have hbot : ⁅idealM lam mu, idealM lam mu⁆ = ⊥ := by
    rw [eq_bot_iff, LieSubmodule.lie_le_iff]
    intro a ha b hb
    rw [mem_idealM_iff] at ha hb
    rw [LieSubmodule.mem_bot]
    ext k <;> simp [lie_l_apply, lie_y_apply, lie_m_apply, ha.1, ha.2, hb.1, hb.2]
  have hx' := h2 hx
  rwa [hbot] at hx'

/-- Projection homomorphism `TwistedDeformSV lam mu →ₗ⁅ℂ⁆ WittAlg` with kernel `idealI lam mu`. -/
noncomputable def projWitt : TwistedDeformSV lam mu →ₗ⁅ℂ⁆ WittAlg where
  toFun x := ⟨x.l⟩
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  map_lie' {x y} := by
    ext k
    change ⁅x, y⁆.l k = ⁅WittAlg.mk x.l, WittAlg.mk y.l⁆.coeffs k
    rw [lie_l_apply]
    change _ = (basisBracket (fun i j ↦ (j - i : ℤ)) x.l y.l) k
    rw [basisBracket_apply_coeff]

@[simp, grind =]
lemma projWitt_apply (x : TwistedDeformSV lam mu) : projWitt x = ⟨x.l⟩ := by rfl

lemma projWitt_surjective : Function.Surjective (projWitt (lam := lam) (mu := mu)) :=
  fun w ↦ ⟨⟨w.coeffs, 0, 0⟩, by rw [projWitt_apply]⟩

lemma ker_projWitt : (projWitt (lam := lam) (mu := mu)).ker = idealI lam mu := by
  ext x
  simp only [LieHom.mem_ker, mem_idealI_iff, WittAlg.ext_iff, projWitt_apply,
    WittAlg.zero_coeffs]

/-- Every solvable ideal of `TwistedDeformSV lam mu` is contained in `idealI lam mu`.
Thus `idealI lam mu` is the unique maximal solvable ideal of `TwistedDeformSV lam mu`. -/
theorem idealI_eq_radical_solvable (J : LieIdeal ℂ (TwistedDeformSV lam mu))
    (hJ : LieAlgebra.IsSolvable J) : J ≤ idealI lam mu := by
  let pw := projWitt (lam := lam) (mu := mu)
  let Jw : LieIdeal ℂ WittAlg := J.map pw
  have hmap_ds : ∀ m : ℕ, LieAlgebra.derivedSeriesOfIdeal ℂ WittAlg m Jw =
      (LieAlgebra.derivedSeriesOfIdeal ℂ (TwistedDeformSV lam mu) m J).map pw := by
    intro m
    induction m with
    | zero => simp [Jw]
    | succ m ih =>
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ, ih,
        LieIdeal.map_bracket_eq pw projWitt_surjective]
  obtain ⟨k, hk⟩ := hJ.solvable (R := ℂ)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  have hJw_bot : Jw = ⊥ := by
    by_contra hne
    have htop := WittAlg.eq_top_of_ideal_ne_bot Jw hne
    have hds_bot : LieAlgebra.derivedSeries ℂ WittAlg k = ⊥ := by
      rw [LieAlgebra.derivedSeries_def, ← htop, hmap_ds k, hk, LieIdeal.map_eq_bot_iff]
      exact bot_le
    exact WittAlg.not_isSolvable (LieAlgebra.isSolvable_iff ℂ WittAlg |>.mpr ⟨k, hds_bot⟩)
  rw [← ker_projWitt, ← LieIdeal.map_eq_bot_iff]
  exact hJw_bot

/-- `idealI lam mu` is invariant under every Lie automorphism of `TwistedDeformSV lam mu`. -/
theorem lieEquiv_preserves_idealI (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)
    {x : TwistedDeformSV lam mu} : σ x ∈ idealI lam mu ↔ x ∈ idealI lam mu := by
  have himg_le : ∀ τ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu,
      (idealI lam mu).map τ.toLieHom ≤ idealI lam mu := by
    intro τ
    apply idealI_eq_radical_solvable
    have hmap_ds : ∀ m : ℕ, LieAlgebra.derivedSeriesOfIdeal ℂ _ m ((idealI lam mu).map τ.toLieHom) =
        (LieAlgebra.derivedSeriesOfIdeal ℂ _ m (idealI lam mu)).map τ.toLieHom := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ, ih,
          LieIdeal.map_bracket_eq τ.toLieHom τ.surjective]
    have hI2 : LieAlgebra.derivedSeries ℂ (idealI lam mu) 2 = ⊥ := by
      have := idealI_isSolvable (lam := lam) (mu := mu)
      rw [LieIdeal.derivedSeries_eq_bot_iff (R := ℂ), eq_bot_iff]
      intro a ha
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero] at ha
      have h1 : ⁅idealI lam mu, idealI lam mu⁆ ≤ idealM lam mu := idealI_bracket_self_le_idealM
      have h2 := (LieSubmodule.mono_lie h1 h1) ha
      have hbot : ⁅idealM lam mu, idealM lam mu⁆ = ⊥ := by
        rw [eq_bot_iff, LieSubmodule.lie_le_iff]
        intro u hu v hv
        rw [mem_idealM_iff] at hu hv
        rw [LieSubmodule.mem_bot]
        ext k <;> simp [lie_l_apply, lie_y_apply, lie_m_apply, hu.1, hu.2, hv.1, hv.2]
      rwa [hbot] at h2
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hI2
    refine LieAlgebra.IsSolvable.mk (R := ℂ) (k := 2) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff (R := ℂ), hmap_ds 2, hI2, LieIdeal.map_eq_bot_iff]
    exact bot_le
  constructor
  · intro hx
    have h := himg_le σ.symm (LieIdeal.mem_map hx)
    simpa [LieEquiv.symm_apply_apply] using h
  · intro hx
    exact himg_le σ (LieIdeal.mem_map hx)

/-- `idealM lam mu` is invariant under every Lie automorphism of `TwistedDeformSV lam mu`. -/
theorem lieEquiv_preserves_idealM (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)
    {x : TwistedDeformSV lam mu} : σ x ∈ idealM lam mu ↔ x ∈ idealM lam mu := by
  have key : ∀ τ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu,
      ∀ {z}, z ∈ idealM lam mu → τ z ∈ idealM lam mu := by
    intro τ z hz
    have hzI : z ∈ idealI lam mu := idealM_le_idealI hz
    have htzI : τ z ∈ idealI lam mu := (lieEquiv_preserves_idealI τ).mpr hzI
    rw [mem_idealM_iff] at hz
    have htzZ : (⟨τ z, htzI⟩ : idealI lam mu) ∈ LieAlgebra.center ℂ (idealI lam mu) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro u
      apply Subtype.ext
      have hu : τ.symm u.1 ∈ idealI lam mu := (lieEquiv_preserves_idealI τ.symm).mpr u.2
      have hu_l : (τ.symm u.1).l = 0 := mem_idealI_iff.mp hu
      have h0 : ⁅τ.symm u.1, z⁆ = 0 := by
        ext k <;> simp [lie_l_apply, lie_y_apply, lie_m_apply, hz.1, hz.2, hu_l]
      change ⁅u.1, τ z⁆ = 0
      rw [← τ.apply_symm_apply u.1, ← LieEquiv.map_lie, h0, map_zero]
    rw [← center_idealI_eq_idealM]
    simpa [LieIdeal.incl_apply] using LieIdeal.mem_map (f := (idealI lam mu).incl) htzZ
  constructor
  · intro hx; simpa using key σ.symm hx
  · intro hx; exact key σ hx

/-- Counterexample at `(λ, μ) = (-3, 0)`: `ValidParams (-3) 0` holds, yet `{x | x.y 0 = 0}`
(equivalently `[ℒ, ℒ]`) is a proper maximal ideal of `TwistedDeformSV (-3) 0` distinct from
`idealI (-3) 0`. -/
theorem idealI_not_unique_maximal_at_negThree_zero :
    ValidParams (-3 : ℂ) 0 ∧
      ∃ J : LieIdeal ℂ (TwistedDeformSV (-3 : ℂ) 0),
        J ≠ ⊤ ∧ (∀ K : LieIdeal ℂ (TwistedDeformSV (-3 : ℂ) 0), J < K → K = ⊤) ∧
        J ≠ idealI (-3 : ℂ) 0 := by
  refine ⟨Or.inl ⟨rfl, by norm_num⟩, ?_⟩
  let J : LieIdeal ℂ (TwistedDeformSV (-3 : ℂ) 0) :=
    { carrier := {x | x.y 0 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.y 0 = 0 at ha; change b.y 0 = 0 at hb; change a.y 0 + b.y 0 = 0; simp [ha, hb]
      smul_mem' := fun c {a} ha ↦ by
        change a.y 0 = 0 at ha; change c • a.y 0 = 0; simp [ha]
      lie_mem := fun {x z} hz ↦ by
        change ⁅x, z⁆.y 0 = 0
        rw [lie_y_apply]
        have h1 : (x.l.sum fun i a ↦ z.y.sum fun j b ↦
            if i + j = 0 then a * b * ((j : ℂ) - (((-3 : ℂ) + 1) / 2) * i + 0) else 0) = 0 := by
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hij
          · have hj : (j : ℂ) = -(i : ℂ) := by
              rw [← Int.cast_neg]; exact congr_arg Int.cast (by omega)
            rw [hj]; ring
          · rfl
        have h2 : (x.y.sum fun i a ↦ z.l.sum fun j b ↦
            if i + j = 0 then a * b * (-((i : ℂ) - (((-3 : ℂ) + 1) / 2) * j + 0)) else 0) = 0 := by
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hij
          · have hi : (i : ℂ) = -(j : ℂ) := by
              rw [← Int.cast_neg]; exact congr_arg Int.cast (by omega)
            rw [hi]; ring
          · rfl
        rw [h1, h2, add_zero] }
  refine ⟨J, ?_, ?_, ?_⟩
  · intro htop
    have h0 : basisY (-3 : ℂ) 0 0 ∈ J := htop ▸ LieSubmodule.mem_top _
    change (basisY (-3 : ℂ) 0 0).y 0 = 0 at h0
    simp at h0
  · intro K hJK
    obtain ⟨w, hwK, hwJ⟩ := IsConcreteLE.exists_of_lt hJK
    have hw0 : w.y 0 ≠ 0 := hwJ
    let w' := w - (w.y 0) • basisY (-3 : ℂ) 0 0
    have hw'J : w' ∈ J := by
      change w'.y 0 = 0
      simp [w']
    have hw'K : w' ∈ K := hJK.le hw'J
    have hY0 : basisY (-3 : ℂ) 0 0 ∈ K := by
      have hsub := K.sub_mem hwK hw'K
      have hsm : (w.y 0) • basisY (-3 : ℂ) 0 0 ∈ K := by simpa [w'] using hsub
      have := K.smul_mem (w.y 0)⁻¹ hsm
      rwa [smul_smul, inv_mul_cancel₀ hw0, one_smul] at this
    rw [eq_top_iff]
    intro u _
    let u' := u - (u.y 0) • basisY (-3 : ℂ) 0 0
    have hu'J : u' ∈ J := by
      change u'.y 0 = 0
      simp [u']
    have hu'K : u' ∈ K := hJK.le hu'J
    have hadd := K.add_mem hu'K (K.smul_mem (u.y 0) hY0)
    simpa [u'] using hadd
  · intro hJI
    have hL0J : basisL (-3 : ℂ) 0 0 ∈ J := by
      change (basisL (-3 : ℂ) 0 0).y 0 = 0
      simp
    have hL0I : basisL (-3 : ℂ) 0 0 ∈ idealI (-3 : ℂ) 0 := hJI ▸ hL0J
    exact basisL_notMem_idealI 0 hL0I

end IdealsAndSubalgebras

end TwistedDeformSV

end Papers.arxiv_1005_5506
