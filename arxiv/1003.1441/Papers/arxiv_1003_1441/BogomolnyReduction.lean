module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouxin Chen, Long Pei, "Existence and
   uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory",
   arXiv:1003.1441 (v1), https://arxiv.org/abs/1003.1441. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1003_1441.CliffordMonopole
public import Papers.arxiv_1003_1441.GoverningEquation
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Basic

import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Order.Hom.PowersetCard

/-!
# Five-Dimensional Clifford Bogomolny Equations and Radial ODE Reduction

This module formalizes the Clifford-valued 4-form wedge product, the five-dimensional Hodge star,
the scalar constraint $S = 0$, and the equivalence between the five-dimensional Clifford Bogomolny
equation $*_5 (F \wedge F) = \pm \omega_5 D_A \phi$ and the radial first-order ODE system from
Section 2 of Chen and Pei (*Existence and uniqueness of generalized monopoles in six-dimensional
non-Abelian gauge theory*, `arXiv:1003.1441v1`), using only standard Lean axioms:

1. **Clifford 4-form wedge and 5D Hodge star**: symmetric wedge `cliffordWedge2` of a
   $\mathrm{Cl}_5$-valued 2-form and frame-independent 5D Hodge dual `hodgeStar4`.
2. **Hedgehog curvature evaluation**: vanishing of the scalar part $S = 0$
   (`scalarPart_cliffordWedge2_curvatureForm_eq_zero`) and radial-angular decomposition of
   $*_5 (F \wedge F)$ (`hodgeStar4_cliffordWedge2_curvatureForm_eq`).
3. **Bogomolny reduction**: pointwise equivalence `bogomolny_iff_radialODE` on
   $E_5 \setminus \{0\}$, plus consequences `bogomolny_of_isMonopoleBVP` and
   `antiBogomolny_of_isMonopoleBVP` for every solution of `IsMonopoleBVP`.

## Main declarations

- `Papers.«arxiv-1003.1441».cliffordWedge2`, `Papers.«arxiv-1003.1441».hodgeStar4`:
  4-form wedge product $F \wedge F$ and 5D Hodge star $*_5$.
- `Papers.«arxiv-1003.1441».scalarPart_cliffordWedge2_curvatureForm_eq_zero`:
  vanishing of the scalar constraint $S = 0$ on $E_5 \setminus \{0\}$.
- `Papers.«arxiv-1003.1441».hodgeStar4_cliffordWedge2_curvatureForm_eq`:
  explicit evaluation of $*_5 (F \wedge F)$ for the hedgehog curvature 2-form.
- `Papers.«arxiv-1003.1441».bogomolny_iff_radialODE`,
  `Papers.«arxiv-1003.1441».bogomolny_of_isMonopoleBVP`,
  `Papers.«arxiv-1003.1441».antiBogomolny_of_isMonopoleBVP`:
  equivalence with the radial ODE and satisfaction by solutions of `IsMonopoleBVP`.

## Source correspondence

- `main.tex:284-299` (`(2.7)`–`(2.8)`): `cliffordWedge2`, `hodgeStar4`,
  `scalarPart_cliffordWedge2_curvatureForm_eq_zero`, `bogomolny_of_isMonopoleBVP`,
  `antiBogomolny_of_isMonopoleBVP`.
- `main.tex:326-336` (`(2.12)`): `hodgeStar4_cliffordWedge2_curvatureForm_eq`,
  `bogomolny_iff_radialODE`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1003_1441

open exteriorPower
open scoped Papers.arxiv_1003_1441 RealInnerProductSpace

private lemma update_perm_fin4 [DecidableEq (Fin 4)] (w : Fin 4 → E5) (i : Fin 4) (z : E5)
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) :
    Function.update w i z (σ m) = if (m : ℕ) = (σ.symm i : ℕ) then z else w (σ m) := by
  by_cases hm : (m : ℕ) = (σ.symm i : ℕ)
  · have hσ : σ m = i := by rw [Fin.ext hm]; simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hσ, Function.update_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Function.update_of_ne]
    intro h; exact hm (congrArg Fin.val (σ.eq_symm_apply.mpr h))

/-- Symmetric Clifford 4-form wedge $F \wedge F$ of a $\mathrm{Cl}_5$-valued 2-form $F$. -/
noncomputable def cliffordWedge2 (F : E5 [⋀^Fin 2]→ₗ[ℝ] Cl5) : E5 [⋀^Fin 4]→ₗ[ℝ] Cl5 where
  toFun w := (1 / 4 : ℝ) • ∑ σ : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign σ : ℤ) • (F ![w (σ 0), w (σ 1)] * F ![w (σ 2), w (σ 3)])
  map_update_add' := by
    intro _ w i a b
    have ha0 : ∀ x y z : E5, F ![x + y, z] = F ![x, z] + F ![y, z] := fun x y z ↦ by
      simpa only [show ∀ t : E5, Function.update ![0, z] 0 t = ![t, z] from fun _ ↦ by
        ext k; fin_cases k <;> rfl] using F.map_update_add ![0, z] 0 x y
    have ha1 : ∀ x y z : E5, F ![x, y + z] = F ![x, y] + F ![x, z] := fun x y z ↦ by
      simpa only [show ∀ t : E5, Function.update ![x, 0] 1 t = ![x, t] from fun _ ↦ by
        ext k; fin_cases k <;> rfl] using F.map_update_add ![x, 0] 1 y z
    rw [← smul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← zsmul_add]; congr 1; simp only [update_perm_fin4]
    rcases hk : σ.symm i with ⟨n, hn⟩
    rcases n with _ | _ | _ | _ | n <;> first | omega | simp [ha0, ha1, add_mul, mul_add]
  map_update_smul' := by
    intro _ w i c a
    have hs0 : ∀ x y : E5, F ![c • x, y] = c • F ![x, y] := fun x y ↦ by
      simpa only [show ∀ t : E5, Function.update ![0, y] 0 t = ![t, y] from fun _ ↦ by
        ext k; fin_cases k <;> rfl] using F.map_update_smul ![0, y] 0 c x
    have hs1 : ∀ x y : E5, F ![x, c • y] = c • F ![x, y] := fun x y ↦ by
      simpa only [show ∀ t : E5, Function.update ![x, 0] 1 t = ![x, t] from fun _ ↦ by
        ext k; fin_cases k <;> rfl] using F.map_update_smul ![x, 0] 1 c y
    simp only [Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    suffices hprod : F ![Function.update w i (c • a) (σ 0), Function.update w i (c • a) (σ 1)] *
        F ![Function.update w i (c • a) (σ 2), Function.update w i (c • a) (σ 3)] =
        c • (F ![Function.update w i a (σ 0), Function.update w i a (σ 1)] *
          F ![Function.update w i a (σ 2), Function.update w i a (σ 3)]) by
      rw [hprod, RingHom.id_apply]; module
    simp only [update_perm_fin4]; rcases hk : σ.symm i with ⟨n, hn⟩
    rcases n with _ | _ | _ | _ | n <;>
      first | omega | simp [hs0, hs1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  map_eq_zero_of_eq' := by
    intro w i j hwij hij; let τ : Equiv.Perm (Fin 4) := Equiv.swap i j
    have hwτ : ∀ k : Fin 4, w (τ k) = w k := fun k ↦ by
      dsimp only [τ]; by_cases hki : k = i
      · rw [hki, Equiv.swap_apply_left, hwij]
      · by_cases hkj : k = j <;> simp [Equiv.swap_apply_of_ne_of_ne, hki, hkj, hwij]
    set S : Cl5 := ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) • (F ![w (σ 0), w (σ 1)] * F ![w (σ 2), w (σ 3)])
    have hS : S = -S := by
      symm; rw [← Finset.sum_neg_distrib]; refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
      change _ = (Equiv.Perm.sign (τ * σ) : ℤ) •
        (F ![w (τ (σ 0)), w (τ (σ 1))] * F ![w (τ (σ 2)), w (τ (σ 3))])
      simp only [hwτ, map_mul, τ, Equiv.Perm.sign_swap hij, Units.val_neg, neg_one_mul, neg_zsmul]
    simpa [S] using congrArg ((2⁻¹ : ℝ) • ·)
      (show (2 : ℝ) • S = 0 by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hS)

@[simp, grind =] lemma cliffordWedge2_apply (F : E5 [⋀^Fin 2]→ₗ[ℝ] Cl5) (w : Fin 4 → E5) :
    cliffordWedge2 F w = (1 / 4 : ℝ) • ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) • (F ![w (σ 0), w (σ 1)] * F ![w (σ 2), w (σ 3)]) := by rfl

/-- Frame-independent five-dimensional Hodge star $*_5$ sending a $\mathrm{Cl}_5$-valued 4-form
on `E5` to a $\mathrm{Cl}_5$-valued 1-form. -/
noncomputable def hodgeStar4 (Ω : E5 [⋀^Fin 4]→ₗ[ℝ] Cl5) : E5 →ₗ[ℝ] Cl5 :=
  (exteriorPower.alternatingMapLinearEquiv Ω).comp
    ((stdOrientation5.hodgeStar (by simp : 1 + 4 = Module.finrank ℝ E5)).toLinearMap.comp
      (exteriorPower.oneEquiv ℝ E5).symm.toLinearMap)

lemma hodgeStar4_def (Ω : E5 [⋀^Fin 4]→ₗ[ℝ] Cl5) :
    hodgeStar4 Ω = (exteriorPower.alternatingMapLinearEquiv Ω).comp
      ((stdOrientation5.hodgeStar (by simp : 1 + 4 = Module.finrank ℝ E5)).toLinearMap.comp
        (exteriorPower.oneEquiv ℝ E5).symm.toLinearMap) := by rfl

@[simp, grind =] lemma hodgeStar4_apply (Ω : E5 [⋀^Fin 4]→ₗ[ℝ] Cl5) (v : E5) :
    hodgeStar4 Ω v = exteriorPower.alternatingMapLinearEquiv Ω
      (stdOrientation5.hodgeStar (by simp : 1 + 4 = Module.finrank ℝ E5)
        ((exteriorPower.oneEquiv ℝ E5).symm v)) := by rfl

private noncomputable def prod4Cl5 (w : Fin 4 → E5) : Cl5 :=
  CliffordAlgebra.ι euclidQ5 (w 0) * CliffordAlgebra.ι euclidQ5 (w 1) *
    (CliffordAlgebra.ι euclidQ5 (w 2) * CliffordAlgebra.ι euclidQ5 (w 3))

private lemma prod4_ι_comp_perm {u : Fin 4 → E5}
    (hu : Pairwise fun i j ↦ ⟪u i, u j⟫ = 0) (σ : Equiv.Perm (Fin 4)) :
    prod4Cl5 (u ∘ σ) = (Equiv.Perm.sign σ : ℤ) • prod4Cl5 u := by
  let ho := fun {w : Fin 4 → E5} (hw : Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) {a b : Fin 4}
    (hab : a ≠ b) ↦ ι_mul_ι_comm_of_ortho (hw hab)
  have h01 : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
      prod4Cl5 (w ∘ Equiv.swap 0 1) = -prod4Cl5 w := fun {w} hw ↦ by
    dsimp only [prod4Cl5, Function.comp_apply]
    rw [show Equiv.swap (0 : Fin 4) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 4) 1 1 = 0 by
      decide, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide, show Equiv.swap (0 : Fin 4) 1 3 = 3 by
      decide, ho hw (by decide : (1 : Fin 4) ≠ 0)]; noncomm_ring
  have h12 : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
      prod4Cl5 (w ∘ Equiv.swap 1 2) = -prod4Cl5 w := fun {w} hw ↦ by
    dsimp only [prod4Cl5, Function.comp_apply]
    rw [show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 4) 2 1 = 2 by
      decide, show Equiv.swap (1 : Fin 4) 2 2 = 1 by decide, show Equiv.swap (1 : Fin 4) 2 3 = 3 by
      decide, ← mul_assoc, mul_assoc (CliffordAlgebra.ι euclidQ5 (w 0)),
      ho hw (by decide : (2 : Fin 4) ≠ 1)]; noncomm_ring
  have h23 : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
      prod4Cl5 (w ∘ Equiv.swap 2 3) = -prod4Cl5 w := fun {w} hw ↦ by
    dsimp only [prod4Cl5, Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (2 : Fin 4) 3 1 = 1 by
      decide, show Equiv.swap (2 : Fin 4) 3 2 = 3 by decide, show Equiv.swap (2 : Fin 4) 3 3 = 2 by
      decide, ho hw (by decide : (3 : Fin 4) ≠ 2)]; noncomm_ring
  have hpair : ∀ (τ : Equiv.Perm (Fin 4)) {w : Fin 4 → E5},
      (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) → Pairwise fun a b ↦ ⟪(w ∘ τ) a, (w ∘ τ) b⟫ = 0 :=
    fun τ {_} hw _ _ hab ↦ hw (τ.injective.ne hab)
  have h02 : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
      prod4Cl5 (w ∘ Equiv.swap 0 2) = -prod4Cl5 w := fun {w} hw ↦ by
    rw [show (w ∘ Equiv.swap (0 : Fin 4) 2) =
        (((w ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) from funext fun k ↦ by
      fin_cases k <;> rfl, h12 (hpair _ (hpair _ hw)), h01 (hpair _ hw), h12 hw, neg_neg]
  have h13 : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
      prod4Cl5 (w ∘ Equiv.swap 1 3) = -prod4Cl5 w := fun {w} hw ↦ by
    rw [show (w ∘ Equiv.swap (1 : Fin 4) 3) =
        (((w ∘ Equiv.swap 2 3) ∘ Equiv.swap 1 2) ∘ Equiv.swap 2 3) from funext fun k ↦ by
      fin_cases k <;> rfl, h23 (hpair _ (hpair _ hw)), h12 (hpair _ hw), h23 hw, neg_neg]
  have h03 : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
      prod4Cl5 (w ∘ Equiv.swap 0 3) = -prod4Cl5 w := fun {w} hw ↦ by
    rw [show (w ∘ Equiv.swap (0 : Fin 4) 3) =
        (((w ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) ∘ Equiv.swap 2 3) from funext fun k ↦ by
      fin_cases k <;> rfl, h23 (hpair _ (hpair _ hw)), h02 (hpair _ hw), h23 hw, neg_neg]
  have hneg : ∀ {w : Fin 4 → E5}, (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) → ∀ i j : Fin 4, i ≠ j →
      prod4Cl5 (w ∘ Equiv.swap i j) = -prod4Cl5 w := fun hw i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact h01 hw
    · exact h02 hw
    · exact h03 hw
    · rw [Equiv.swap_comm]; exact h01 hw
    · exact h12 hw
    · exact h13 hw
    · rw [Equiv.swap_comm]; exact h02 hw
    · rw [Equiv.swap_comm]; exact h12 hw
    · exact h23 hw
    · rw [Equiv.swap_comm]; exact h03 hw
    · rw [Equiv.swap_comm]; exact h13 hw
    · rw [Equiv.swap_comm]; exact h23 hw
  suffices key : ∀ (τ : Equiv.Perm (Fin 4)) (w : Fin 4 → E5),
      (Pairwise fun a b ↦ ⟪w a, w b⟫ = 0) →
        prod4Cl5 (w ∘ (τ⁻¹ : Equiv.Perm (Fin 4))) = (Equiv.Perm.sign τ⁻¹ : ℤ) • prod4Cl5 w by
    simpa using key σ⁻¹ u hu
  intro τ; refine Equiv.Perm.swap_induction_on τ (fun _ _ ↦ by simp) fun f i j hij ih w hw ↦ ?_
  rw [mul_inv_rev, Equiv.swap_inv,
    show w ∘ ⇑(f⁻¹ * Equiv.swap i j) = (w ∘ ⇑f⁻¹) ∘ ⇑(Equiv.swap i j) from rfl,
    hneg (hpair _ hw) i j hij, ih w hw, map_mul, Equiv.Perm.sign_swap hij]; simp

private lemma basis_compl_singleton_eq_prod4 (b : OrthonormalBasis (Fin 5) ℝ E5) (a : Fin 5) :
    CliffordAlgebra.basis euclidQ5 b.toBasis ({a}ᶜ : Finset (Fin 5)) =
      prod4Cl5 (b ∘ a.succAbove) := by
  have hb := euclidQ5_isOrthoᵢ_of_orthonormalBasis b
  have hset : ({a}ᶜ : Finset (Fin 5)) = insert (a.succAbove 0) (insert (a.succAbove 1)
      (insert (a.succAbove 2) (insert (a.succAbove 3) ∅))) := by
    ext i; rw [Finset.mem_compl, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    refine ⟨fun hia ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> exact a.succAbove_ne _⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hia; fin_cases k <;> simp
  have hlt : ∀ {p q : Fin 4}, p < q → a.succAbove p < a.succAbove q := (a.strictMono_succAbove ·)
  rw [hset,
    CliffordAlgebra.basis_insert_of_forall_lt hb (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      rintro _ (rfl | rfl | rfl) <;> exact hlt (by decide)),
    CliffordAlgebra.basis_insert_of_forall_lt hb (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      rintro _ (rfl | rfl) <;> exact hlt (by decide)),
    CliffordAlgebra.basis_insert_of_forall_lt hb (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      rintro _ rfl; exact hlt (by decide)),
    CliffordAlgebra.basis_insert_of_forall_lt hb (by simp), CliffordAlgebra.basis_empty, mul_one]
  simp [prod4Cl5, mul_assoc]

private lemma cliffordWedge2_curvatureForm_succAbove {g k' : ℝ} {K : ℝ → ℝ} {x : E5}
    (hx : x ≠ 0) (hg : g ≠ 0) (hK : HasDerivAt K k' ‖x‖)
    {b : OrthonormalBasis (Fin 5) ℝ E5} (hb0 : b 0 = (‖x‖⁻¹ : ℝ) • x) (a : Fin 5) :
    cliffordWedge2 (curvatureForm g K x) (b ∘ a.succAbove) =
      (if a = 0 then (3 * (1 - K ‖x‖ ^ 2) ^ 2) / (2 * g ^ 2 * ‖x‖ ^ 4)
        else -((3 * (1 - K ‖x‖ ^ 2) * k') / (2 * g ^ 2 * ‖x‖ ^ 3))) •
        CliffordAlgebra.basis euclidQ5 b.toBasis ({a}ᶜ : Finset (Fin 5)) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let α : ℝ := (1 - K ‖x‖ ^ 2) / (2 * g * ‖x‖ ^ 2); let β : ℝ := -(k' / (2 * g * ‖x‖))
  have he : hedgehogUnit x = CliffordAlgebra.ι euclidQ5 (b 0) := by simp [hedgehogUnit_apply, hb0]
  have hF : ∀ p q : Fin 5, p ≠ q → curvatureForm g K x ![b p, b q] =
      (if p = 0 ∨ q = 0 then β else α) •
        (CliffordAlgebra.ι euclidQ5 (b p) * CliffordAlgebra.ι euclidQ5 (b q)) := fun p q hpq ↦ by
    rw [curvatureForm_eq hx hg hK]; by_cases hp0 : p = 0
    · subst hp0; have hq0 : q ≠ 0 := hpq.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, deForm_basis_zero hb0, zero_mul,
        mul_zero, sub_self, smul_zero, zero_sub, drForm_basis_zero hb0, drForm_basis_ne hb0 hq0,
        one_smul, zero_smul, sub_zero, he, deForm_basis_ne hx hb0 hq0, Algebra.mul_smul_comm,
        smul_smul, ← neg_smul]; congr 1; dsimp only [β]; field_simp
    · by_cases hq0 : q = 0
      · subst hq0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, deForm_basis_zero hb0, zero_mul,
          mul_zero, sub_self, smul_zero, zero_sub, drForm_basis_zero hb0, drForm_basis_ne hb0 hp0,
          zero_smul, one_smul, zero_sub, mul_neg, smul_neg, neg_neg, he, deForm_basis_ne hx hb0 hp0,
          Algebra.mul_smul_comm, smul_smul,
          ι_mul_ι_comm_of_ortho (b.orthonormal.2 (Ne.symm hp0)), smul_neg, ← neg_smul]
        congr 1; dsimp only [β]; field_simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (h.elim hp0 hq0).elim, drForm_basis_ne hb0 hp0,
          drForm_basis_ne hb0 hq0]
        simp only [zero_smul, sub_self, mul_zero, smul_zero, sub_zero]
        rw [deForm_basis_ne hx hb0 hp0, deForm_basis_ne hx hb0 hq0, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          smul_smul, ← smul_sub, ι_mul_ι_comm_of_ortho (b.orthonormal.2 hpq.symm), sub_neg_eq_add,
          ← two_smul ℝ, smul_smul, smul_smul]; congr 1; dsimp only [α]; field_simp; ring
  have hu_ortho : Pairwise fun i j : Fin 4 ↦ ⟪(b ∘ a.succAbove) i, (b ∘ a.succAbove) j⟫ = 0 :=
    fun _ _ hij ↦ b.orthonormal.2 (a.succAbove_right_injective.ne hij)
  rw [cliffordWedge2_apply, basis_compl_singleton_eq_prod4 b a]
  have hterm : ∀ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
      (curvatureForm g K x ![b (a.succAbove (σ 0)), b (a.succAbove (σ 1))] *
        curvatureForm g K x ![b (a.succAbove (σ 2)), b (a.succAbove (σ 3))]) =
      (if a = 0 then α ^ 2 else α * β) • prod4Cl5 (b ∘ a.succAbove) := fun σ ↦ by
    have h01 : a.succAbove (σ 0) ≠ a.succAbove (σ 1) :=
      a.succAbove_right_injective.ne (σ.injective.ne (by decide))
    have h23 : a.succAbove (σ 2) ≠ a.succAbove (σ 3) :=
      a.succAbove_right_injective.ne (σ.injective.ne (by decide))
    have hsign2 : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hF _ _ h01, hF _ _ h23, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show CliffordAlgebra.ι euclidQ5 (b (a.succAbove (σ 0))) *
        CliffordAlgebra.ι euclidQ5 (b (a.succAbove (σ 1))) *
        (CliffordAlgebra.ι euclidQ5 (b (a.succAbove (σ 2))) *
          CliffordAlgebra.ι euclidQ5 (b (a.succAbove (σ 3)))) =
        prod4Cl5 ((b ∘ a.succAbove) ∘ σ) from rfl,
      prod4_ι_comp_perm hu_ortho σ, smul_comm _ (Equiv.Perm.sign σ : ℤ), ← mul_smul, hsign2,
      one_smul]
    congr 1; by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte, Fin.succAbove_zero, Fin.succ_ne_zero, or_self]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      obtain ⟨m0, hm0⟩ := Fin.exists_succAbove_eq_iff.mpr (Ne.symm ha0)
      have hinj : ∀ m : Fin 4, a.succAbove (σ m) = 0 ↔ m = σ.symm m0 := fun m ↦ by
        rw [← hm0, a.succAbove_right_injective.eq_iff, σ.eq_symm_apply]
      simp only [hinj]; generalize σ.symm m0 = k; fin_cases k <;> simp <;> ring
  simp only [Function.comp_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; rw [← mul_assoc, show (1 / 4 : ℝ) * ((Nat.factorial 4 : ℕ) : ℝ) = 6 by
    norm_num [Nat.factorial]]
  split_ifs with ha0 <;> (dsimp only [α, β]; field_simp; ring)

private lemma hodgeStar4_apply_basis (Ω : E5 [⋀^Fin 4]→ₗ[ℝ] Cl5)
    {b : OrthonormalBasis (Fin 5) ℝ E5} (hb : b.toBasis.orientation = stdOrientation5)
    (a : Fin 5) :
    hodgeStar4 Ω (b a) =
      Set.powersetCard.sign (⟨{a}, Finset.card_singleton a⟩ : Set.powersetCard (Fin 5) 1) •
        Ω (b ∘ a.succAbove) := by
  let s1 : Set.powersetCard (Fin 5) 1 := ⟨{a}, Finset.card_singleton a⟩
  have hone : (exteriorPower.oneEquiv ℝ E5).symm (b a) = b.toBasis.exteriorPower 1 s1 := by
    apply (exteriorPower.oneEquiv ℝ E5).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.oneEquiv_ιMulti]
    simp [Finset.mem_singleton.mp
      ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s1 _).mp ⟨0, rfl⟩)]
  have hcompl : Set.powersetCard.compl (by decide : 4 + 1 = Fintype.card (Fin 5)) s1 =
      Set.powersetCard.ofFinEmbEquiv a.succAboveOrderEmb := by
    apply Subtype.ext; ext i
    change i ∈ ({a}ᶜ : Finset (Fin 5)) ↔ i ∈ (Set.powersetCard.ofFinEmbEquiv a.succAboveOrderEmb)
    rw [Finset.mem_compl, Finset.mem_singleton,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem, Equiv.symm_apply_apply]
    exact Fin.exists_succAbove_eq_iff.symm
  rw [hodgeStar4_apply, hone, stdOrientation5.hodgeStar_basis b hb (by simp) s1, hcompl,
    Units.smul_def, map_zsmul, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    Equiv.symm_apply_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    ← Units.smul_def]; rfl

private lemma sign_singleton_smul_basis_compl {b : OrthonormalBasis (Fin 5) ℝ E5}
    (hb : b.toBasis.orientation = stdOrientation5) (a : Fin 5) :
    Set.powersetCard.sign (⟨{a}, Finset.card_singleton a⟩ : Set.powersetCard (Fin 5) 1) •
      CliffordAlgebra.basis euclidQ5 b.toBasis ({a}ᶜ : Finset (Fin 5)) =
      vol5 * CliffordAlgebra.ι euclidQ5 (b a) := by
  let s1 : Set.powersetCard (Fin 5) 1 := ⟨{a}, Finset.card_singleton a⟩
  let t4 : Set.powersetCard (Fin 5) 4 :=
    Set.powersetCard.compl (by decide : 4 + 1 = Fintype.card (Fin 5)) s1
  have hdisj : Disjoint s1.val t4.val := disjoint_compl_right
  have hunion : (Set.powersetCard.disjUnion hdisj : Finset (Fin 5)) = Finset.univ := by
    ext i; simp [s1, t4]
  have hbo := euclidQ5_isOrthoᵢ_of_orthonormalBasis b
  have hs1 : CliffordAlgebra.basis euclidQ5 b.toBasis s1.val = CliffordAlgebra.ι euclidQ5 (b a) :=
    by rw [CliffordAlgebra.basis_eq_prod_map_sort hbo]; simp [s1]
  have huniv : CliffordAlgebra.basis euclidQ5 b.toBasis Finset.univ = vol5 := by
    rw [vol5_def, CliffordAlgebra.volumeElement_eq_basis stdOrientation5 b hb]
  have hmul := CliffordAlgebra.basis_mul_basis_of_disjoint (Q := euclidQ5) hbo (s := s1) (t := t4)
    hdisj
  rw [← Set.powersetCard.sign_eq_permOfDisjoint_sign (by decide : 1 + 4 = Fintype.card (Fin 5))
    s1 t4 hdisj, hs1, hunion, huniv] at hmul
  have hsq : CliffordAlgebra.ι euclidQ5 (b a) * CliffordAlgebra.ι euclidQ5 (b a) = 1 := by
    rw [ι_mul_self_euclidQ5, b.orthonormal.1 a, one_pow, one_smul]
  have hleft := congrArg (CliffordAlgebra.ι euclidQ5 (b a) * ·) hmul
  rw [← mul_assoc, hsq, one_mul, mul_smul_comm, ← vol5_comm] at hleft
  have h2 := congrArg (Set.powersetCard.sign s1 • ·) hleft.symm
  rw [smul_smul, Int.units_mul_self, one_smul] at h2; exact h2.symm

/-- Scalar constraint $S = 0$: the Clifford 4-form wedge $F \wedge F$ of the hedgehog curvature
has zero scalar part everywhere on $E_5 \setminus \{0\}$. -/
theorem scalarPart_cliffordWedge2_curvatureForm_eq_zero {g k' : ℝ} {K : ℝ → ℝ} {x : E5}
    (hx : x ≠ 0) (hg : g ≠ 0) (hK : HasDerivAt K k' ‖x‖) (w : Fin 4 → E5) :
    cliffordScalarPart (cliffordWedge2 (curvatureForm g K x) w) = 0 := by
  obtain ⟨b, hb0, _⟩ := exists_oriented_orthonormalBasis_zero_eq hx
  let L : ⋀[ℝ]^4 E5 →ₗ[ℝ] ℝ := cliffordScalarPart.comp (exteriorPower.alternatingMapLinearEquiv
    (cliffordWedge2 (curvatureForm g K x)))
  have hL0 : L = 0 := (b.toBasis.exteriorPower 4).ext fun t ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
      (show (t.valᶜ : Finset (Fin 5)).card = 1 by rw [Finset.card_compl, Fintype.card_fin, t.prop])
    have ht : t = Set.powersetCard.ofFinEmbEquiv a.succAboveOrderEmb := by
      apply Subtype.ext; ext i
      have hi : i ∈ t.val ↔ i ≠ a := by rw [← Finset.notMem_compl, ha, Finset.mem_singleton]
      change i ∈ t.val ↔ i ∈ (Set.powersetCard.ofFinEmbEquiv a.succAboveOrderEmb)
      rw [hi, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem, Equiv.symm_apply_apply]
      exact Fin.exists_succAbove_eq_iff.symm
    change cliffordScalarPart (exteriorPower.alternatingMapLinearEquiv
      (cliffordWedge2 (curvatureForm g K x)) (b.toBasis.exteriorPower 4 t)) = 0
    rw [ht, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change cliffordScalarPart (cliffordWedge2 (curvatureForm g K x) (b ∘ a.succAbove)) = 0
    rw [cliffordWedge2_curvatureForm_succAbove hx hg hK hb0 a, map_smul, cliffordScalarPart_apply,
      ← CliffordAlgebra.basis_repr_empty b.toBasis, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h ↦ by have hc := congrArg Finset.card h.symm; simp at hc),
      smul_zero]
  rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
    (cliffordWedge2 (curvatureForm g K x)) w]
  exact LinearMap.congr_fun hL0 (exteriorPower.ιMulti ℝ 4 w)

/-- Explicit evaluation of $*_5 (F \wedge F)$ for the hedgehog curvature 2-form. -/
theorem hodgeStar4_cliffordWedge2_curvatureForm_eq {g k' : ℝ} {K : ℝ → ℝ} {x : E5}
    (hx : x ≠ 0) (hg : g ≠ 0) (hK : HasDerivAt K k' ‖x‖) (v : E5) :
    hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v =
      vol5 *
        ((((3 * (1 - K ‖x‖ ^ 2) ^ 2) / (2 * g ^ 2 * ‖x‖ ^ 4)) * drForm x v) • hedgehogUnit x -
          ((3 * (1 - K ‖x‖ ^ 2) * k') / (2 * g ^ 2 * ‖x‖ ^ 2)) • deForm x v) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  obtain ⟨b, hb0, hbo⟩ := exists_oriented_orthonormalBasis_zero_eq hx
  let RHS : E5 →ₗ[ℝ] Cl5 :=
    { toFun := fun w ↦ vol5 *
        ((((3 * (1 - K ‖x‖ ^ 2) ^ 2) / (2 * g ^ 2 * ‖x‖ ^ 4)) * drForm x w) • hedgehogUnit x -
          ((3 * (1 - K ‖x‖ ^ 2) * k') / (2 * g ^ 2 * ‖x‖ ^ 2)) • deForm x w)
      map_add' := fun _ _ ↦ by simp only [map_add, mul_add, add_smul, smul_add, mul_sub]; abel
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, smul_eq_mul, mul_sub, Algebra.mul_smul_comm, smul_sub, smul_smul,
          RingHom.id_apply]; congr 1 <;> congr 1 <;> ring }
  change hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v = RHS v
  refine LinearMap.congr_fun (b.toBasis.ext fun a ↦ ?_) v
  rw [OrthonormalBasis.coe_toBasis, hodgeStar4_apply_basis _ hbo a,
    cliffordWedge2_curvatureForm_succAbove hx hg hK hb0 a, smul_comm,
    sign_singleton_smul_basis_compl hbo a, ← Algebra.mul_smul_comm]
  dsimp only [RHS, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha0 : a = 0
  · subst ha0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, drForm_basis_zero hb0, deForm_basis_zero hb0,
      show hedgehogUnit x = CliffordAlgebra.ι euclidQ5 (b 0) by simp [hedgehogUnit_apply, hb0],
      mul_one, smul_zero, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0, drForm_basis_ne hb0 ha0,
      deForm_basis_ne hx hb0 ha0, mul_zero, zero_smul, zero_sub, smul_smul, ← neg_smul]
    congr 2; field_simp

/-- Equivalence between the 5D Clifford Bogomolny equation $*_5 (F \wedge F) = \omega_5 D_A \phi$
at $x \neq 0$ and the radial first-order ODE system. -/
theorem bogomolny_iff_radialODE {g H₀ k' u' : ℝ} {K U : ℝ → ℝ} {x : E5}
    (hx : x ≠ 0) (hg : 0 < g) (hH : 0 < H₀)
    (hK : HasDerivAt K k' ‖x‖) (hU : HasDerivAt U u' ‖x‖) :
    (∀ v : E5,
      hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v =
        vol5 * covDerivHiggs g H₀ K U x v) ↔
      (K ‖x‖ * U ‖x‖ = -((1 - K ‖x‖ ^ 2) / (monopoleScale g H₀ ^ 3 * ‖x‖ ^ 2)) * k' ∧
        u' = (1 - K ‖x‖ ^ 2) ^ 2 / (monopoleScale g H₀ ^ 3 * ‖x‖ ^ 4)) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hg0 : g ≠ 0 := hg.ne'; have hH0 : H₀ ≠ 0 := hH.ne'
  have ha3 : monopoleScale g H₀ ^ 3 = (2 * g ^ 2 / 3) * H₀ := monopoleScale_pow_three hg hH
  obtain ⟨b, hb0, _⟩ := exists_oriented_orthonormalBasis_zero_eq hx
  have hscalar_inj : ∀ {c₁ c₂ : ℝ} (i : Fin 5),
      c₁ • CliffordAlgebra.ι euclidQ5 (b i) = c₂ • CliffordAlgebra.ι euclidQ5 (b i) → c₁ = c₂ :=
    fun i heq ↦ by
      have hγ : CliffordAlgebra.ι euclidQ5 (b i) ≠ 0 := fun h0 ↦ by
        have hsq := ι_mul_self_euclidQ5 (b i)
        rw [h0, zero_mul, b.orthonormal.1 i, one_pow, one_smul] at hsq; exact zero_ne_one hsq
      exact sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact heq)).resolve_right hγ)
  constructor
  · intro hbog
    have h_v : ∀ v : E5,
        (((3 * (1 - K ‖x‖ ^ 2) ^ 2) / (2 * g ^ 2 * ‖x‖ ^ 4)) * drForm x v) • hedgehogUnit x -
          ((3 * (1 - K ‖x‖ ^ 2) * k') / (2 * g ^ 2 * ‖x‖ ^ 2)) • deForm x v =
        H₀ • ((K ‖x‖ * U ‖x‖) • deForm x v + (u' * drForm x v) • hedgehogUnit x) := fun v ↦ by
      have hv := congrArg (vol5 * ·) (hbog v)
      rw [hodgeStar4_cliffordWedge2_curvatureForm_eq hx hg0 hK v, covDerivHiggs_eq hx hg0 hU v,
        ← mul_assoc, ← mul_assoc, vol5_sq, one_mul, one_mul] at hv; exact hv
    constructor
    · have hb1 := h_v (b 1)
      rw [drForm_basis_ne hb0 (by decide : (1 : Fin 5) ≠ 0),
        deForm_basis_ne hx hb0 (by decide : (1 : Fin 5) ≠ 0)] at hb1
      simp only [mul_zero, zero_smul, zero_sub, add_zero, smul_smul, ← neg_smul] at hb1
      have hmul := congrArg (· * ‖x‖) (hscalar_inj 1 hb1); rw [ha3]; field_simp at hmul ⊢; linarith
    · have hb0_eq := h_v (b 0)
      rw [drForm_basis_zero hb0, deForm_basis_zero hb0,
        show hedgehogUnit x = CliffordAlgebra.ι euclidQ5 (b 0) by simp [hedgehogUnit_apply, hb0]]
        at hb0_eq
      simp only [mul_one, smul_zero, sub_zero, zero_add, smul_smul] at hb0_eq
      have hc0 := hscalar_inj 0 hb0_eq; rw [ha3]; field_simp at hc0 ⊢; linarith
  · rintro ⟨hKU, hu⟩ v
    rw [hodgeStar4_cliffordWedge2_curvatureForm_eq hx hg0 hK v, covDerivHiggs_eq hx hg0 hU v]
    congr 1; rw [hKU, hu, ha3, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul,
      show -(3 * (1 - K ‖x‖ ^ 2) * k' / (2 * g ^ 2 * ‖x‖ ^ 2)) =
        H₀ * (-((1 - K ‖x‖ ^ 2) / (2 * g ^ 2 / 3 * H₀ * ‖x‖ ^ 2)) * k') by field_simp,
      show 3 * (1 - K ‖x‖ ^ 2) ^ 2 / (2 * g ^ 2 * ‖x‖ ^ 4) * drForm x v =
        H₀ * ((1 - K ‖x‖ ^ 2) ^ 2 / (2 * g ^ 2 / 3 * H₀ * ‖x‖ ^ 4) * drForm x v) by field_simp,
      add_comm]

/-- Every radial BVP solution `(K, U)` of `IsMonopoleBVP g H₀ K U` satisfies the 5D scalar
constraint $S = 0$ and Bogomolny equation $*_5 (F \wedge F) = \omega_5 D_A \phi$ on
$E_5 \setminus \{0\}$. -/
theorem bogomolny_of_isMonopoleBVP {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U)
    {x : E5} (hx : x ≠ 0) :
    (∀ w : Fin 4 → E5, cliffordScalarPart (cliffordWedge2 (curvatureForm g K x) w) = 0) ∧
      (∀ v : E5,
        hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v =
          vol5 * covDerivHiggs g H₀ K U x v) := by
  obtain ⟨_, _, hderiv, hode, -, -, -, -⟩ := hBVP
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx; obtain ⟨hK, hU⟩ := hderiv ‖x‖ hr
  exact ⟨scalarPart_cliffordWedge2_curvatureForm_eq_zero hx hg.ne' hK,
    (bogomolny_iff_radialODE hx hg hH hK hU).mpr (hode ‖x‖ hr)⟩

/-- Sign-reversed anti-monopole Bogomolny identity under $U \mapsto -U$. -/
theorem antiBogomolny_of_isMonopoleBVP {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U)
    {x : E5} (hx : x ≠ 0) (v : E5) :
    hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v =
      -(vol5 * covDerivHiggs g H₀ K (-U) x v) := by
  obtain ⟨_, _, hderiv, hode, -, -, -, -⟩ := hBVP
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx; obtain ⟨hK, hU⟩ := hderiv ‖x‖ hr
  rw [(bogomolny_iff_radialODE hx hg hH hK hU).mpr (hode ‖x‖ hr) v,
    covDerivHiggs_eq hx hg.ne' hU v, covDerivHiggs_eq hx hg.ne' hU.neg v]
  simp only [Pi.neg_apply, neg_mul, neg_smul, smul_add, smul_neg, mul_add, mul_neg]; abel

end Papers.arxiv_1003_1441
