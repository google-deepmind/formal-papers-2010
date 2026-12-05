module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. N. Zhelyabin, "New Examples of Simple
   Jordan Superalgebras over an Arbitrary Field of Characteristic Zero", arXiv:1007.2772 (v1),
   https://arxiv.org/abs/1007.2772. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Ideal
public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.Prod

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Coordinate Curve Algebra and Differential Simplicity of `Γ` and `A`

This module constructs the affine curve coordinate algebra
$\Gamma = F[x, y] / (x^2 + y^4 - 1)$, its induced derivation
$D = 2 y^3 \frac{\partial}{\partial x} - x \frac{\partial}{\partial y}$, and the even subalgebra
$A = F\langle 1, y^2, x y \rangle$, proving all structural decomposition and differential simplicity
results for $(\Gamma, D)$ and $(A, D)$ in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-1007.2772».CurveAlg`, `Papers.«arxiv-1007.2772».curveDeriv`,
  `Papers.«arxiv-1007.2772».curveDecomp`: the quotient algebra
  $\Gamma = F[x, y] / (x^2 + y^4 - 1)$, its induced derivation $D$, and its canonical $F$-linear
  decomposition $\Gamma \simeq_F F[y] \oplus x F[y]$.
- `Papers.«arxiv-1007.2772».isSimpleDifferentialRing_curveDeriv`,
  `Papers.«arxiv-1007.2772».isDomain_curveAlg`: differential simplicity of
  $(\Gamma, D)$ over any field $F$ of characteristic zero, and the resulting integral domain
  structure on $\Gamma$.
- `Papers.«arxiv-1007.2772».evenCurveSubalg`, `Papers.«arxiv-1007.2772».subalgDeriv`,
  `Papers.«arxiv-1007.2772».evenCurveDecomp`, `Papers.«arxiv-1007.2772».evenCurveBasis`,
  `Papers.«arxiv-1007.2772».isSimpleDifferentialRing_subalgDeriv`,
  `Papers.«arxiv-1007.2772».isDomain_evenCurveSubalg`: the $D$-invariant subalgebra
  $A = F\langle 1, y^2, x y \rangle \subseteq \Gamma$, its restricted derivation, its decomposition
  $A \simeq_F F[y^2] \oplus x y F[y^2]$ and explicit $F$-linear basis
  $\{1, y^{2i}, x y^{2i-1} \mid i \ge 1\}$, differential simplicity of $(A, D)$ in
  characteristic zero, and the resulting integral domain structure on $A$.

## Source correspondence

- Coordinate algebra $\Gamma$ and derivation $D$: `polyX`, `polyY`, `curvePoly`, `polyDeriv`,
  `polyDeriv_curvePoly`, `isDifferential_span_curvePoly`, `CurveAlg`, `curveMk`, `xElem`, `yElem`,
  `xElem_sq`, `curveDeriv`, `curveDecomp`.
- Differential simplicity of $(\Gamma, D)$ and integral domain structure (Section 1):
  `isSimpleDifferentialRing_curveDeriv`, `isDomain_curveAlg`.
- Even subalgebra $A = F\langle 1, y^2, x y \rangle$ and basis: `evenCurveSubalg`,
  `evenCurveSubalg_eq_adjoin_one`, `curveDeriv_mem_evenCurveSubalg`, `subalgDeriv`,
  `mem_evenCurveSubalg_iff`, `evenCurveDecomp`, `evenCurveBasis`.
- Differential simplicity of $(A, D)$ and integral domain structure (Section 1):
  `isSimpleDifferentialRing_subalgDeriv`, `isDomain_evenCurveSubalg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1007_2772

open Polynomial

/-! ### Bivariate polynomial ring, curve quotient `Γ`, and induced derivation `D` -/

section CurveConstruction

variable (F : Type*) [CommRing F]

/-- First coordinate indeterminate $x = X_0$ in the bivariate polynomial algebra $F[x, y]$. -/
noncomputable abbrev polyX : MvPolynomial (Fin 2) F := MvPolynomial.X 0

/-- Second coordinate indeterminate $y = X_1$ in the bivariate polynomial algebra $F[x, y]$. -/
noncomputable abbrev polyY : MvPolynomial (Fin 2) F := MvPolynomial.X 1

/-- Defining polynomial $f(x, y) = x^2 + y^4 - 1 \in F[x, y]$. -/
noncomputable def curvePoly : MvPolynomial (Fin 2) F :=
  polyX F ^ 2 + polyY F ^ 4 - 1

/-- Definitional unfolding of `curvePoly`. -/
theorem curvePoly_def : curvePoly F = polyX F ^ 2 + polyY F ^ 4 - 1 := by rfl

/-- The $F$-derivation $D = 2 y^3 \frac{\partial}{\partial x} - x \frac{\partial}{\partial y}$ on
$F[x, y]$. -/
noncomputable def polyDeriv : Derivation F (MvPolynomial (Fin 2) F) (MvPolynomial (Fin 2) F) :=
  (2 * polyY F ^ 3) • MvPolynomial.pderiv (0 : Fin 2) -
    polyX F • MvPolynomial.pderiv (1 : Fin 2)

/-- Definitional unfolding of `polyDeriv`. -/
theorem polyDeriv_def :
    polyDeriv F =
      (2 * polyY F ^ 3) • MvPolynomial.pderiv (0 : Fin 2) -
        polyX F • MvPolynomial.pderiv (1 : Fin 2) := by rfl

/-- Evaluation of `polyDeriv` on $x$ gives $2 y^3$. -/
@[simp, grind =]
theorem polyDeriv_polyX : polyDeriv F (polyX F) = 2 * polyY F ^ 3 := by
  simp [polyDeriv, polyX, polyY]

/-- Evaluation of `polyDeriv` on $y$ gives $-x$. -/
@[simp, grind =]
theorem polyDeriv_polyY : polyDeriv F (polyY F) = -polyX F := by
  simp [polyDeriv, polyX, polyY]

/-- The defining polynomial $f(x, y) = x^2 + y^4 - 1$ is annihilated by `polyDeriv`. -/
@[simp]
theorem polyDeriv_curvePoly : polyDeriv F (curvePoly F) = 0 := by
  rw [curvePoly, map_sub, map_add, Derivation.map_one_eq_zero, sub_zero,
    Derivation.leibniz_pow, Derivation.leibniz_pow, polyDeriv_polyX, polyDeriv_polyY]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The principal ideal $(x^2 + y^4 - 1) \subseteq F[x, y]$ is differential under `polyDeriv`. -/
theorem isDifferential_span_curvePoly :
    (Ideal.span {curvePoly F}).IsDifferential (polyDeriv F) :=
  Ideal.isDifferential_span_singleton_of_apply_eq_zero (polyDeriv_curvePoly F)

/-- The coordinate curve algebra $\Gamma = F[x, y] / (x^2 + y^4 - 1)$. -/
abbrev CurveAlg : Type _ :=
  MvPolynomial (Fin 2) F ⧸ Ideal.span {curvePoly F}

/-- Canonical quotient $F$-algebra homomorphism $F[x, y] \to \Gamma$. -/
noncomputable def curveMk : MvPolynomial (Fin 2) F →ₐ[F] CurveAlg F :=
  Ideal.Quotient.mkₐ F (Ideal.span {curvePoly F})

/-- Definitional unfolding of `curveMk`. -/
theorem curveMk_def : curveMk F = Ideal.Quotient.mkₐ F (Ideal.span {curvePoly F}) := by rfl

/-- Canonical image of $x$ in $\Gamma = F[x, y] / (x^2 + y^4 - 1)$. -/
noncomputable def xElem : CurveAlg F := curveMk F (polyX F)

/-- Definitional unfolding of `xElem`. -/
theorem xElem_def : xElem F = curveMk F (polyX F) := by rfl

/-- Canonical image of $y$ in $\Gamma = F[x, y] / (x^2 + y^4 - 1)$. -/
noncomputable def yElem : CurveAlg F := curveMk F (polyY F)

/-- Definitional unfolding of `yElem`. -/
theorem yElem_def : yElem F = curveMk F (polyY F) := by rfl

/-- In $\Gamma$, the generators satisfy $x^2 + y^4 = 1$. -/
theorem xElem_sq_add_yElem_pow_four : xElem F ^ 2 + yElem F ^ 4 = 1 := by
  have h0 : curveMk F (polyX F ^ 2 + polyY F ^ 4 - 1) = 0 := by
    rw [← curvePoly_def, curveMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [map_sub, map_add, map_pow, map_pow, map_one, sub_eq_zero] at h0
  exact h0

/-- Fundamental relation $x^2 = 1 - y^4$ in $\Gamma$. -/
@[simp, grind =]
theorem xElem_sq : xElem F ^ 2 = 1 - yElem F ^ 4 :=
  eq_sub_of_add_eq (xElem_sq_add_yElem_pow_four F)

/-- Product form $x \cdot x = 1 - y^4$ in $\Gamma$. -/
@[simp]
theorem xElem_mul_xElem : xElem F * xElem F = 1 - yElem F ^ 4 := by
  rw [← sq, xElem_sq]

/-- The induced $F$-derivation $D$ on $\Gamma = F[x, y] / (x^2 + y^4 - 1)$. -/
noncomputable def curveDeriv : Derivation F (CurveAlg F) (CurveAlg F) :=
  (polyDeriv F).quotient (Ideal.span {curvePoly F}) (isDifferential_span_curvePoly F)

/-- Definitional unfolding of `curveDeriv`. -/
theorem curveDeriv_def :
    curveDeriv F =
      (polyDeriv F).quotient (Ideal.span {curvePoly F}) (isDifferential_span_curvePoly F) := by rfl

/-- Evaluation of `curveDeriv` on `curveMk F p` descends `polyDeriv F p`. -/
@[simp, grind =]
theorem curveDeriv_curveMk (p : MvPolynomial (Fin 2) F) :
    curveDeriv F (curveMk F p) = curveMk F (polyDeriv F p) :=
  (polyDeriv F).quotient_mkₐ (Ideal.span {curvePoly F}) (isDifferential_span_curvePoly F) p

/-- In $\Gamma$, $D(x) = 2 y^3$. -/
@[simp, grind =]
theorem curveDeriv_xElem : curveDeriv F (xElem F) = 2 * yElem F ^ 3 := by
  rw [xElem, curveDeriv_curveMk, polyDeriv_polyX, map_mul, map_ofNat, map_pow, yElem]

/-- In $\Gamma$, $D(y) = -x$. -/
@[simp, grind =]
theorem curveDeriv_yElem : curveDeriv F (yElem F) = -xElem F := by
  rw [yElem, curveDeriv_curveMk, polyDeriv_polyY, map_neg, xElem]

/-- Chain rule for polynomials in $y$: $D(p(y)) = -x p'(y)$ for every $p \in F[X]$. -/
@[grind =]
theorem curveDeriv_aeval_yElem (p : F[X]) :
    curveDeriv F (aeval (yElem F) p) = -xElem F * aeval (yElem F) p.derivative := by
  rw [Derivation.map_aeval, curveDeriv_yElem, smul_eq_mul, mul_comm]

/-- Auxiliary quadratic $F[X]$-algebra $F[X][t] / (t^2 - (1 - X^4))$ realizing
$F[y] \oplus x F[y]$. -/
private abbrev QuadModel : Type _ :=
  QuadraticAlgebra F[X] (1 - X ^ 4 : F[X]) 0

private lemma curveToQuadModel_vanishes (p : MvPolynomial (Fin 2) F)
    (hp : p ∈ Ideal.span {curvePoly F}) :
    (MvPolynomial.aeval ![QuadraticAlgebra.omega, QuadraticAlgebra.C X] :
      MvPolynomial (Fin 2) F →ₐ[F] QuadModel F) p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨q, rfl⟩
  rw [map_mul, curvePoly_def, map_sub, map_add, map_pow, map_pow, map_one,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have h0 :
      (![QuadraticAlgebra.omega, QuadraticAlgebra.C X] (0 : Fin 2) : QuadModel F) ^ 2 +
        (![QuadraticAlgebra.omega, QuadraticAlgebra.C X] (1 : Fin 2) : QuadModel F) ^ 4 - 1 =
      0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    apply QuadraticAlgebra.ext
    · simp [pow_succ, pow_zero, QuadraticAlgebra.re_one]
    · simp [pow_succ, pow_zero, QuadraticAlgebra.im_one]
  rw [h0, zero_mul]

/-- Algebra homomorphism $\Gamma \to \mathrm{QuadModel}$ sending $x \mapsto \omega$ and
$y \mapsto X$. -/
private noncomputable def curveToQuadModel : CurveAlg F →ₐ[F] QuadModel F :=
  Ideal.Quotient.liftₐ (Ideal.span {curvePoly F})
    (MvPolynomial.aeval ![QuadraticAlgebra.omega, QuadraticAlgebra.C X])
    (curveToQuadModel_vanishes F)

private lemma curveToQuadModel_xElem :
    curveToQuadModel F (xElem F) = QuadraticAlgebra.omega := by
  have h := AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (Ideal.span {curvePoly F})
      (MvPolynomial.aeval ![QuadraticAlgebra.omega, QuadraticAlgebra.C X])
      (curveToQuadModel_vanishes F)) (polyX F)
  simpa [curveToQuadModel, xElem_def, curveMk_def, polyX] using h

private lemma curveToQuadModel_yElem :
    curveToQuadModel F (yElem F) = algebraMap F[X] (QuadModel F) X := by
  have h := AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (Ideal.span {curvePoly F})
      (MvPolynomial.aeval ![QuadraticAlgebra.omega, QuadraticAlgebra.C X])
      (curveToQuadModel_vanishes F)) (polyY F)
  simpa [curveToQuadModel, yElem_def, curveMk_def, polyY] using h

private lemma curveToQuadModel_aeval_yElem (p : F[X]) :
    curveToQuadModel F (aeval (yElem F) p) = algebraMap F[X] (QuadModel F) p := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, AlgHom.commutes, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow, AlgHom.commutes,
      curveToQuadModel_yElem, RingHom.map_mul, RingHom.map_pow, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]

private lemma curveToQuadModel_decomp (f g : F[X]) :
    curveToQuadModel F (aeval (yElem F) f + xElem F * aeval (yElem F) g) = ⟨f, g⟩ := by
  rw [map_add, map_mul, curveToQuadModel_aeval_yElem, curveToQuadModel_xElem,
    curveToQuadModel_aeval_yElem]
  ext <;> simp

/-- Every element of $\Gamma$ decomposes as $f(y) + x g(y)$ for polynomials $f, g \in F[X]$. -/
theorem exists_aeval_yElem_add_xElem_mul (u : CurveAlg F) :
    ∃ f g : F[X], u = aeval (yElem F) f + xElem F * aeval (yElem F) g := by
  let S : Subalgebra F (CurveAlg F) :=
    { carrier := {v | ∃ f g : F[X], v = aeval (yElem F) f + xElem F * aeval (yElem F) g}
      mul_mem' := by
        rintro _ _ ⟨f₁, g₁, rfl⟩ ⟨f₂, g₂, rfl⟩
        refine ⟨f₁ * f₂ + (1 - X ^ 4) * g₁ * g₂, f₁ * g₂ + g₁ * f₂, ?_⟩
        simp only [map_add, map_mul, map_sub, map_one, map_pow, aeval_X]
        calc
          (aeval (yElem F) f₁ + xElem F * aeval (yElem F) g₁) *
              (aeval (yElem F) f₂ + xElem F * aeval (yElem F) g₂)
            = aeval (yElem F) f₁ * aeval (yElem F) f₂ +
                xElem F ^ 2 * aeval (yElem F) g₁ * aeval (yElem F) g₂ +
                xElem F * (aeval (yElem F) f₁ * aeval (yElem F) g₂ +
                  aeval (yElem F) g₁ * aeval (yElem F) f₂) := by ring
          _ = _ := by rw [xElem_sq]
      one_mem' := ⟨(1 : F[X]), (0 : F[X]), by simp⟩
      add_mem' := by
        rintro _ _ ⟨f₁, g₁, rfl⟩ ⟨f₂, g₂, rfl⟩
        refine ⟨f₁ + f₂, g₁ + g₂, ?_⟩
        simp only [map_add]; ring
      zero_mem' := ⟨(0 : F[X]), (0 : F[X]), by simp⟩
      algebraMap_mem' := fun c ↦ ⟨C c, (0 : F[X]), by simp⟩ }
  change u ∈ S
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  change curveMk F p ∈ S
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_smul_one, map_smul, map_one]
    exact S.smul_mem S.one_mem c
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | mul_X p i ih =>
    rw [map_mul]
    refine S.mul_mem ih ?_
    fin_cases i
    · exact ⟨0, 1, by simp [xElem]⟩
    · exact ⟨X, 0, by simp [yElem]⟩

/-- Unique representation in $\Gamma = F[y] \oplus x F[y]$: $f(y) + x g(y) = 0$ if and only if
$f = 0$ and $g = 0$. -/
@[simp]
theorem aeval_yElem_add_xElem_mul_eq_zero_iff {f g : F[X]} :
    aeval (yElem F) f + xElem F * aeval (yElem F) g = 0 ↔ f = 0 ∧ g = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have hq := congrArg (curveToQuadModel F) h
  rw [curveToQuadModel_decomp, map_zero] at hq
  exact ⟨congrArg QuadraticAlgebra.re hq, congrArg QuadraticAlgebra.im hq⟩

/-- Evaluation of $f \in F[X]$ at $y \in \Gamma$ is injective. -/
theorem aeval_yElem_injective : Function.Injective (aeval (yElem F) : F[X] → CurveAlg F) := by
  intro f g hfg
  rw [← sub_eq_zero] at hfg ⊢
  have h0 : aeval (yElem F) (f - g) + xElem F * aeval (yElem F) (0 : F[X]) = 0 := by
    simpa [map_sub] using hfg
  exact (aeval_yElem_add_xElem_mul_eq_zero_iff F).mp h0 |>.1

@[simp]
theorem aeval_yElem_eq_zero_iff {f : F[X]} : aeval (yElem F) f = 0 ↔ f = 0 :=
  ⟨fun h ↦ aeval_yElem_injective F (by simpa using h), fun h ↦ by simp [h]⟩

/-- Canonical $F$-linear decomposition $F[X] \times F[X] \simeq_F \Gamma$ sending
$(f, g) \mapsto f(y) + x g(y)$. -/
noncomputable def curveDecomp : (F[X] × F[X]) ≃ₗ[F] CurveAlg F :=
  LinearEquiv.ofBijective
    { toFun := fun fg ↦ aeval (yElem F) fg.1 + xElem F * aeval (yElem F) fg.2
      map_add' := fun fg₁ fg₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c fg ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, AlgHom.map_smul_of_tower, RingHom.id_apply,
          smul_add, mul_smul_comm] }
    ⟨fun fg₁ fg₂ h ↦ by
      change aeval (yElem F) fg₁.1 + xElem F * aeval (yElem F) fg₁.2 =
        aeval (yElem F) fg₂.1 + xElem F * aeval (yElem F) fg₂.2 at h
      have hsub :
          aeval (yElem F) (fg₁.1 - fg₂.1) + xElem F * aeval (yElem F) (fg₁.2 - fg₂.2) = 0 := by
        simp only [map_sub]
        linear_combination h
      obtain ⟨h1, h2⟩ := (aeval_yElem_add_xElem_mul_eq_zero_iff F).mp hsub
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2),
    fun u ↦ by
      obtain ⟨f, g, rfl⟩ := exists_aeval_yElem_add_xElem_mul F u
      exact ⟨(f, g), rfl⟩⟩

/-- Forward evaluation of `curveDecomp`. -/
@[simp, grind =]
theorem curveDecomp_apply (fg : F[X] × F[X]) :
    curveDecomp F fg = aeval (yElem F) fg.1 + xElem F * aeval (yElem F) fg.2 := by rfl

/-- Over any nontrivial commutative ring $F$, the curve algebra $\Gamma$ is nontrivial. -/
instance instNontrivialCurveAlg [Nontrivial F] : Nontrivial (CurveAlg F) :=
  (curveDecomp F).toEquiv.symm.nontrivial

/-- Over any nontrivial commutative ring $F$, the generator $x \in \Gamma$ is nonzero. -/
theorem xElem_ne_zero [Nontrivial F] : xElem F ≠ 0 := by
  intro hx
  have h0 : aeval (yElem F) (0 : F[X]) + xElem F * aeval (yElem F) (1 : F[X]) = 0 := by
    simp [hx]
  exact one_ne_zero ((aeval_yElem_add_xElem_mul_eq_zero_iff F).mp h0).2

/-- Over any nontrivial commutative ring $F$, the induced derivation $D$ on $\Gamma$ is nonzero. -/
theorem curveDeriv_ne_zero [Nontrivial F] : curveDeriv F ≠ 0 := by
  intro h0
  have hy := DFunLike.congr_fun h0 (yElem F)
  rw [curveDeriv_yElem, zero_apply, neg_eq_zero] at hy
  exact xElem_ne_zero F hy

end CurveConstruction

/-! ### Differential simplicity of `Γ` with respect to `D` -/

section CurveSimplicity

private lemma iterate_derivative_natDegree_eq_C {K : Type*} [CommRing K] (f : K[X]) :
    derivative^[f.natDegree] f = C ((f.natDegree.factorial : K) * f.leadingCoeff) := by
  ext k
  rw [coeff_iterate_derivative, coeff_C]
  split_ifs with hk
  · subst hk
    rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + f.natDegree), smul_zero]

private lemma one_sub_X_pow_four_ne_sq {F : Type*} [Field F] [CharZero F] (h : F[X]) :
    (1 - X ^ 4 : F[X]) ≠ h ^ 2 := by
  intro heq
  have hd : derivative ((1 : F[X]) - X ^ 4) = derivative (h * h) := by
    rw [heq, sq]
  rw [derivative_sub, derivative_one, zero_sub, derivative_X_pow, derivative_mul] at hd
  simp only [Nat.cast_ofNat, C_ofNat] at hd
  have hbez : h * (4 * h - 2 * X * derivative h) = C (4 : F) := by
    rw [C_ofNat]
    linear_combination 4 * heq.symm + X * hd
  have hunit : IsUnit h := by
    refine isUnit_iff_exists_inv.mpr ⟨(4 * h - 2 * X * derivative h) * C (4 : F)⁻¹, ?_⟩
    rw [← mul_assoc, hbez, ← C_mul, mul_inv_cancel₀ (by norm_num : (4 : F) ≠ 0), C_1]
  obtain ⟨c, _, hch⟩ := Polynomial.isUnit_iff.mp hunit
  rw [← hch] at heq
  have hev0 := congrArg (eval 0) heq
  have hev1 := congrArg (eval 1) heq
  simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C] at hev0 hev1
  norm_num at hev0 hev1
  exact one_ne_zero (hev0.trans hev1.symm)

private lemma eq_zero_of_sq_eq_one_sub_X_pow_four_mul_sq {F : Type*} [Field F] [CharZero F]
    {f g : F[X]} (h : f ^ 2 = (1 - X ^ 4) * g ^ 2) : f = 0 ∧ g = 0 := by
  classical
  by_cases hg : g = 0
  · rw [hg, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at h
    exact ⟨h, hg⟩
  · exfalso
    have hd_ne : EuclideanDomain.gcd f g ≠ 0 :=
      fun hd0 ↦ hg (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
    obtain ⟨f₁, hf₁⟩ := EuclideanDomain.gcd_dvd_left f g
    obtain ⟨g₁, hg₁⟩ := EuclideanDomain.gcd_dvd_right f g
    have hcop : IsCoprime f₁ g₁ := by
      refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
      apply mul_left_cancel₀ hd_ne
      calc
        EuclideanDomain.gcd f g *
            (EuclideanDomain.gcdA f g * f₁ + EuclideanDomain.gcdB f g * g₁)
          = (EuclideanDomain.gcd f g * f₁) * EuclideanDomain.gcdA f g +
              (EuclideanDomain.gcd f g * g₁) * EuclideanDomain.gcdB f g := by ring
        _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by
          rw [← hf₁, ← hg₁]
        _ = EuclideanDomain.gcd f g * 1 := by rw [← hbez, mul_one]
    have h1 : f₁ ^ 2 = (1 - X ^ 4) * g₁ ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
      calc
        EuclideanDomain.gcd f g ^ 2 * f₁ ^ 2 = (EuclideanDomain.gcd f g * f₁) ^ 2 := by ring
        _ = f ^ 2 := by rw [← hf₁]
        _ = (1 - X ^ 4) * g ^ 2 := h
        _ = (1 - X ^ 4) * (EuclideanDomain.gcd f g * g₁) ^ 2 := by rw [← hg₁]
        _ = EuclideanDomain.gcd f g ^ 2 * ((1 - X ^ 4) * g₁ ^ 2) := by ring
    have hg1_unit : IsUnit g₁ := by
      have hdvd : g₁ ^ 2 ∣ f₁ ^ 2 := ⟨1 - X ^ 4, by rw [h1, mul_comm]⟩
      have hg2_unit : IsUnit (g₁ ^ 2) :=
        IsCoprime.isUnit_of_dvd' (hcop.pow (m := 2) (n := 2)) hdvd dvd_rfl
      exact isUnit_of_mul_isUnit_left (by rwa [sq] at hg2_unit)
    obtain ⟨c, hc_ne, rfl⟩ : ∃ c : F, c ≠ 0 ∧ C c = g₁ :=
      ⟨(Polynomial.isUnit_iff.mp hg1_unit).choose,
        (Polynomial.isUnit_iff.mp hg1_unit).choose_spec.1.ne_zero,
        (Polynomial.isUnit_iff.mp hg1_unit).choose_spec.2⟩
    have hsq : (1 - X ^ 4 : F[X]) = (C c⁻¹ * f₁) ^ 2 := by
      have hcc : C c ^ 2 * (1 - X ^ 4) = f₁ ^ 2 := by linear_combination -h1
      calc
        (1 - X ^ 4 : F[X]) = C (c⁻¹ ^ 2) * (C c ^ 2 * (1 - X ^ 4)) := by
          rw [← mul_assoc, ← C_pow, ← C_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc_ne), C_1,
            one_mul]
        _ = C (c⁻¹ ^ 2) * f₁ ^ 2 := by rw [hcc]
        _ = (C c⁻¹ * f₁) ^ 2 := by rw [C_pow]; ring
    exact one_sub_X_pow_four_ne_sq (C c⁻¹ * f₁) hsq

private lemma curveSimplicity_jet_mem {F : Type*} [CommRing F] {I : Ideal (CurveAlg F)}
    (hI : I.IsDifferential (curveDeriv F)) {f : F[X]} (hf : aeval (yElem F) f ∈ I) :
    ∀ j : ℕ,
      aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j] f) ∈ I ∧
        xElem F * aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f) ∈ I := by
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, zero_add, Function.iterate_one]
    refine ⟨hf, ?_⟩
    have hd := hI hf
    rw [curveDeriv_aeval_yElem] at hd
    have hneg :
        -(xElem F * aeval (yElem F) (derivative f)) =
          -xElem F * aeval (yElem F) (derivative f) := by ring
    exact I.neg_mem_iff.mp (hneg.symm ▸ hd)
  | succ j ih =>
    rcases ih with ⟨_, hv⟩
    have hu_next : aeval (yElem F) ((1 - X ^ 4) ^ (j + 1) * derivative^[j + 1] f) ∈ I := by
      have hx := I.mul_mem_left (xElem F) hv
      have hxeq :
          xElem F * (xElem F * aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f)) =
            aeval (yElem F) ((1 - X ^ 4) ^ (j + 1) * derivative^[j + 1] f) := by
        have h1 : (1 : CurveAlg F) - yElem F ^ 4 = aeval (yElem F) ((1 : F[X]) - X ^ 4) := by simp
        calc
          xElem F * (xElem F * aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f))
            = xElem F ^ 2 * aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f) := by ring
          _ = aeval (yElem F) ((1 : F[X]) - X ^ 4) *
                aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f) := by
            rw [xElem_sq, h1]
          _ = aeval (yElem F) ((1 - X ^ 4) ^ (j + 1) * derivative^[j + 1] f) := by
            rw [← map_mul, ← mul_assoc, ← pow_succ']
      rwa [hxeq] at hx
    refine ⟨hu_next, ?_⟩
    have hd := hI hu_next
    rw [curveDeriv_aeval_yElem] at hd
    have hderiv :
        derivative ((1 - X ^ 4 : F[X]) ^ (j + 1) * derivative^[j + 1] f) =
          -(4 * (j + 1 : F[X]) * X ^ 3 * ((1 - X ^ 4) ^ j * derivative^[j + 1] f)) +
            (1 - X ^ 4) ^ (j + 1) * derivative^[j + 1 + 1] f := by
      rw [derivative_mul, derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one,
        zero_sub, derivative_X_pow, Function.iterate_succ_apply' derivative (j + 1) f]
      simp only [C_eq_natCast]
      push_cast
      ring
    rw [hderiv, map_add, map_neg, map_mul] at hd
    have hrel :
        -xElem F *
            (-(aeval (yElem F) (4 * (j + 1 : F[X]) * X ^ 3) *
                aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f)) +
              aeval (yElem F) ((1 - X ^ 4) ^ (j + 1) * derivative^[j + 1 + 1] f)) =
          aeval (yElem F) (4 * (j + 1 : F[X]) * X ^ 3) *
              (xElem F * aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f)) -
            xElem F * aeval (yElem F) ((1 - X ^ 4) ^ (j + 1) * derivative^[j + 1 + 1] f) := by
      ring
    rw [hrel] at hd
    have hterm1 :
        aeval (yElem F) (4 * (j + 1 : F[X]) * X ^ 3) *
          (xElem F * aeval (yElem F) ((1 - X ^ 4) ^ j * derivative^[j + 1] f)) ∈ I :=
      I.mul_mem_left _ hv
    have hsub := I.sub_mem hterm1 hd
    rwa [sub_sub_cancel] at hsub

private lemma mem_ideal_of_Unit_smul_mem {F : Type*} [Field F] {A : Type*} [CommRing A]
    [Algebra F A] {I : Ideal A} {c : F} (hc : c ≠ 0) {u : A} (hu : c • u ∈ I) : u ∈ I := by
  have h : algebraMap F A c⁻¹ * (c • u) ∈ I := I.mul_mem_left _ hu
  rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h

private lemma curveDeriv_one_sub_yElem_pow_four_pow {F : Type*} [CommRing F] (k : ℕ) :
    curveDeriv F ((1 - yElem F ^ 4) ^ (k + 1)) =
      (4 * (k + 1 : CurveAlg F)) * (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) := by
  have hy_eq : (1 : CurveAlg F) - yElem F ^ 4 = aeval (yElem F) ((1 : F[X]) - X ^ 4) := by simp
  rw [hy_eq, ← map_pow, curveDeriv_aeval_yElem, derivative_pow, Nat.add_sub_cancel,
    derivative_sub, derivative_one, zero_sub, derivative_X_pow]
  simp only [map_mul, map_neg, map_pow, map_sub, map_one, aeval_X, map_natCast]
  push_cast
  ring

private lemma curveSimplicity_pow_mem_imp_one {F : Type*} [Field F] [CharZero F]
    {I : Ideal (CurveAlg F)} (hI : I.IsDifferential (curveDeriv F)) :
    ∀ k : ℕ, (1 - yElem F ^ 4) ^ k ∈ I → (1 : CurveAlg F) ∈ I := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero]
    exact id
  | succ k ih =>
    intro hz
    apply ih
    have hdz : curveDeriv F ((1 - yElem F ^ 4) ^ (k + 1)) ∈ I := hI hz
    have hdz_eq :
        curveDeriv F ((1 - yElem F ^ 4) ^ (k + 1)) =
          (4 * (k + 1 : F)) • (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) := by
      rw [curveDeriv_one_sub_yElem_pow_four_pow]
      symm
      calc
        (4 * (k + 1 : F)) • (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k)
          = algebraMap F (CurveAlg F) (4 * (k + 1 : F)) *
              (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) :=
            Algebra.smul_def _ _
        _ = (4 * (k + 1 : CurveAlg F)) * (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) := by
          simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]
    rw [hdz_eq] at hdz
    have hc4_ne : (4 * (k + 1 : F)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero k)
    have hxy3 : xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k ∈ I :=
      mem_ideal_of_Unit_smul_mem hc4_ne hdz
    have hxpow : xElem F * (1 - yElem F ^ 4) ^ k ∈ I := by
      have h1 := I.add_mem (I.mul_mem_left (xElem F) hz) (I.mul_mem_left (yElem F) hxy3)
      have heq :
          xElem F * (1 - yElem F ^ 4) ^ (k + 1) +
              yElem F * (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) =
            xElem F * (1 - yElem F ^ 4) ^ k := by ring
      rwa [heq] at h1
    have hdx : curveDeriv F (xElem F * (1 - yElem F ^ 4) ^ k) ∈ I := hI hxpow
    have hdx_eq :
        curveDeriv F (xElem F * (1 - yElem F ^ 4) ^ k) =
          (2 * (2 * (k : F) + 1)) • (yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) := by
      symm
      calc
        (2 * (2 * (k : F) + 1)) • (yElem F ^ 3 * (1 - yElem F ^ 4) ^ k)
          = algebraMap F (CurveAlg F) (2 * (2 * (k : F) + 1)) *
              (yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) :=
            Algebra.smul_def _ _
        _ = (2 * (2 * (k : CurveAlg F) + 1)) * (yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) := by
          simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]
        _ = curveDeriv F (xElem F * (1 - yElem F ^ 4) ^ k) := by
          symm
          rcases k with _ | r
          · simp [curveDeriv_xElem]
          · rw [Derivation.leibniz, curveDeriv_xElem, curveDeriv_one_sub_yElem_pow_four_pow]
            simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
            calc
              xElem F * ((4 * ((r : CurveAlg F) + 1)) *
                    (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ r)) +
                  (1 - yElem F ^ 4) ^ (r + 1) * (2 * yElem F ^ 3)
                = 2 * yElem F ^ 3 * (1 - yElem F ^ 4) ^ (r + 1) +
                    4 * ((r : CurveAlg F) + 1) * yElem F ^ 3 *
                      (xElem F ^ 2 * (1 - yElem F ^ 4) ^ r) := by ring
              _ = _ := by rw [xElem_sq]; ring
    rw [hdx_eq] at hdx
    have hc2_ne : (2 * (2 * (k : F) + 1)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      exact_mod_cast (by omega : (2 * k + 1 : ℕ) ≠ 0)
    have hy3 : yElem F ^ 3 * (1 - yElem F ^ 4) ^ k ∈ I :=
      mem_ideal_of_Unit_smul_mem hc2_ne hdx
    have hy4 : yElem F ^ 4 * (1 - yElem F ^ 4) ^ k ∈ I := by
      have h := I.mul_mem_left (yElem F) hy3
      have heq : yElem F * (yElem F ^ 3 * (1 - yElem F ^ 4) ^ k) =
          yElem F ^ 4 * (1 - yElem F ^ 4) ^ k := by ring
      rwa [heq] at h
    have hsum := I.add_mem hz hy4
    have hsum_eq :
        (1 - yElem F ^ 4) ^ (k + 1) + yElem F ^ 4 * (1 - yElem F ^ 4) ^ k =
          (1 - yElem F ^ 4) ^ k := by ring
    rwa [hsum_eq] at hsum

/-- Over any field $F$ of characteristic zero, the coordinate curve algebra
$\Gamma = F[x, y] / (x^2 + y^4 - 1)$ is differentially simple with respect to
$D = 2 y^3 \frac{\partial}{\partial x} - x \frac{\partial}{\partial y}$. -/
theorem isSimpleDifferentialRing_curveDeriv (F : Type*) [Field F] [CharZero F] :
    (curveDeriv F).IsSimpleDifferentialRing := by
  rw [Derivation.isSimpleDifferentialRing_iff]
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  by_cases htop : I = ⊤
  · exact Or.inr htop
  · left
    have h_inter_Fy : ∀ f : F[X], aeval (yElem F) f ∈ I → f = 0 := by
      intro f hf
      by_contra hf_ne
      let d := f.natDegree
      have hu := (curveSimplicity_jet_mem hI hf d).1
      rw [iterate_derivative_natDegree_eq_C, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, map_pow, map_sub, map_one, map_pow, aeval_X] at hu
      have hc_ne : (d.factorial : F) * f.leadingCoeff ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
          (leadingCoeff_ne_zero.mpr hf_ne)
      have hpow : (1 - yElem F ^ 4) ^ d ∈ I := mem_ideal_of_Unit_smul_mem hc_ne hu
      exact htop ((Ideal.eq_top_iff_one I).mpr (curveSimplicity_pow_mem_imp_one hI d hpow))
    rw [eq_bot_iff]
    intro u hu
    rw [Ideal.mem_bot]
    obtain ⟨f, g, rfl⟩ := exists_aeval_yElem_add_xElem_mul F u
    have hnorm : aeval (yElem F) (f ^ 2 - (1 - X ^ 4) * g ^ 2) ∈ I := by
      have hprod := I.mul_mem_right (aeval (yElem F) f - xElem F * aeval (yElem F) g) hu
      have heq :
          (aeval (yElem F) f + xElem F * aeval (yElem F) g) *
              (aeval (yElem F) f - xElem F * aeval (yElem F) g) =
            aeval (yElem F) (f ^ 2 - (1 - X ^ 4) * g ^ 2) := by
        simp only [map_sub, map_pow, map_mul, map_one, aeval_X]
        calc
          (aeval (yElem F) f + xElem F * aeval (yElem F) g) *
              (aeval (yElem F) f - xElem F * aeval (yElem F) g)
            = aeval (yElem F) f ^ 2 - xElem F ^ 2 * aeval (yElem F) g ^ 2 := by ring
          _ = _ := by rw [xElem_sq]
      rwa [heq] at hprod
    have hfg_sq : f ^ 2 = (1 - X ^ 4) * g ^ 2 :=
      sub_eq_zero.mp (h_inter_Fy _ hnorm)
    obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_eq_one_sub_X_pow_four_mul_sq hfg_sq
    simp

/-- Over any field $F$ of characteristic zero, the coordinate curve algebra
$\Gamma = F[x, y] / (x^2 + y^4 - 1)$ is an integral domain. -/
theorem isDomain_curveAlg (F : Type*) [Field F] [CharZero F] : IsDomain (CurveAlg F) :=
  (isSimpleDifferentialRing_curveDeriv F).isDomain

end CurveSimplicity

/-! ### Even subalgebra `A = F⟨1, y^2, xy⟩`, linear basis, and differential simplicity -/

section EvenSubalgebra

variable (F : Type*) [CommRing F]

/-- The subalgebra $A \subseteq \Gamma$ generated by $y^2$ and $x y$ (equivalently by
$1, y^2, x y$). -/
noncomputable def evenCurveSubalg : Subalgebra F (CurveAlg F) :=
  Algebra.adjoin F {yElem F ^ 2, xElem F * yElem F}

/-- Definitional unfolding of `evenCurveSubalg`. -/
theorem evenCurveSubalg_def :
    evenCurveSubalg F = Algebra.adjoin F {yElem F ^ 2, xElem F * yElem F} := by rfl

/-- Generating $A$ over $F$ by $\{y^2, x y\}$ coincides with generating $A$ by
$\{1, y^2, x y\}$. -/
theorem evenCurveSubalg_eq_adjoin_one :
    evenCurveSubalg F = Algebra.adjoin F {1, yElem F ^ 2, xElem F * yElem F} := by
  refine le_antisymm (Algebra.adjoin_mono (by intro z hz; exact Set.mem_insert_of_mem 1 hz)) ?_
  rw [Algebra.adjoin_le_iff]
  rintro z (rfl | hz)
  · exact (evenCurveSubalg F).one_mem
  · exact Algebra.subset_adjoin hz

/-- Generator membership: $y^2 \in A$. -/
@[simp]
theorem yElem_sq_mem_evenCurveSubalg : yElem F ^ 2 ∈ evenCurveSubalg F :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- Generator membership: $x y \in A$. -/
@[simp]
theorem xElem_mul_yElem_mem_evenCurveSubalg : xElem F * yElem F ∈ evenCurveSubalg F :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Membership of $y^4 = (y^2)^2$ in $A$. -/
@[simp]
theorem yElem_pow_four_mem_evenCurveSubalg : yElem F ^ 4 ∈ evenCurveSubalg F := by
  have h : yElem F ^ 4 = (yElem F ^ 2) ^ 2 := by ring
  rw [h]
  exact (evenCurveSubalg F).pow_mem (yElem_sq_mem_evenCurveSubalg F) 2

/-- Membership of $x^2 = 1 - y^4$ in $A$. -/
@[simp]
theorem one_sub_yElem_pow_four_mem_evenCurveSubalg : 1 - yElem F ^ 4 ∈ evenCurveSubalg F :=
  (evenCurveSubalg F).sub_mem (evenCurveSubalg F).one_mem (yElem_pow_four_mem_evenCurveSubalg F)

/-- Membership of $p(y^2)$ in $A$ for every polynomial $p \in F[X]$. -/
theorem aeval_yElem_sq_mem_evenCurveSubalg (p : F[X]) :
    aeval (yElem F ^ 2) p ∈ evenCurveSubalg F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (evenCurveSubalg F).add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (evenCurveSubalg F).mul_mem ((evenCurveSubalg F).algebraMap_mem c)
      ((evenCurveSubalg F).pow_mem (yElem_sq_mem_evenCurveSubalg F) n)

/-- Action of $D$ on $y^2$: $D(y^2) = -2 x y$. -/
theorem curveDeriv_yElem_sq : curveDeriv F (yElem F ^ 2) = -2 * (xElem F * yElem F) := by
  rw [sq, Derivation.leibniz, curveDeriv_yElem]
  simp only [smul_eq_mul]
  ring

/-- Action of $D$ on $x y$: $D(x y) = 3 y^4 - 1$. -/
theorem curveDeriv_xElem_mul_yElem :
    curveDeriv F (xElem F * yElem F) = 3 * yElem F ^ 4 - 1 := by
  rw [Derivation.leibniz, curveDeriv_xElem, curveDeriv_yElem]
  simp only [smul_eq_mul]
  calc
    xElem F * -xElem F + yElem F * (2 * yElem F ^ 3)
      = -(xElem F ^ 2) + 2 * yElem F ^ 4 := by ring
    _ = 3 * yElem F ^ 4 - 1 := by rw [xElem_sq]; ring

/-- The subalgebra $A = F\langle 1, y^2, x y \rangle$ is invariant under $D$: $D(A) \subseteq A$. -/
theorem curveDeriv_mem_evenCurveSubalg {a : CurveAlg F} (ha : a ∈ evenCurveSubalg F) :
    curveDeriv F a ∈ evenCurveSubalg F := by
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hxy
    · rw [curveDeriv_yElem_sq]
      have hneg : -(2 * (xElem F * yElem F)) = -2 * (xElem F * yElem F) := by ring
      rw [← hneg]
      exact (evenCurveSubalg F).neg_mem
        ((evenCurveSubalg F).mul_mem ((evenCurveSubalg F).natCast_mem 2)
          (xElem_mul_yElem_mem_evenCurveSubalg F))
    · rw [Set.mem_singleton_iff.mp hxy, curveDeriv_xElem_mul_yElem]
      exact (evenCurveSubalg F).sub_mem
        ((evenCurveSubalg F).mul_mem ((evenCurveSubalg F).natCast_mem 3)
          (yElem_pow_four_mem_evenCurveSubalg F))
        (evenCurveSubalg F).one_mem
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact (evenCurveSubalg F).zero_mem
  | add u v _ _ hu hv =>
    rw [map_add]
    exact (evenCurveSubalg F).add_mem hu hv
  | mul u v hu_mem hv_mem hu hv =>
    rw [Derivation.leibniz]
    exact (evenCurveSubalg F).add_mem
      ((evenCurveSubalg F).mul_mem hu_mem hv)
      ((evenCurveSubalg F).mul_mem hv_mem hu)

/-- Restriction of $D$ to an $F$-derivation on $A = F\langle 1, y^2, x y \rangle$. -/
noncomputable def subalgDeriv : Derivation F ↥(evenCurveSubalg F) ↥(evenCurveSubalg F) where
  toFun a := ⟨curveDeriv F a.1, curveDeriv_mem_evenCurveSubalg F a.2⟩
  map_add' a b := Subtype.ext (map_add (curveDeriv F) a.1 b.1)
  map_smul' c a := Subtype.ext (Derivation.map_smul (curveDeriv F) c a.1)
  map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero (curveDeriv F))
  leibniz' a b := Subtype.ext (by
    change curveDeriv F (a.1 * b.1) = a.1 * curveDeriv F b.1 + b.1 * curveDeriv F a.1
    rw [Derivation.leibniz]
    simp [smul_eq_mul])

/-- Coercion of `subalgDeriv` agrees with `curveDeriv`. -/
@[simp, grind =]
theorem coe_subalgDeriv_apply (a : ↥(evenCurveSubalg F)) :
    (subalgDeriv F a : CurveAlg F) = curveDeriv F (a : CurveAlg F) := by rfl

/-- Evaluation of $p(y^2)$ equals evaluation of `expand F 2 p` at $y$. -/
theorem aeval_yElem_sq_eq_aeval_expand (p : F[X]) :
    aeval (yElem F ^ 2) p = aeval (yElem F) (expand F 2 p) :=
  (expand_aeval 2 p (yElem F)).symm

/-- Explicit polynomial characterization of $A$: $u \in A$ if and only if
$u = p(y^2) + x y q(y^2)$ for some $p, q \in F[X]$. -/
theorem mem_evenCurveSubalg_iff (u : CurveAlg F) :
    u ∈ evenCurveSubalg F ↔
      ∃ p q : F[X], u = aeval (yElem F ^ 2) p + xElem F * yElem F * aeval (yElem F ^ 2) q := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · let S : Subalgebra F (CurveAlg F) :=
      { carrier := {v | ∃ p q : F[X],
          v = aeval (yElem F ^ 2) p + xElem F * yElem F * aeval (yElem F ^ 2) q}
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
          refine ⟨p₁ * p₂ + (1 - X ^ 2) * X * q₁ * q₂, p₁ * q₂ + q₁ * p₂, ?_⟩
          simp only [map_add, map_mul, map_sub, map_one, map_pow, aeval_X]
          calc
            (aeval (yElem F ^ 2) p₁ + xElem F * yElem F * aeval (yElem F ^ 2) q₁) *
                (aeval (yElem F ^ 2) p₂ + xElem F * yElem F * aeval (yElem F ^ 2) q₂)
              = aeval (yElem F ^ 2) p₁ * aeval (yElem F ^ 2) p₂ +
                  xElem F ^ 2 * yElem F ^ 2 * aeval (yElem F ^ 2) q₁ * aeval (yElem F ^ 2) q₂ +
                  xElem F * yElem F *
                    (aeval (yElem F ^ 2) p₁ * aeval (yElem F ^ 2) q₂ +
                      aeval (yElem F ^ 2) q₁ * aeval (yElem F ^ 2) p₂) := by ring
            _ = _ := by rw [xElem_sq]; ring
        one_mem' := ⟨(1 : F[X]), (0 : F[X]), by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
          refine ⟨p₁ + p₂, q₁ + q₂, ?_⟩
          simp only [map_add]; ring
        zero_mem' := ⟨(0 : F[X]), (0 : F[X]), by simp⟩
        algebraMap_mem' := fun c ↦ ⟨C c, (0 : F[X]), by simp⟩ }
    have hle : evenCurveSubalg F ≤ S := by
      rw [evenCurveSubalg_def, Algebra.adjoin_le_iff]
      rintro z (rfl | hxy)
      · exact ⟨X, (0 : F[X]), by simp⟩
      · rw [Set.mem_singleton_iff.mp hxy]
        exact ⟨(0 : F[X]), (1 : F[X]), by simp⟩
    exact hle hu
  · rintro ⟨p, q, rfl⟩
    exact (evenCurveSubalg F).add_mem (aeval_yElem_sq_mem_evenCurveSubalg F p)
      ((evenCurveSubalg F).mul_mem (xElem_mul_yElem_mem_evenCurveSubalg F)
        (aeval_yElem_sq_mem_evenCurveSubalg F q))

/-- Unique representation in $A = F[y^2] \oplus x y F[y^2]$:
$p(y^2) + x y q(y^2) = 0$ if and only if $p = 0$ and $q = 0$. -/
@[simp]
theorem aeval_yElem_sq_add_xElem_mul_yElem_eq_zero_iff {p q : F[X]} :
    aeval (yElem F ^ 2) p + xElem F * yElem F * aeval (yElem F ^ 2) q = 0 ↔
      p = 0 ∧ q = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
  have h1 :
      aeval (yElem F) (expand F 2 p) +
        xElem F * aeval (yElem F) (X * expand F 2 q) = 0 := by
    rw [← aeval_yElem_sq_eq_aeval_expand, map_mul, aeval_X, ← aeval_yElem_sq_eq_aeval_expand,
      ← mul_assoc]
    exact h
  obtain ⟨hp0, hq0⟩ := (aeval_yElem_add_xElem_mul_eq_zero_iff F).mp h1
  refine ⟨(expand_eq_zero zero_lt_two).mp hp0, ?_⟩
  have hq_exp : expand F 2 q = 0 := by
    ext n
    have hc := congrArg (fun r : F[X] ↦ r.coeff (n + 1)) hq0
    simpa [coeff_X_mul] using hc
  exact (expand_eq_zero zero_lt_two).mp hq_exp

/-- Canonical $F$-linear decomposition $F[X] \times F[X] \simeq_F A$ sending
$(p, q) \mapsto p(y^2) + x y q(y^2)$. -/
noncomputable def evenCurveDecomp : (F[X] × F[X]) ≃ₗ[F] ↥(evenCurveSubalg F) :=
  LinearEquiv.ofBijective
    { toFun := fun pq ↦
        ⟨aeval (yElem F ^ 2) pq.1 + xElem F * yElem F * aeval (yElem F ^ 2) pq.2,
          (mem_evenCurveSubalg_iff F _).mpr ⟨pq.1, pq.2, rfl⟩⟩
      map_add' := fun pq₁ pq₂ ↦ Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Subalgebra.coe_add]
        ring)
      map_smul' := fun c pq ↦ Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, AlgHom.map_smul_of_tower, RingHom.id_apply,
          SetLike.val_smul, smul_add, mul_smul_comm]) }
    ⟨fun pq₁ pq₂ h ↦ by
      have hval :
          aeval (yElem F ^ 2) pq₁.1 + xElem F * yElem F * aeval (yElem F ^ 2) pq₁.2 =
            aeval (yElem F ^ 2) pq₂.1 + xElem F * yElem F * aeval (yElem F ^ 2) pq₂.2 :=
        congrArg Subtype.val h
      have hsub :
          aeval (yElem F ^ 2) (pq₁.1 - pq₂.1) +
            xElem F * yElem F * aeval (yElem F ^ 2) (pq₁.2 - pq₂.2) = 0 := by
        simp only [map_sub]
        linear_combination hval
      obtain ⟨h1, h2⟩ := (aeval_yElem_sq_add_xElem_mul_yElem_eq_zero_iff F).mp hsub
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2),
    fun a ↦ by
      obtain ⟨p, q, hpq⟩ := (mem_evenCurveSubalg_iff F a.1).mp a.2
      exact ⟨(p, q), Subtype.ext hpq.symm⟩⟩

/-- Forward coercion formula for `evenCurveDecomp`. -/
@[simp, grind =]
theorem coe_evenCurveDecomp_apply (pq : F[X] × F[X]) :
    (evenCurveDecomp F pq : CurveAlg F) =
      aeval (yElem F ^ 2) pq.1 + xElem F * yElem F * aeval (yElem F ^ 2) pq.2 := by rfl

/-- Over any nontrivial commutative ring $F$, the even subalgebra $A$ is nontrivial. -/
instance instNontrivialEvenCurveSubalg [Nontrivial F] : Nontrivial ↥(evenCurveSubalg F) :=
  (evenCurveDecomp F).toEquiv.symm.nontrivial

/-- Equivalence between `ℕ ⊕ ℕ` and `Unit ⊕ (ℕ+ ⊕ ℕ+)` indexing the basis
$1$, $y^{2i}$, $x y^{2i-1}$ ($i \ge 1$). -/
private def basisIndexEquiv : (ℕ ⊕ ℕ) ≃ (Unit ⊕ (ℕ+ ⊕ ℕ+)) where
  toFun
    | Sum.inl 0 => Sum.inl ()
    | Sum.inl (n + 1) => Sum.inr (Sum.inl ⟨n + 1, Nat.succ_pos n⟩)
    | Sum.inr n => Sum.inr (Sum.inr ⟨n + 1, Nat.succ_pos n⟩)
  invFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr (Sum.inl i) => Sum.inl i.1
    | Sum.inr (Sum.inr i) => Sum.inr (i.1 - 1)
  left_inv
    | Sum.inl 0 => rfl
    | Sum.inl (_ + 1) => rfl
    | Sum.inr _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl ⟨0, h⟩) => absurd h (Nat.lt_irrefl 0)
    | Sum.inr (Sum.inl ⟨_ + 1, _⟩) => rfl
    | Sum.inr (Sum.inr ⟨0, h⟩) => absurd h (Nat.lt_irrefl 0)
    | Sum.inr (Sum.inr ⟨n + 1, _⟩) => by simp

/-- Explicit $F$-linear basis of $A$ consisting of $1$ (`Sum.inl ()`), $y^{2i}$
(`Sum.inr (Sum.inl i)` for $i \in \mathbb{N}_+$), and $x y^{2i - 1}$
(`Sum.inr (Sum.inr i)` for $i \in \mathbb{N}_+$). -/
noncomputable def evenCurveBasis :
    Module.Basis (Unit ⊕ (ℕ+ ⊕ ℕ+)) F ↥(evenCurveSubalg F) :=
  (((Polynomial.basisMonomials F).prod (Polynomial.basisMonomials F)).map
    (evenCurveDecomp F)).reindex basisIndexEquiv

/-- The unit basis vector of `evenCurveBasis` is $1 \in A$. -/
@[simp]
theorem coe_evenCurveBasis_unit :
    (evenCurveBasis F (Sum.inl ()) : CurveAlg F) = 1 := by
  simp [evenCurveBasis, basisIndexEquiv]

/-- The even-power basis vector `Sum.inr (Sum.inl i)` ($i \ge 1$) of `evenCurveBasis` is
$y^{2i} \in A$. -/
@[simp]
theorem coe_evenCurveBasis_even (i : ℕ+) :
    (evenCurveBasis F (Sum.inr (Sum.inl i)) : CurveAlg F) = yElem F ^ (2 * (i : ℕ)) := by
  simp only [evenCurveBasis, Module.Basis.reindex_apply, basisIndexEquiv, Equiv.coe_fn_symm_mk,
    Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, coe_basisMonomials,
    LinearMap.coe_inr, Sum.elim_inl, Function.comp_apply, coe_evenCurveDecomp_apply, map_zero,
    mul_zero, add_zero, aeval_monomial, map_one, one_mul, ← pow_mul]
  rfl

/-- The odd-power basis vector `Sum.inr (Sum.inr i)` ($i \ge 1$) of `evenCurveBasis` is
$x y^{2i - 1} \in A$. -/
@[simp]
theorem coe_evenCurveBasis_odd (i : ℕ+) :
    (evenCurveBasis F (Sum.inr (Sum.inr i)) : CurveAlg F) =
      xElem F * yElem F ^ (2 * (i : ℕ) - 1) := by
  have hi : 1 ≤ (i : ℕ) := i.2
  have hexp : 1 + 2 * ((i : ℕ) - 1) = 2 * (i : ℕ) - 1 := by omega
  simp only [evenCurveBasis, Module.Basis.reindex_apply, basisIndexEquiv, Equiv.coe_fn_symm_mk,
    Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, coe_basisMonomials,
    LinearMap.coe_inr, Sum.elim_inr, Function.comp_apply, coe_evenCurveDecomp_apply, map_zero,
    zero_add, aeval_monomial, map_one, one_mul, ← pow_mul]
  calc
    xElem F * yElem F * yElem F ^ (2 * ((i : ℕ) - 1))
      = xElem F * (yElem F ^ 1 * yElem F ^ (2 * ((i : ℕ) - 1))) := by ring
    _ = xElem F * yElem F ^ (2 * (i : ℕ) - 1) := by rw [← pow_add, hexp]

end EvenSubalgebra

section EvenSubalgebraSimplicity

private lemma even_odd_iterate_derivative_expand {F : Type*} [CommRing F] (p : F[X]) :
    ∀ k : ℕ,
      (∃ g : F[X], derivative^[2 * k] (expand F 2 p) = expand F 2 g) ∧
        (∃ h : F[X], derivative^[2 * k + 1] (expand F 2 p) = X * expand F 2 h) := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨p, rfl⟩, ⟨derivative p * 2, ?_⟩⟩
    simp only [Nat.mul_zero, zero_add, Function.iterate_one, derivative_expand, map_mul,
      map_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  | succ k ih =>
    rcases ih with ⟨_, ⟨h, hh⟩⟩
    have hd1 :
        derivative^[2 * (k + 1)] (expand F 2 p) =
          expand F 2 (h + 2 * X * derivative h) := by
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep, Function.iterate_succ_apply', hh, derivative_mul, derivative_X, one_mul,
        derivative_expand, map_add, map_mul, map_mul, map_ofNat, expand_X,
        Nat.add_one_sub_one, pow_one]
      ring
    refine ⟨⟨h + 2 * X * derivative h, hd1⟩, ?_⟩
    refine ⟨2 * derivative (h + 2 * X * derivative h), ?_⟩
    rw [Function.iterate_succ_apply', hd1, derivative_expand, map_mul, map_ofNat,
      Nat.add_one_sub_one, pow_one]
    ring

private lemma coe_nsmul_evenCurveSubalg {F : Type*} [CommRing F] (n : ℕ)
    (a : ↥(evenCurveSubalg F)) :
    ((n • a : ↥(evenCurveSubalg F)) : CurveAlg F) = (n : CurveAlg F) * a := by
  rw [nsmul_eq_mul, Subalgebra.coe_mul]
  exact congrArg (· * (a : CurveAlg F)) (map_natCast (evenCurveSubalg F).val n)

private lemma coe_fsmul_evenCurveSubalg {F : Type*} [CommRing F] (c : F)
    (a : ↥(evenCurveSubalg F)) :
    ((c • a : ↥(evenCurveSubalg F)) : CurveAlg F) = c • (a : CurveAlg F) :=
  rfl

private lemma subalgSimplicity_jet_mem {F : Type*} [CommRing F]
    {I : Ideal ↥(evenCurveSubalg F)} (hI : I.IsDifferential (subalgDeriv F))
    {p : F[X]} (hp : ∃ u ∈ I, (u : CurveAlg F) = aeval (yElem F ^ 2) p) :
    ∀ k : ℕ,
      (∃ u ∈ I, (u : CurveAlg F) =
        (1 - yElem F ^ 4) ^ (2 * k) * aeval (yElem F) (derivative^[2 * k] (expand F 2 p))) ∧
      (∃ w ∈ I, (w : CurveAlg F) =
        (k : CurveAlg F) *
          (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ (2 * k - 1) *
            aeval (yElem F) (derivative^[2 * k] (expand F 2 p)))) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨u0, hu0, hu0_val⟩ := hp
    refine ⟨⟨u0, hu0, ?_⟩, ⟨0, I.zero_mem, by simp⟩⟩
    rw [hu0_val, aeval_yElem_sq_eq_aeval_expand]
    simp
  | succ k ih =>
    rcases ih with ⟨⟨uk, huk, huk_val⟩, ⟨wk, hwk, hwk_val⟩⟩
    have hbk_ex :
        ∃ bk ∈ I, (bk : CurveAlg F) =
          xElem F * (1 - yElem F ^ 4) ^ (2 * k) *
            aeval (yElem F) (derivative^[2 * k + 1] (expand F 2 p)) := by
      refine ⟨8 • wk - subalgDeriv F uk, I.sub_mem (I.nsmul_mem hwk 8) (hI huk), ?_⟩
      rw [Subalgebra.coe_sub, coe_nsmul_evenCurveSubalg, coe_subalgDeriv_apply, hwk_val, huk_val]
      rcases k with _ | r
      · simp only [pow_zero, one_mul, mul_one, Function.iterate_zero, id_eq,
          zero_add, Function.iterate_one, Nat.cast_zero, zero_mul, mul_zero, zero_sub]
        rw [curveDeriv_aeval_yElem]
        ring
      · have hexp : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        have hexp2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        have hexp3 : 2 * (r + 1) + 1 = ((2 * r + 1) + 1) + 1 := by omega
        rw [hexp, hexp3, hexp2, Derivation.leibniz, curveDeriv_one_sub_yElem_pow_four_pow,
          curveDeriv_aeval_yElem,
          Function.iterate_succ_apply' derivative ((2 * r + 1) + 1) (expand F 2 p)]
        simp only [smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
    obtain ⟨bk, hbk, hbk_val⟩ := hbk_ex
    let xySub : ↥(evenCurveSubalg F) := ⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩
    have hck_ex :
        ∃ ck ∈ I, (ck : CurveAlg F) =
          (1 - yElem F ^ 4) ^ (2 * k + 1) * yElem F *
            aeval (yElem F) (derivative^[2 * k + 1] (expand F 2 p)) := by
      refine ⟨xySub * bk, I.mul_mem_left xySub hbk, ?_⟩
      simp only [xySub, Subalgebra.coe_mul, hbk_val]
      calc
        xElem F * yElem F *
            (xElem F * (1 - yElem F ^ 4) ^ (2 * k) *
              aeval (yElem F) (derivative^[2 * k + 1] (expand F 2 p)))
          = xElem F ^ 2 * (1 - yElem F ^ 4) ^ (2 * k) * yElem F *
              aeval (yElem F) (derivative^[2 * k + 1] (expand F 2 p)) := by ring
        _ = _ := by rw [xElem_sq, pow_succ']; ring
    obtain ⟨ck, hck, hck_val⟩ := hck_ex
    have hdbk : subalgDeriv F bk ∈ I := hI hbk
    have hdbk_val :
        (subalgDeriv F bk : CurveAlg F) =
          (8 * (k : CurveAlg F) + 2) * yElem F ^ 3 * (1 - yElem F ^ 4) ^ (2 * k) *
              aeval (yElem F) (derivative^[2 * k + 1] (expand F 2 p)) -
            (1 - yElem F ^ 4) ^ (2 * k + 1) *
              aeval (yElem F) (derivative^[2 * (k + 1)] (expand F 2 p)) := by
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep, Function.iterate_succ_apply' derivative (2 * k + 1) (expand F 2 p),
        coe_subalgDeriv_apply, hbk_val, Derivation.leibniz, curveDeriv_aeval_yElem]
      simp only [smul_eq_mul]
      rcases k with _ | r
      · simp only [Nat.mul_zero, pow_zero, mul_one, zero_add, pow_one, Nat.cast_zero,
          curveDeriv_xElem]
        calc
          xElem F * (-xElem F * aeval (yElem F) (derivative (derivative^[1] (expand F 2 p)))) +
              aeval (yElem F) (derivative^[1] (expand F 2 p)) * (2 * yElem F ^ 3)
            = 2 * yElem F ^ 3 * aeval (yElem F) (derivative^[1] (expand F 2 p)) -
                xElem F ^ 2 *
                  aeval (yElem F) (derivative (derivative^[1] (expand F 2 p))) := by ring
          _ = _ := by rw [xElem_sq]; ring
      · have hexp2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [hexp2, Derivation.leibniz, curveDeriv_xElem, curveDeriv_one_sub_yElem_pow_four_pow]
        simp only [smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        set d1 := aeval (yElem F) (derivative^[2 * r + 1 + 1 + 1] (expand F 2 p))
        set d2 := aeval (yElem F) (derivative (derivative^[2 * r + 1 + 1 + 1] (expand F 2 p)))
        calc
          xElem F * (1 - yElem F ^ 4) ^ (2 * r + 1 + 1) * (-xElem F * d2) +
              d1 * (xElem F * (4 * (2 * (r : CurveAlg F) + 1 + 1) *
                  (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ (2 * r + 1))) +
                (1 - yElem F ^ 4) ^ (2 * r + 1 + 1) * (2 * yElem F ^ 3))
            = 2 * yElem F ^ 3 * (1 - yElem F ^ 4) ^ (2 * r + 2) * d1 +
                4 * (2 * (r : CurveAlg F) + 2) * yElem F ^ 3 *
                  (xElem F ^ 2 * (1 - yElem F ^ 4) ^ (2 * r + 1)) * d1 -
                xElem F ^ 2 * (1 - yElem F ^ 4) ^ (2 * r + 2) * d2 := by ring
          _ = _ := by rw [xElem_sq]; ring
    let oneSubY4 : ↥(evenCurveSubalg F) :=
      ⟨1 - yElem F ^ 4, one_sub_yElem_pow_four_mem_evenCurveSubalg F⟩
    let ySq : ↥(evenCurveSubalg F) := ⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩
    refine ⟨?_, ?_⟩
    · refine ⟨(8 * k + 2) • (ySq * ck) - oneSubY4 * subalgDeriv F bk,
        I.sub_mem (I.nsmul_mem (I.mul_mem_left ySq hck) _) (I.mul_mem_left oneSubY4 hdbk), ?_⟩
      rw [Subalgebra.coe_sub, coe_nsmul_evenCurveSubalg, Subalgebra.coe_mul, Subalgebra.coe_mul,
        hck_val, hdbk_val]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ySq, oneSubY4]
      have hexp : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    · refine ⟨((k + 1) * (8 * k + 2)) • (ySq ^ 3 * bk) -
          (k + 1) • (xySub * ySq * subalgDeriv F bk),
        I.sub_mem (I.nsmul_mem (I.mul_mem_left _ hbk) _) (I.nsmul_mem (I.mul_mem_left _ hdbk) _),
        ?_⟩
      rw [Subalgebra.coe_sub, coe_nsmul_evenCurveSubalg, coe_nsmul_evenCurveSubalg,
        Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_mul,
        hbk_val, hdbk_val]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, xySub, ySq]
      have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hexp]
      ring

private lemma subalgSimplicity_pow_mem_imp_one {F : Type*} [Field F] [CharZero F]
    {I : Ideal ↥(evenCurveSubalg F)} (hI : I.IsDifferential (subalgDeriv F)) :
    ∀ k : ℕ,
      (⟨1 - yElem F ^ 4, one_sub_yElem_pow_four_mem_evenCurveSubalg F⟩ :
        ↥(evenCurveSubalg F)) ^ k ∈ I →
      (1 : ↥(evenCurveSubalg F)) ∈ I := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero]
    exact id
  | succ k ih =>
    intro hz
    apply ih
    let z1 : ↥(evenCurveSubalg F) :=
      ⟨1 - yElem F ^ 4, one_sub_yElem_pow_four_mem_evenCurveSubalg F⟩
    let xySub : ↥(evenCurveSubalg F) :=
      ⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩
    let ySq : ↥(evenCurveSubalg F) := ⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩
    have hdz : subalgDeriv F (z1 ^ (k + 1)) ∈ I := hI hz
    have hdz_eq :
        subalgDeriv F (z1 ^ (k + 1)) =
          (4 * (k + 1 : F)) • (xySub * ySq * z1 ^ k) := by
      apply Subtype.ext
      rw [coe_subalgDeriv_apply, coe_fsmul_evenCurveSubalg, Algebra.smul_def (R := F)]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, z1, xySub, ySq,
        curveDeriv_one_sub_yElem_pow_four_pow, map_mul, map_add, map_ofNat, map_natCast, map_one]
      ring
    rw [hdz_eq] at hdz
    have hc4_ne : (4 * (k + 1 : F)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero k)
    have hxy3 : xySub * ySq * z1 ^ k ∈ I := mem_ideal_of_Unit_smul_mem hc4_ne hdz
    have hxypow : xySub * z1 ^ k ∈ I := by
      have h1 := I.add_mem (I.mul_mem_left xySub hz) (I.mul_mem_left ySq hxy3)
      have heq : xySub * z1 ^ (k + 1) + ySq * (xySub * ySq * z1 ^ k) = xySub * z1 ^ k := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, xySub, ySq, z1]
        ring
      rwa [heq] at h1
    have hdxy : subalgDeriv F (xySub * z1 ^ k) ∈ I := hI hxypow
    have hcomb :
        (4 * k + 3) • (z1 ^ (k + 1)) + subalgDeriv F (xySub * z1 ^ k) ∈ I :=
      I.add_mem (I.nsmul_mem hz (4 * k + 3)) hdxy
    have hcomb_eq :
        (4 * k + 3) • (z1 ^ (k + 1)) + subalgDeriv F (xySub * z1 ^ k) =
          (4 * (k : F) + 2) • (z1 ^ k) := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, coe_nsmul_evenCurveSubalg, coe_fsmul_evenCurveSubalg,
        Algebra.smul_def (R := F), coe_subalgDeriv_apply]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_add, map_mul, map_ofNat, map_natCast,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, z1, xySub]
      rcases k with _ | r
      · simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, pow_zero, mul_one,
          curveDeriv_xElem_mul_yElem]
        ring
      · rw [Derivation.leibniz, curveDeriv_xElem_mul_yElem,
          curveDeriv_one_sub_yElem_pow_four_pow]
        simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
        calc
          (4 * ((r : CurveAlg F) + 1) + 3) * (1 - yElem F ^ 4) ^ (r + 1 + 1) +
              (xElem F * yElem F *
                  (4 * ((r : CurveAlg F) + 1) *
                    (xElem F * yElem F ^ 3 * (1 - yElem F ^ 4) ^ r)) +
                (1 - yElem F ^ 4) ^ (r + 1) * (3 * yElem F ^ 4 - 1))
            = (4 * ((r : CurveAlg F) + 1) + 3) * (1 - yElem F ^ 4) ^ (r + 1 + 1) +
                4 * ((r : CurveAlg F) + 1) * yElem F ^ 4 *
                  (xElem F ^ 2 * (1 - yElem F ^ 4) ^ r) +
                (1 - yElem F ^ 4) ^ (r + 1) * (3 * yElem F ^ 4 - 1) := by ring
          _ = _ := by rw [xElem_sq]; ring
    rw [hcomb_eq] at hcomb
    have hc_ne : (4 * (k : F) + 2) ≠ 0 := by
      exact_mod_cast (by omega : (4 * k + 2 : ℕ) ≠ 0)
    exact mem_ideal_of_Unit_smul_mem hc_ne hcomb

/-- Over any field $F$ of characteristic zero, the subalgebra
$A = F\langle 1, y^2, x y \rangle \subseteq \Gamma$ is differentially simple with respect to the
restricted derivation $D$. -/
theorem isSimpleDifferentialRing_subalgDeriv (F : Type*) [Field F] [CharZero F] :
    (subalgDeriv F).IsSimpleDifferentialRing := by
  rw [Derivation.isSimpleDifferentialRing_iff]
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  by_cases htop : I = ⊤
  · exact Or.inr htop
  · left
    have h_inter_Fy2 :
        ∀ p : F[X], ⟨aeval (yElem F ^ 2) p, aeval_yElem_sq_mem_evenCurveSubalg F p⟩ ∈ I →
          p = 0 := by
      intro p hp
      by_contra hp_ne
      let k := p.natDegree
      obtain ⟨uk, huk, huk_val⟩ := (subalgSimplicity_jet_mem hI ⟨_, hp, rfl⟩ k).1
      have hf_ne : expand F 2 p ≠ 0 := (expand_ne_zero zero_lt_two).mpr hp_ne
      have hf_deg : (expand F 2 p).natDegree = 2 * k := by
        rw [natDegree_expand]
        ring
      let z1 : ↥(evenCurveSubalg F) :=
        ⟨1 - yElem F ^ 4, one_sub_yElem_pow_four_mem_evenCurveSubalg F⟩
      have huk_eq :
          uk = (((2 * k).factorial : F) * (expand F 2 p).leadingCoeff) • (z1 ^ (2 * k)) := by
        apply Subtype.ext
        have hd := iterate_derivative_natDegree_eq_C (expand F 2 p)
        rw [hf_deg] at hd
        rw [huk_val, hd, aeval_C, coe_fsmul_evenCurveSubalg, Algebra.smul_def (R := F),
          Subalgebra.coe_pow]
        change (1 - yElem F ^ 4) ^ (2 * k) * _ = _ * (1 - yElem F ^ 4) ^ (2 * k)
        ring
      rw [huk_eq] at huk
      have hc_ne : ((2 * k).factorial : F) * (expand F 2 p).leadingCoeff ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)))
          (leadingCoeff_ne_zero.mpr hf_ne)
      have hpow : z1 ^ (2 * k) ∈ I := mem_ideal_of_Unit_smul_mem hc_ne huk
      exact htop ((Ideal.eq_top_iff_one I).mpr (subalgSimplicity_pow_mem_imp_one hI (2 * k) hpow))
    rw [eq_bot_iff]
    intro u hu
    rw [Ideal.mem_bot]
    obtain ⟨⟨p, q⟩, rfl⟩ := (evenCurveDecomp F).surjective u
    let u_conj : ↥(evenCurveSubalg F) := evenCurveDecomp F (p, -q)
    have hnorm : u_conj * evenCurveDecomp F (p, q) ∈ I := I.mul_mem_left u_conj hu
    have hnorm_eq :
        u_conj * evenCurveDecomp F (p, q) =
          ⟨aeval (yElem F ^ 2) (p ^ 2 - (1 - X ^ 2) * X * q ^ 2),
            aeval_yElem_sq_mem_evenCurveSubalg F _⟩ := by
      apply Subtype.ext
      simp only [u_conj, Subalgebra.coe_mul, coe_evenCurveDecomp_apply, map_neg, map_sub,
        map_pow, map_mul, map_one, aeval_X]
      calc
        (aeval (yElem F ^ 2) p + xElem F * yElem F * -aeval (yElem F ^ 2) q) *
            (aeval (yElem F ^ 2) p + xElem F * yElem F * aeval (yElem F ^ 2) q)
          = aeval (yElem F ^ 2) p ^ 2 -
              xElem F ^ 2 * yElem F ^ 2 * aeval (yElem F ^ 2) q ^ 2 := by ring
        _ = _ := by rw [xElem_sq]; ring
    rw [hnorm_eq] at hnorm
    have hpq_eq : p ^ 2 = (1 - X ^ 2) * X * q ^ 2 :=
      sub_eq_zero.mp (h_inter_Fy2 _ hnorm)
    have hq0 : q = 0 := by
      by_contra hq_ne
      have h1x2_ne : (1 - X ^ 2 : F[X]) ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : F[X] ↦ r.coeff 0) h0
        simp at hc
      have h1x2_deg : (1 - X ^ 2 : F[X]).natDegree = 2 := by
        rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      have hrhs_ne : (1 - X ^ 2) * X * q ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero h1x2_ne X_ne_zero) (pow_ne_zero 2 hq_ne)
      have hp_ne : p ≠ 0 := by
        intro hp0
        rw [hp0, zero_pow two_ne_zero] at hpq_eq
        exact hrhs_ne hpq_eq.symm
      have hlhs_deg : (p ^ 2).natDegree = 2 * p.natDegree := by
        rw [sq, natDegree_mul hp_ne hp_ne]
        omega
      have hrhs_deg : ((1 - X ^ 2) * X * q ^ 2).natDegree = 3 + 2 * q.natDegree := by
        rw [natDegree_mul (mul_ne_zero h1x2_ne X_ne_zero) (pow_ne_zero 2 hq_ne),
          natDegree_mul h1x2_ne X_ne_zero, h1x2_deg, natDegree_X, sq, natDegree_mul hq_ne hq_ne]
        omega
      have hdeg := congrArg Polynomial.natDegree hpq_eq
      rw [hlhs_deg, hrhs_deg] at hdeg
      omega
    have hp0 : p = 0 := by
      rw [hq0, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at hpq_eq
      exact hpq_eq
    subst hp0 hq0
    exact map_zero (evenCurveDecomp F)

/-- Over any field $F$ of characteristic zero, the even subalgebra
$A = F\langle 1, y^2, x y \rangle \subseteq \Gamma$ is an integral domain. -/
theorem isDomain_evenCurveSubalg (F : Type*) [Field F] [CharZero F] :
    IsDomain ↥(evenCurveSubalg F) :=
  (isSimpleDifferentialRing_subalgDeriv F).isDomain

end EvenSubalgebraSimplicity

end Papers.arxiv_1007_2772
