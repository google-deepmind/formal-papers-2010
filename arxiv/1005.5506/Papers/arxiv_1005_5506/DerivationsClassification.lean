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

public import «Papers».arxiv_1005_5506.Derivations

/-!
# Classification of Derivations of Twisted Deformative Schrödinger–Virasoro Lie Algebras

This module completes the formalization of Section 1 / Section 2 of `arXiv:1005.5506v2`
(`main.tex`, lines 97, 120–155, 599–684), constructing the basis-shift isomorphism for
$\mu \in \mathbb{Z}$, the $\mathscr{L}_0$-cohomology steps of Lemma 2.1, the explicit outer
derivations, and the sharp classification of
`LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)` under `ValidParams lam mu`
under standard Lean axioms:

* Basis-shift Lie algebra isomorphism `shiftMuEquiv` for $\mu = k \in \mathbb{Z}$.
* Degree-0 subalgebra `gradeZeroSubalgebra`, scoped $\mathscr{L}_0$-module structure on
  `TwistedDeformSV.gradeSubmodule lam mu n`, and Lemma 2.1 steps (`lemma1_step1`, `lemma1_step2`).
* Explicit derivations `derivD`, `derivNegTwo`, `derivNegOne`, `derivBarNegOne`, and `derivOne`.
* **Formalization note 2**: at $(\lambda, \mu) = (-1, 0)$ (admissible under `ValidParams`), the
  map $\overline{D}_{-1} : Y_n \mapsto n M_n$ equals $\mathrm{ad}(Y_0)$ and is therefore inner
  (`derivBarNegOne_eq_ad_basisY_zero`), refuting the claimed direct summand
  $\mathbb{C}\overline{D}_{-1}$ (`not_disjoint_ad_span_at_negOne_zero`).
* Sharp derivation classification `derivation_classification` (Theorem 2.5) across all cases of
  `ValidParams`, plus explicit `ValidParams` non-vacuity witnesses (`validParams_one_oneThird`,
  `validParams_two_zero`).

## Main declarations

* `Papers.arxiv_1005_5506.derivD`, `derivNegTwo`, `derivNegOne`, `derivBarNegOne`, `derivOne`
* `Papers.arxiv_1005_5506.derivBarNegOne_eq_ad_basisY_zero`, `derivBarNegOne_mem_ad_idealRange`
* `Papers.arxiv_1005_5506.not_disjoint_ad_span_at_negOne_zero`
* `Papers.arxiv_1005_5506.derivation_classification`
* `Papers.arxiv_1005_5506.shiftMuEquiv`, `gradeZeroSubalgebra`
* `Papers.arxiv_1005_5506.lemma1_step1`, `lemma1_step2`
* `Papers.arxiv_1005_5506.validParams_one_oneThird`, `validParams_two_zero`

## Source correspondence

* Section 1 (`arXiv:1005.5506v2`, `main.tex`, line 97): basis-shift isomorphism `shiftMuEquiv`
  reducing $\mu \in \mathbb{Z}$ to $\mu = 0$.
* Section 2 (`arXiv:1005.5506v2`, `main.tex`, lines 120–155, 599–684): Steps 1–2 of Lemma 2.1
  (`lemma1_step1`, `lemma1_step2`), explicit derivations, complements to inner derivations, and
  Theorem 2.5 (`derivation_classification`).

## Formalization notes

* **Formalization note 2**: Section 2 (Theorem 2.5, `main.tex` lines 616, 624, 632 of
  `arXiv:1005.5506v2`) classifies $\overline{D}_{-1}$ ($Y_n \mapsto n M_n$, $L_n, M_n \mapsto 0$)
  as an outer derivation and states $\mathrm{Der}\,\mathscr{L} = \mathrm{ad}\,\mathscr{L} \oplus
  \mathbb{C} D \oplus \mathbb{C} D_{-1} \oplus \mathbb{C}\overline{D}_{-1}$ at
  $(\lambda, \mu) = (-1, 0)$. In fact $\overline{D}_{-1} = \mathrm{ad}(Y_0) \in
  \mathrm{ad}(\mathscr{L})$, so the true direct sum at $(\lambda, \mu) = (-1, 0)$ is
  $\mathrm{ad}\,\mathscr{L} \oplus \mathbb{C} D \oplus \mathbb{C} D_{-1}$.
* Section 2 (Lemma 2.1 Step 2, `main.tex` line 152 of `arXiv:1005.5506v2`) prints
  $(n + 2\mu) c_3^M = 0$ whereas comparing $[L_0, M_n]$ coefficients gives $(m - n) c_3^M = 0$,
  which still yields $c_3^M = 0$ since $n \neq m$ (`lemma1_step2`).
-/

public section

namespace Papers.arxiv_1005_5506

open scoped BigOperators
open TwistedDeformSV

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

/-! ### 3. Explicit outer derivations and Formalization note 2 counterexample -/

section ExplicitDerivations

private lemma lieDerivation_leibniz_of_basis {lam mu : ℂ}
    (f : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu)
    (hLL : ∀ n m : ℤ, f ⁅basisL lam mu n, basisL lam mu m⁆ =
      ⁅basisL lam mu n, f (basisL lam mu m)⁆ - ⁅basisL lam mu m, f (basisL lam mu n)⁆)
    (hLY : ∀ n m : ℤ, f ⁅basisL lam mu n, basisY lam mu m⁆ =
      ⁅basisL lam mu n, f (basisY lam mu m)⁆ - ⁅basisY lam mu m, f (basisL lam mu n)⁆)
    (hYL : ∀ n m : ℤ, f ⁅basisY lam mu n, basisL lam mu m⁆ =
      ⁅basisY lam mu n, f (basisL lam mu m)⁆ - ⁅basisL lam mu m, f (basisY lam mu n)⁆)
    (hYY : ∀ n m : ℤ, f ⁅basisY lam mu n, basisY lam mu m⁆ =
      ⁅basisY lam mu n, f (basisY lam mu m)⁆ - ⁅basisY lam mu m, f (basisY lam mu n)⁆)
    (hLM : ∀ n m : ℤ, f ⁅basisL lam mu n, basisM lam mu m⁆ =
      ⁅basisL lam mu n, f (basisM lam mu m)⁆ - ⁅basisM lam mu m, f (basisL lam mu n)⁆)
    (hML : ∀ n m : ℤ, f ⁅basisM lam mu n, basisL lam mu m⁆ =
      ⁅basisM lam mu n, f (basisL lam mu m)⁆ - ⁅basisL lam mu m, f (basisM lam mu n)⁆)
    (hYM : ∀ n m : ℤ, f ⁅basisY lam mu n, basisM lam mu m⁆ =
      ⁅basisY lam mu n, f (basisM lam mu m)⁆ - ⁅basisM lam mu m, f (basisY lam mu n)⁆)
    (hMY : ∀ n m : ℤ, f ⁅basisM lam mu n, basisY lam mu m⁆ =
      ⁅basisM lam mu n, f (basisY lam mu m)⁆ - ⁅basisY lam mu m, f (basisM lam mu n)⁆)
    (hMM : ∀ n m : ℤ, f ⁅basisM lam mu n, basisM lam mu m⁆ =
      ⁅basisM lam mu n, f (basisM lam mu m)⁆ - ⁅basisM lam mu m, f (basisM lam mu n)⁆)
    (x z : TwistedDeformSV lam mu) :
    f ⁅x, z⁆ = ⁅x, f z⁆ - ⁅z, f x⁆ := by
  have step_right : ∀ a,
      (∀ m, f ⁅a, basisL lam mu m⁆ = ⁅a, f (basisL lam mu m)⁆ - ⁅basisL lam mu m, f a⁆) →
      (∀ m, f ⁅a, basisY lam mu m⁆ = ⁅a, f (basisY lam mu m)⁆ - ⁅basisY lam mu m, f a⁆) →
      (∀ m, f ⁅a, basisM lam mu m⁆ = ⁅a, f (basisM lam mu m)⁆ - ⁅basisM lam mu m, f a⁆) →
      ∀ v, f ⁅a, v⁆ = ⁅a, f v⁆ - ⁅v, f a⁆ := by
    intro a haL haY haM v
    induction v using TwistedDeformSV.induction_on with
    | hzero => simp
    | hadd v₁ v₂ ih₁ ih₂ => simp only [lie_add, add_lie, map_add, ih₁, ih₂]; abel
    | hsmul c v₁ ih => simp only [lie_smul, smul_lie, map_smul, ih, smul_sub]
    | hL m => exact haL m
    | hY m => exact haY m
    | hM m => exact haM m
  induction x using TwistedDeformSV.induction_on with
  | hzero => simp
  | hadd x₁ x₂ ih₁ ih₂ => simp only [add_lie, lie_add, map_add, ih₁, ih₂]; abel
  | hsmul c x₁ ih => simp only [smul_lie, lie_smul, map_smul, ih, smul_sub]
  | hL n => exact step_right _ (hLL n) (hLY n) (hLM n) z
  | hY n => exact step_right _ (hYL n) (hYY n) (hYM n) z
  | hM n => exact step_right _ (hML n) (hMY n) (hMM n) z

private noncomputable def projL (lam mu : ℂ) : TwistedDeformSV lam mu →ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun x := x.l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def projY (lam mu : ℂ) : TwistedDeformSV lam mu →ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun x := x.y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def mapToM (lam mu : ℂ) (w : ℤ → ℂ) :
    (ℤ →₀ ℂ) →ₗ[ℂ] TwistedDeformSV lam mu :=
  Finsupp.lsum ℂ fun n : ℤ ↦ LinearMap.smulRight (LinearMap.id (R := ℂ)) (w n • basisM lam mu n)

@[simp]
private lemma mapToM_single (lam mu : ℂ) (w : ℤ → ℂ) (n : ℤ) (c : ℂ) :
    mapToM lam mu w (Finsupp.single n c) = (c * w n) • basisM lam mu n := by
  simp [mapToM, smul_smul]

private noncomputable def derivDMap (lam mu : ℂ) :
    TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu where
  toFun x := ⟨0, x.y, (2 : ℂ) • x.m⟩
  map_add' x z := by ext <;> simp
  map_smul' c x := by
    refine TwistedDeformSV.ext (by simp) (by simp) ?_
    simp [smul_comm c (2 : ℂ)]

@[simp]
private lemma derivDMap_basisL (lam mu : ℂ) (n : ℤ) :
    derivDMap lam mu (basisL lam mu n) = 0 := by
  ext <;> simp [derivDMap]

@[simp]
private lemma derivDMap_basisY (lam mu : ℂ) (n : ℤ) :
    derivDMap lam mu (basisY lam mu n) = basisY lam mu n := by
  ext <;> simp [derivDMap]

@[simp]
private lemma derivDMap_basisM (lam mu : ℂ) (n : ℤ) :
    derivDMap lam mu (basisM lam mu n) = (2 : ℂ) • basisM lam mu n := by
  ext <;> simp [derivDMap]

/-- The canonical degree-0 outer derivation `D` sending `L_n ↦ 0`, `Y_n ↦ Y_n`, `M_n ↦ 2 M_n`. -/
noncomputable def derivD (lam mu : ℂ) :
    LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu) where
  toLinearMap := derivDMap lam mu
  leibniz' x z := by
    refine lieDerivation_leibniz_of_basis _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z <;>
      intro n m <;>
      simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
        lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
        lie_basisM_basisM, map_smul, map_zero, derivDMap_basisL, derivDMap_basisY,
        derivDMap_basisM, lie_smul, lie_zero, sub_zero, zero_sub, smul_zero]
    · rw [add_comm m n, ← neg_smul]
    · rw [add_comm m n, smul_smul, ← sub_smul]; congr 1; push_cast; ring
    · simp only [smul_smul]; congr 1; ring
    · rw [add_comm m n]; simp only [smul_smul, ← neg_smul]; congr 1; ring

@[simp]
lemma derivD_basisL (lam mu : ℂ) (n : ℤ) :
    derivD lam mu (basisL lam mu n) = 0 := by
  simp [derivD]

@[simp]
lemma derivD_basisY (lam mu : ℂ) (n : ℤ) :
    derivD lam mu (basisY lam mu n) = basisY lam mu n := by
  simp [derivD]

@[simp]
lemma derivD_basisM (lam mu : ℂ) (n : ℤ) :
    derivD lam mu (basisM lam mu n) = (2 : ℂ) • basisM lam mu n := by
  simp [derivD]

/-- Outer derivation `D_{-2}` for `(λ, μ) = (-2, 0)` sending `L_n ↦ n^3 M_n`,
`Y_n ↦ 0`, `M_n ↦ 0`. -/
noncomputable def derivNegTwo :
    LieDerivation ℂ (TwistedDeformSV (-2) 0) (TwistedDeformSV (-2) 0) where
  toLinearMap := (mapToM (-2) 0 fun n ↦ (n : ℂ) ^ 3).comp (projL (-2) 0)
  leibniz' x z := by
    refine lieDerivation_leibniz_of_basis _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z <;>
      intro n m <;>
      simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
        lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
        lie_basisM_basisM, map_smul, map_zero, LinearMap.coe_comp, Function.comp_apply, projL,
        LinearMap.coe_mk, AddHom.coe_mk, basisL_l, basisY_l, basisM_l, mapToM_single, one_mul,
        lie_smul, smul_zero, lie_zero, sub_zero]
    simp only [smul_smul, add_comm m n, ← sub_smul]
    congr 1; push_cast; ring

@[simp]
lemma derivNegTwo_basisL (n : ℤ) :
    derivNegTwo (basisL (-2) 0 n) = (n : ℂ) ^ 3 • basisM (-2) 0 n := by
  simp [derivNegTwo, projL]

@[simp]
lemma derivNegTwo_basisY (n : ℤ) :
    derivNegTwo (basisY (-2) 0 n) = 0 := by
  simp [derivNegTwo, projL]

@[simp]
lemma derivNegTwo_basisM (n : ℤ) :
    derivNegTwo (basisM (-2) 0 n) = 0 := by
  simp [derivNegTwo, projL]

/-- Outer derivation `D_{-1}` for `(λ, μ) = (-1, 0)` sending `L_n ↦ n^2 M_n`,
`Y_n ↦ 0`, `M_n ↦ 0`. -/
noncomputable def derivNegOne :
    LieDerivation ℂ (TwistedDeformSV (-1) 0) (TwistedDeformSV (-1) 0) where
  toLinearMap := (mapToM (-1) 0 fun n ↦ (n : ℂ) ^ 2).comp (projL (-1) 0)
  leibniz' x z := by
    refine lieDerivation_leibniz_of_basis _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z <;>
      intro n m <;>
      simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
        lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
        lie_basisM_basisM, map_smul, map_zero, LinearMap.coe_comp, Function.comp_apply, projL,
        LinearMap.coe_mk, AddHom.coe_mk, basisL_l, basisY_l, basisM_l, mapToM_single, one_mul,
        lie_smul, smul_zero, lie_zero, sub_zero]
    simp only [smul_smul, add_comm m n, ← sub_smul]
    congr 1; push_cast; ring

@[simp]
lemma derivNegOne_basisL (n : ℤ) :
    derivNegOne (basisL (-1) 0 n) = (n : ℂ) ^ 2 • basisM (-1) 0 n := by
  simp [derivNegOne, projL]

@[simp]
lemma derivNegOne_basisY (n : ℤ) :
    derivNegOne (basisY (-1) 0 n) = 0 := by
  simp [derivNegOne, projL]

@[simp]
lemma derivNegOne_basisM (n : ℤ) :
    derivNegOne (basisM (-1) 0 n) = 0 := by
  simp [derivNegOne, projL]

/-- The derivation `\overline{D}_{-1}` for `(λ, μ) = (-1, 0)` sending `L_n ↦ 0`,
`Y_n ↦ n M_n`, `M_n ↦ 0`. -/
noncomputable def derivBarNegOne :
    LieDerivation ℂ (TwistedDeformSV (-1) 0) (TwistedDeformSV (-1) 0) where
  toLinearMap := (mapToM (-1) 0 fun n ↦ (n : ℂ)).comp (projY (-1) 0)
  leibniz' x z := by
    refine lieDerivation_leibniz_of_basis _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z <;>
      intro n m <;>
      simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
        lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
        lie_basisM_basisM, map_smul, map_zero, LinearMap.coe_comp, Function.comp_apply, projY,
        LinearMap.coe_mk, AddHom.coe_mk, basisL_y, basisY_y, basisM_y, mapToM_single, one_mul,
        lie_smul, smul_zero, lie_zero, sub_zero, zero_sub]
    · simp only [smul_smul]; congr 1; push_cast; ring
    · rw [add_comm m n, ← neg_smul]; simp only [smul_smul]; congr 1; push_cast; ring

@[simp]
lemma derivBarNegOne_basisL (n : ℤ) :
    derivBarNegOne (basisL (-1) 0 n) = 0 := by
  simp [derivBarNegOne, projY]

@[simp]
lemma derivBarNegOne_basisY (n : ℤ) :
    derivBarNegOne (basisY (-1) 0 n) = (n : ℂ) • basisM (-1) 0 n := by
  simp [derivBarNegOne, projY]

@[simp]
lemma derivBarNegOne_basisM (n : ℤ) :
    derivBarNegOne (basisM (-1) 0 n) = 0 := by
  simp [derivBarNegOne, projY]

/-- Outer derivation `D_1` for `(λ, μ) = (1, 0)` sending `L_n ↦ 0`, `Y_n ↦ M_n`, `M_n ↦ 0`. -/
noncomputable def derivOne :
    LieDerivation ℂ (TwistedDeformSV 1 0) (TwistedDeformSV 1 0) where
  toLinearMap := (mapToM 1 0 fun _ ↦ (1 : ℂ)).comp (projY 1 0)
  leibniz' x z := by
    refine lieDerivation_leibniz_of_basis _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z <;>
      intro n m <;>
      simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
        lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
        lie_basisM_basisM, map_smul, map_zero, LinearMap.coe_comp, Function.comp_apply, projY,
        LinearMap.coe_mk, AddHom.coe_mk, basisL_y, basisY_y, basisM_y, mapToM_single, mul_one,
        one_mul, one_smul, smul_zero, lie_zero, sub_zero, zero_sub]
    · congr 1; ring
    · rw [add_comm m n, ← neg_smul]; congr 1; ring

@[simp]
lemma derivOne_basisL (n : ℤ) :
    derivOne (basisL 1 0 n) = 0 := by
  simp [derivOne, projY]

@[simp]
lemma derivOne_basisY (n : ℤ) :
    derivOne (basisY 1 0 n) = basisM 1 0 n := by
  simp [derivOne, projY]

@[simp]
lemma derivOne_basisM (n : ℤ) :
    derivOne (basisM 1 0 n) = 0 := by
  simp [derivOne, projY]

private lemma lieDerivation_ext {lam mu : ℂ}
    {d₁ d₂ : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hL : ∀ n, d₁ (basisL lam mu n) = d₂ (basisL lam mu n))
    (hY : ∀ n, d₁ (basisY lam mu n) = d₂ (basisY lam mu n))
    (hM : ∀ n, d₁ (basisM lam mu n) = d₂ (basisM lam mu n)) : d₁ = d₂ :=
  LieDerivation.ext fun x ↦
    LinearMap.congr_fun
      (linearMap_ext (f := (d₁ : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu))
        (g := (d₂ : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu)) hL hY hM) x

/-- Identity `\overline{D}_{-1} = \mathrm{ad}(Y_0)` at `(λ, μ) = (-1, 0)`. -/
theorem derivBarNegOne_eq_ad_basisY_zero :
    derivBarNegOne =
      LieDerivation.ad ℂ (TwistedDeformSV (-1) 0) (basisY (-1) 0 0) :=
  lieDerivation_ext
    (fun n ↦ by simp [LieDerivation.ad_apply_apply])
    (fun n ↦ by simp [LieDerivation.ad_apply_apply])
    (fun n ↦ by simp [LieDerivation.ad_apply_apply])

/-- `derivBarNegOne` is an inner derivation (`∈ ad.idealRange`). -/
theorem derivBarNegOne_mem_ad_idealRange :
    derivBarNegOne ∈ (LieDerivation.ad ℂ (TwistedDeformSV (-1) 0)).idealRange :=
  LieDerivation.mem_ad_idealRange_iff.mpr ⟨basisY (-1) 0 0, derivBarNegOne_eq_ad_basisY_zero.symm⟩

/-- At `(λ, μ) = (-1, 0)` (which satisfies `ValidParams (-1) 0`), `derivBarNegOne` is nonzero
and inner (`∈ ad.idealRange`), so `ad ℒ` and `span {derivD (-1) 0, derivNegOne, derivBarNegOne}`
are not disjoint and do not form a direct sum. -/
theorem not_disjoint_ad_span_at_negOne_zero :
    ValidParams (-1 : ℂ) 0 ∧
      derivBarNegOne ≠ 0 ∧
      ¬ Disjoint (LieDerivation.ad ℂ (TwistedDeformSV (-1) 0)).idealRange.toSubmodule
        (Submodule.span ℂ {derivD (-1) 0, derivNegOne, derivBarNegOne}) := by
  refine ⟨Or.inl ⟨rfl, by norm_num⟩, ?_, ?_⟩
  · intro h0
    have h := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 1)
      (LieDerivation.congr_fun h0 (basisY (-1) 0 1))
    simp at h
  · intro hdisj
    have hmem_ad : derivBarNegOne ∈
        (LieDerivation.ad ℂ (TwistedDeformSV (-1) 0)).idealRange.toSubmodule :=
      derivBarNegOne_mem_ad_idealRange
    have hmem_sp : derivBarNegOne ∈
        Submodule.span ℂ {derivD (-1) 0, derivNegOne, derivBarNegOne} :=
      Submodule.subset_span (by simp)
    have hzero : derivBarNegOne = 0 := Submodule.disjoint_def.mp hdisj _ hmem_ad hmem_sp
    have h := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 1)
      (LieDerivation.congr_fun hzero (basisY (-1) 0 1))
    simp at h

/-- Linear independence of `{D, D_{-1}, \overline{D}_{-1}}` at `(λ, μ) = (-1, 0)`. -/
theorem linearIndependent_derivD_derivNegOne_derivBarNegOne :
    LinearIndependent ℂ ![derivD (-1) 0, derivNegOne, derivBarNegOne] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  change g 0 • derivD (-1) 0 + g 1 • derivNegOne + g 2 • derivBarNegOne = 0 at hg
  have hy0 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.y 0)
    (LieDerivation.congr_fun hg (basisY (-1) 0 0))
  simp only [LieDerivation.add_apply, LieDerivation.smul_apply, derivD_basisY, derivNegOne_basisY,
    derivBarNegOne_basisY, Int.cast_zero, zero_smul, smul_zero, add_zero, smul_y,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisY_y,
    Finsupp.single_eq_same, mul_one, zero_y, Finsupp.coe_zero, Pi.zero_apply,
    LieDerivation.zero_apply] at hy0
  have hmL1 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 1)
    (LieDerivation.congr_fun hg (basisL (-1) 0 1))
  simp only [LieDerivation.add_apply, LieDerivation.smul_apply, derivD_basisL, derivNegOne_basisL,
    derivBarNegOne_basisL, smul_zero, zero_add, add_zero, smul_m,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m, Finsupp.single_eq_same,
    mul_one, Int.cast_one, one_pow, LieDerivation.zero_apply, zero_m, Finsupp.coe_zero,
    Pi.zero_apply] at hmL1
  have hmY1 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 1)
    (LieDerivation.congr_fun hg (basisY (-1) 0 1))
  simp only [LieDerivation.add_apply, LieDerivation.smul_apply, derivD_basisY, derivNegOne_basisY,
    derivBarNegOne_basisY, smul_zero, add_zero, add_m, smul_m, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, basisY_m, basisM_m, Finsupp.coe_zero, Pi.zero_apply,
    zero_add, Int.cast_one, Finsupp.single_eq_same, mul_one, LieDerivation.zero_apply,
    zero_m] at hmY1
  fin_cases i <;> [exact hy0; exact hmL1; exact hmY1]

end ExplicitDerivations

/-! ### 4. Sharp classification of derivations (Theorem 2.5) -/

section Classification

private lemma ad_basisY_y_diag {lam mu : ℂ} (z : TwistedDeformSV lam mu) (n : ℤ) :
    ⁅z, basisY lam mu n⁆.y n = z.l 0 * ((n : ℂ) + mu) := by
  rw [lie_y_apply]
  simp only [basisY_l, basisY_y, Finsupp.sum_zero_index]
  simp only [Finsupp.sum, Finset.sum_const_zero, add_zero, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, mul_one]
  by_cases h0 : (0 : ℤ) ∈ z.l.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; split_ifs with h <;> [omega; rfl]
    · intro h; exact absurd h0 h
  · rw [Finsupp.notMem_support_iff.mp h0, zero_mul, Finset.sum_eq_zero]
    intro i hi
    split_ifs with h
    · have : i = 0 := by omega
      subst this; exact absurd hi h0
    · rfl

private lemma ad_basisL_m_diag {lam : ℂ} (z : TwistedDeformSV lam 0) (n : ℤ) :
    ⁅z, basisL lam 0 n⁆.m n = z.m 0 * (lam * (n : ℂ)) := by
  rw [lie_m_apply]
  simp only [basisL_l, basisL_y, basisL_m, Finsupp.sum_zero_index]
  simp only [Finsupp.sum, Finset.sum_const_zero, add_zero, zero_add,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, mul_one]
  by_cases h0 : (0 : ℤ) ∈ z.m.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; split_ifs with h <;> [omega; rfl]
    · intro h; exact absurd h0 h
  · rw [Finsupp.notMem_support_iff.mp h0, zero_mul, Finset.sum_eq_zero]
    intro i hi
    split_ifs with h
    · have : i = 0 := by omega
      subst this; exact absurd hi h0
    · rfl

private lemma ad_basisY_zero_m_zero (z : TwistedDeformSV 1 0) :
    ⁅z, basisY 1 0 0⁆.m 0 = 0 := by
  rw [lie_m_apply]
  simp only [basisY_l, basisY_y, basisY_m, Finsupp.sum_zero_index]
  simp only [Finsupp.sum, Finset.sum_const_zero, add_zero, zero_add,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, mul_one]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · have hi : i = 0 := by omega
    subst hi; simp
  · rfl

private lemma coeff_derivD_eq_zero_of_ad_eq {lam mu : ℂ} (z : TwistedDeformSV lam mu)
    (c₁ : ℂ) (D₀ : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu))
    (hD0 : ∀ n : ℤ, (D₀ (basisY lam mu n)).y n = 0)
    (heq : LieDerivation.ad ℂ (TwistedDeformSV lam mu) z = c₁ • derivD lam mu + D₀) :
    c₁ = 0 := by
  have ev0 := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y 0)
    (LieDerivation.congr_fun heq (basisY lam mu 0))
  have ev1 := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y 1)
    (LieDerivation.congr_fun heq (basisY lam mu 1))
  simp only [LieDerivation.ad_apply_apply, LieDerivation.add_apply, LieDerivation.smul_apply,
    derivD_basisY, add_y, smul_y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, basisY_y, Finsupp.single_eq_same, mul_one, hD0, add_zero, ad_basisY_y_diag]
    at ev0 ev1
  push_cast at ev0 ev1
  have hzl : z.l 0 = 0 := by linear_combination ev1 - ev0
  linear_combination -ev0 + mu * hzl

lemma derivD_ne_zero (lam mu : ℂ) : derivD lam mu ≠ 0 := by
  intro h0
  have h := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y 0)
    (LieDerivation.congr_fun h0 (basisY lam mu 0))
  simp at h

private lemma derZero_eq_ad_plus_derivD_basisM {lam mu : ℂ} (hValid : ValidParams lam mu)
    {d₀ D_extra : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (hd₀ : d₀ ∈ derZeroSubmodule lam mu) (cL cY cM cD : ℂ)
    (hcL : cL = (d₀ (basisL lam mu 1)).l 1)
    (hcD : cD = (d₀ (basisY lam mu 0)).y 0 - cL * mu)
    (hDm : ∀ n, D_extra (basisM lam mu n) = 0) (n : ℤ) :
    d₀ (basisM lam mu n) =
      ⁅cL • basisL lam mu 0 + cY • basisY lam mu 0 + cM • basisM lam mu 0,
        basisM lam mu n⁆ +
        (cD • derivD lam mu (basisM lam mu n) + D_extra (basisM lam mu n)) := by
  have hl4 := derZero_lemma4 hValid hd₀ n
  rw [derZero_apply_basisM hd₀ n]
  change fM₁ d₀ n • _ + fM₂ d₀ n • _ + fM₃ d₀ n • _ =
    ⁅cL • basisL lam mu 0 + cY • basisY lam mu 0 + cM • basisM lam mu 0, basisM lam mu n⁆ +
      (cD • derivD lam mu (basisM lam mu n) + D_extra (basisM lam mu n))
  have hf1 : fM₁ d₀ n = 0 := hl4.1
  have hf2 : fM₂ d₀ n = 0 := hl4.2.1
  have hf3 : fM₃ d₀ n = cL * (n : ℂ) + 2 * (d₀ (basisY lam mu 0)).y 0 := by
    rw [hcL]; exact hl4.2.2
  simp only [hf1, hf2, hf3, add_lie, smul_lie, lie_basisL_basisM, lie_basisY_basisM,
    lie_basisM_basisM, derivD_basisM, hDm n, smul_zero, add_zero, zero_smul, zero_add, smul_smul,
    Int.cast_zero, mul_zero, sub_zero]
  rw [hcD, ← add_smul]
  congr 1
  ring

private lemma mem_ad_sup_span_pair {lam mu : ℂ}
    {d₀ D₁ D₂ : LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)}
    (α : TwistedDeformSV lam mu) (c₁ c₂ : ℂ)
    (heq : d₀ = LieDerivation.ad ℂ (TwistedDeformSV lam mu) α + (c₁ • D₁ + c₂ • D₂)) :
    d₀ ∈ (LieDerivation.ad ℂ (TwistedDeformSV lam mu)).idealRange.toSubmodule ⊔
      Submodule.span ℂ {D₁, D₂} := by
  rw [heq]
  refine Submodule.add_mem_sup (LieDerivation.mem_ad_idealRange_iff.mpr ⟨α, rfl⟩) ?_
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma isCompl_ad_span_derivD_generic {lam mu : ℂ} (hValid : ValidParams lam mu)
    (hcase : mu ≠ 0 ∨ (mu = 0 ∧ lam ≠ -2 ∧ lam ≠ -1 ∧ lam ≠ 1)) :
    IsCompl (LieDerivation.ad ℂ (TwistedDeformSV lam mu)).idealRange.toSubmodule
      (Submodule.span ℂ {derivD lam mu}) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro d hd_ad hd_sp
    obtain ⟨z, rfl⟩ := LieDerivation.mem_ad_idealRange_iff.mp hd_ad
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hd_sp
    have hc0 : c₁ = 0 := coeff_derivD_eq_zero_of_ad_eq z c₁ 0 (fun _ ↦ rfl)
      (by simpa using hc₁.symm)
    rw [← hc₁, hc0, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro d _
    obtain ⟨d₀, hd₀, z, rfl⟩ := exists_add_ad_of_derivation hValid d
    have hd₀_in : d₀ ∈
        (LieDerivation.ad ℂ (TwistedDeformSV lam mu)).idealRange.toSubmodule ⊔
          Submodule.span ℂ {derivD lam mu} := by
      have hl2 := derZero_lemma2 hValid hd₀
      have hl3 := derZero_lemma3 hValid hd₀
      dsimp only at hl2 hl3
      set a := (d₀ (basisL lam mu 1)).l 1
      set b := (d₀ (basisL lam mu 1)).y 1
      set cbar := (d₀ (basisL lam mu 1)).m 1
      set e := (d₀ (basisL lam mu 0)).y 0
      set ebar := (d₀ (basisL lam mu 0)).m 0
      set abar := (d₀ (basisY lam mu 0)).y 0
      rcases hcase with hmu | ⟨rfl, hm2, hm1, hp1⟩
      · have hnot : ¬ ∃ k : ℤ, mu = (k : ℂ) := hValid.not_int_of_mu_ne_zero hmu
        let α : TwistedDeformSV lam mu :=
          a • basisL lam mu 0 - (e / mu) • basisY lam mu 0 - (ebar / (2 * mu)) • basisM lam mu 0
        have heq : d₀ =
            LieDerivation.ad ℂ (TwistedDeformSV lam mu) α + (abar - a * mu) • derivD lam mu := by
          refine lieDerivation_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
          · rw [derZero_apply_basisL hd₀ n]
            have hf1 : fL₁ d₀ n = a * n := hl2.1 n
            have hf2 : fL₂ d₀ n = e / (2 * mu) * (2 * mu - (lam + 1) * n) := (hl2.2.1 n).1 hnot
            have hf3 : fL₃ d₀ n = ebar / (2 * mu) * (2 * mu - lam * n) := hl2.2.2.1 hnot n
            simp only [hf1, hf2, hf3, α, LieDerivation.add_apply, LieDerivation.smul_apply,
              LieDerivation.ad_apply_apply, sub_lie, smul_lie, lie_basisL_basisL, lie_basisY_basisL,
              lie_basisM_basisL, derivD_basisL, smul_zero, add_zero, zero_add, smul_smul]
            simp only [sub_eq_add_neg, ← neg_smul]
            have h2mu : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu
            refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
            · congr 1; push_cast; ring
            · congr 1; field_simp; ring
            · congr 1; field_simp; ring
          · rw [derZero_apply_basisY hd₀ n]
            have hf1 : fY₁ d₀ n = 0 := hl3.1 n
            have hf2 : fY₂ d₀ n = a * n + abar := hl3.2.1 n
            have hf3 : fY₃ d₀ n = -(e / mu) * n := hl3.2.2.1 hmu n
            simp only [hf1, hf2, hf3, α, LieDerivation.add_apply, LieDerivation.smul_apply,
              LieDerivation.ad_apply_apply, sub_lie, smul_lie, lie_basisL_basisY, lie_basisY_basisY,
              lie_basisM_basisY, derivD_basisY, smul_zero, sub_zero, zero_smul, zero_add, smul_smul]
            simp only [sub_eq_add_neg, ← neg_smul]
            rw [add_right_comm, ← add_smul]
            refine congr_arg₂ (· + ·) ?_ ?_ <;>
              · congr 1; push_cast; ring
          · simpa only [α, sub_eq_add_neg, neg_smul, LieDerivation.add_apply,
              LieDerivation.ad_apply_apply, LieDerivation.smul_apply, LieDerivation.zero_apply,
              add_zero] using derZero_eq_ad_plus_derivD_basisM hValid hd₀ a (-(e / mu))
              (-(ebar / (2 * mu))) (abar - a * mu) rfl rfl (D_extra := 0) (fun _ ↦ rfl) n
        rw [heq]
        exact Submodule.add_mem_sup
          (LieDerivation.mem_ad_idealRange_iff.mpr ⟨α, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · have hlam0 : lam ≠ 0 := hValid.lam_ne_zero_of_mu_eq_zero rfl
        have hlam1 : 1 + lam ≠ 0 := fun hc ↦ hm1 (by linear_combination hc)
        let β : TwistedDeformSV lam 0 :=
          a • basisL lam 0 0 + (2 * b / (1 + lam)) • basisY lam 0 0 +
            (cbar / lam) • basisM lam 0 0
        have heq : d₀ = LieDerivation.ad ℂ (TwistedDeformSV lam 0) β + abar • derivD lam 0 := by
          refine lieDerivation_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
          · rw [derZero_apply_basisL hd₀ n]
            have hf1 : fL₁ d₀ n = a * n := hl2.1 n
            have hf2 : fL₂ d₀ n = b * n := by simpa [fL₂, hm1] using (hl2.2.1 n).2 rfl
            have hf3 : fL₃ d₀ n = cbar * n := by simpa [fL₃, hm2, hm1] using hl2.2.2.2 rfl n
            simp only [hf1, hf2, hf3, β, LieDerivation.add_apply, LieDerivation.smul_apply,
              LieDerivation.ad_apply_apply, add_lie, smul_lie, lie_basisL_basisL, lie_basisY_basisL,
              lie_basisM_basisL, derivD_basisL, smul_zero, add_zero, zero_add, smul_smul]
            refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
            · congr 1; push_cast; ring
            · congr 1; field_simp; ring
            · congr 1; field_simp; ring
          · rw [derZero_apply_basisY hd₀ n]
            have hf1 : fY₁ d₀ n = 0 := hl3.1 n
            have hf2 : fY₂ d₀ n = a * n + abar := hl3.2.1 n
            have hf3 : fY₃ d₀ n = 2 * b / (1 + lam) * n := by
              simpa [fY₃, hm1, hp1] using hl3.2.2.2 rfl n
            simp only [hf1, hf2, hf3, β, LieDerivation.add_apply, LieDerivation.smul_apply,
              LieDerivation.ad_apply_apply, add_lie, smul_lie, lie_basisL_basisY, lie_basisY_basisY,
              lie_basisM_basisY, derivD_basisY, smul_zero, add_zero, zero_smul, zero_add, smul_smul]
            rw [add_right_comm, ← add_smul]
            refine congr_arg₂ (· + ·) ?_ ?_ <;>
              · congr 1; push_cast; ring
          · simpa only [β, LieDerivation.add_apply, LieDerivation.ad_apply_apply,
              LieDerivation.smul_apply, LieDerivation.zero_apply, add_zero] using
              derZero_eq_ad_plus_derivD_basisM hValid hd₀ a (2 * b / (1 + lam)) (cbar / lam) abar
                rfl (by simp [abar, a]) (D_extra := 0) (fun _ ↦ rfl) n
        rw [heq]
        exact Submodule.add_mem_sup
          (LieDerivation.mem_ad_idealRange_iff.mpr ⟨β, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    exact Submodule.add_mem _ hd₀_in
      (Submodule.mem_sup_left (LieDerivation.mem_ad_idealRange_iff.mpr ⟨z, rfl⟩))

private lemma isCompl_ad_span_at_negTwo_zero :
    IsCompl (LieDerivation.ad ℂ (TwistedDeformSV (-2) 0)).idealRange.toSubmodule
      (Submodule.span ℂ {derivD (-2) 0, derivNegTwo}) ∧
    LinearIndependent ℂ ![derivD (-2) 0, derivNegTwo] := by
  have hValid : ValidParams (-2 : ℂ) 0 := Or.inl ⟨rfl, by norm_num⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro d hd_ad hd_sp
    obtain ⟨z, rfl⟩ := LieDerivation.mem_ad_idealRange_iff.mp hd_ad
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hd_sp
    have hc₁ : c₁ = 0 := coeff_derivD_eq_zero_of_ad_eq z c₁ (c₂ • derivNegTwo)
      (fun n ↦ by simp) hc.symm
    rw [hc₁, zero_smul, zero_add] at hc
    have ev1 := congr_arg (fun u : TwistedDeformSV (-2) 0 ↦ u.m 1)
      (LieDerivation.congr_fun hc.symm (basisL (-2) 0 1))
    have ev2 := congr_arg (fun u : TwistedDeformSV (-2) 0 ↦ u.m 2)
      (LieDerivation.congr_fun hc.symm (basisL (-2) 0 2))
    simp only [LieDerivation.ad_apply_apply, LieDerivation.smul_apply, derivNegTwo_basisL, smul_m,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m, Finsupp.single_eq_same, mul_one,
      ad_basisL_m_diag] at ev1 ev2
    norm_num at ev1 ev2
    have hc₂ : c₂ = 0 := by linear_combination (2 * ev1 - ev2) / 6
    rw [← hc, hc₂, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro d _
    obtain ⟨d₀, hd₀, z, rfl⟩ := exists_add_ad_of_derivation hValid d
    have hd₀_in : d₀ ∈
        (LieDerivation.ad ℂ (TwistedDeformSV (-2) 0)).idealRange.toSubmodule ⊔
          Submodule.span ℂ {derivD (-2) 0, derivNegTwo} := by
      have hl2 := derZero_lemma2 hValid hd₀
      have hl3 := derZero_lemma3 hValid hd₀
      dsimp only at hl2 hl3
      set a := (d₀ (basisL (-2) 0 1)).l 1
      set b := (d₀ (basisL (-2) 0 1)).y 1
      set c := (d₀ (basisL (-2) 0 2)).m 2
      set cbar := (d₀ (basisL (-2) 0 1)).m 1
      set abar := (d₀ (basisY (-2) 0 0)).y 0
      let α₁ : TwistedDeformSV (-2) 0 :=
        a • basisL (-2) 0 0 - (2 * b) • basisY (-2) 0 0 + ((c - 8 * cbar) / 12) • basisM (-2) 0 0
      have heq : d₀ = LieDerivation.ad ℂ (TwistedDeformSV (-2) 0) α₁ +
          (abar • derivD (-2) 0 + ((c - 2 * cbar) / 6) • derivNegTwo) := by
        refine lieDerivation_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
        · rw [derZero_apply_basisL hd₀ n]
          have hf1 : fL₁ d₀ n = a * n := hl2.1 n
          have hf2 : fL₂ d₀ n = b * n := by simpa [fL₂] using (hl2.2.1 n).2 rfl
          have hf3 : fL₃ d₀ n =
              c / 6 * ((n : ℂ) ^ 3 - n) - cbar / 3 * ((n : ℂ) ^ 3 - 4 * n) := by
            simpa [fL₃] using hl2.2.2.2 rfl n
          simp only [hf1, hf2, hf3, α₁, LieDerivation.add_apply, LieDerivation.smul_apply,
            LieDerivation.ad_apply_apply, add_lie, sub_lie, smul_lie, lie_basisL_basisL,
            lie_basisY_basisL, lie_basisM_basisL, derivD_basisL, derivNegTwo_basisL, smul_zero,
            zero_add, smul_smul]
          simp only [sub_eq_add_neg, ← neg_smul]
          have h_reassoc :
              ∀ x₁ x₂ x₃ x₄ : TwistedDeformSV (-2) 0,
                x₁ + x₂ + x₃ + x₄ = (x₁ + x₂) + (x₃ + x₄) := fun _ _ _ _ ↦ by abel
          rw [h_reassoc, ← add_smul]
          refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_ <;>
            · congr 1; push_cast; ring
        · rw [derZero_apply_basisY hd₀ n]
          have hf1 : fY₁ d₀ n = 0 := hl3.1 n
          have hf2 : fY₂ d₀ n = a * n + abar := hl3.2.1 n
          have hf3 : fY₃ d₀ n = -2 * b * n := by
            have h := hl3.2.2.2 rfl n
            dsimp [fY₃] at h ⊢
            rw [h]
            norm_num
            ring
          simp only [hf1, hf2, hf3, α₁, LieDerivation.add_apply, LieDerivation.smul_apply,
            LieDerivation.ad_apply_apply, add_lie, sub_lie, smul_lie, lie_basisL_basisY,
            lie_basisY_basisY, lie_basisM_basisY, derivD_basisY, derivNegTwo_basisY, smul_zero,
            add_zero, zero_smul, zero_add, smul_smul]
          simp only [sub_eq_add_neg, ← neg_smul]
          rw [add_right_comm, ← add_smul]
          refine congr_arg₂ (· + ·) ?_ ?_ <;>
            · congr 1; push_cast; ring
        · simpa only [α₁, sub_eq_add_neg, neg_smul, LieDerivation.add_apply,
            LieDerivation.ad_apply_apply, LieDerivation.smul_apply] using
            derZero_eq_ad_plus_derivD_basisM hValid hd₀ a (-(2 * b)) ((c - 8 * cbar) / 12) abar
              rfl (by simp [abar, a]) (D_extra := ((c - 2 * cbar) / 6) • derivNegTwo)
              (fun k ↦ by simp) n
      exact mem_ad_sup_span_pair α₁ abar ((c - 2 * cbar) / 6) heq
    exact Submodule.add_mem _ hd₀_in
      (Submodule.mem_sup_left (LieDerivation.mem_ad_idealRange_iff.mpr ⟨z, rfl⟩))
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hy0 := congr_arg (fun u : TwistedDeformSV (-2) 0 ↦ u.y 0)
      (LieDerivation.congr_fun hg (basisY (-2) 0 0))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LieDerivation.add_apply,
      LieDerivation.smul_apply, derivD_basisY, derivNegTwo_basisY, smul_zero, add_zero, smul_y,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisY_y, Finsupp.single_eq_same, mul_one,
      LieDerivation.zero_apply, zero_y, Finsupp.coe_zero, Pi.zero_apply] at hy0
    have hm1 := congr_arg (fun u : TwistedDeformSV (-2) 0 ↦ u.m 1)
      (LieDerivation.congr_fun hg (basisL (-2) 0 1))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LieDerivation.add_apply,
      LieDerivation.smul_apply, derivD_basisL, derivNegTwo_basisL, smul_zero, zero_add, smul_m,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m, Finsupp.single_eq_same, mul_one,
      Int.cast_one, one_pow, LieDerivation.zero_apply, zero_m, Finsupp.coe_zero, Pi.zero_apply]
      at hm1
    fin_cases i
    · exact hy0
    · exact hm1

private lemma isCompl_ad_span_at_negOne_zero :
    IsCompl (LieDerivation.ad ℂ (TwistedDeformSV (-1) 0)).idealRange.toSubmodule
      (Submodule.span ℂ {derivD (-1) 0, derivNegOne}) ∧
    LinearIndependent ℂ ![derivD (-1) 0, derivNegOne] := by
  have hValid : ValidParams (-1 : ℂ) 0 := Or.inl ⟨rfl, by norm_num⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro d hd_ad hd_sp
    obtain ⟨z, rfl⟩ := LieDerivation.mem_ad_idealRange_iff.mp hd_ad
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hd_sp
    have hc₁ : c₁ = 0 := coeff_derivD_eq_zero_of_ad_eq z c₁ (c₂ • derivNegOne)
      (fun n ↦ by simp) hc.symm
    rw [hc₁, zero_smul, zero_add] at hc
    have ev1 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 1)
      (LieDerivation.congr_fun hc.symm (basisL (-1) 0 1))
    have ev2 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 2)
      (LieDerivation.congr_fun hc.symm (basisL (-1) 0 2))
    simp only [LieDerivation.ad_apply_apply, LieDerivation.smul_apply, derivNegOne_basisL, smul_m,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m, Finsupp.single_eq_same, mul_one,
      ad_basisL_m_diag] at ev1 ev2
    norm_num at ev1 ev2
    have hc₂ : c₂ = 0 := by linear_combination (2 * ev1 - ev2) / 2
    rw [← hc, hc₂, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro d _
    obtain ⟨d₀, hd₀, z, rfl⟩ := exists_add_ad_of_derivation hValid d
    have hd₀_in : d₀ ∈
        (LieDerivation.ad ℂ (TwistedDeformSV (-1) 0)).idealRange.toSubmodule ⊔
          Submodule.span ℂ {derivD (-1) 0, derivNegOne} := by
      have hl2 := derZero_lemma2 hValid hd₀
      have hl3 := derZero_lemma3 hValid hd₀
      dsimp only at hl2 hl3
      set a := (d₀ (basisL (-1) 0 1)).l 1
      set c := (d₀ (basisL (-1) 0 2)).m 2
      set cbar := (d₀ (basisL (-1) 0 1)).m 1
      set abar := (d₀ (basisY (-1) 0 0)).y 0
      set bhat := (d₀ (basisY (-1) 0 1)).m 1
      let α₂ : TwistedDeformSV (-1) 0 :=
        a • basisL (-1) 0 0 + bhat • basisY (-1) 0 0 + ((c - 4 * cbar) / 2) • basisM (-1) 0 0
      have heq : d₀ = LieDerivation.ad ℂ (TwistedDeformSV (-1) 0) α₂ +
          (abar • derivD (-1) 0 + ((c - 2 * cbar) / 2) • derivNegOne) := by
        refine lieDerivation_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
        · rw [derZero_apply_basisL hd₀ n]
          have hf1 : fL₁ d₀ n = a * n := hl2.1 n
          have hf2 : fL₂ d₀ n = 0 := by simpa [fL₂] using (hl2.2.1 n).2 rfl
          have hf3 : fL₃ d₀ n =
              c / 2 * ((n : ℂ) ^ 2 - n) - cbar * ((n : ℂ) ^ 2 - 2 * n) := by
            simpa [fL₃, show ((-1 : ℂ) = -2) ↔ False by norm_num] using hl2.2.2.2 rfl n
          simp only [hf1, hf2, hf3, α₂, LieDerivation.add_apply, LieDerivation.smul_apply,
            LieDerivation.ad_apply_apply, add_lie, smul_lie, lie_basisL_basisL, lie_basisY_basisL,
            lie_basisM_basisL, derivD_basisL, derivNegOne_basisL, smul_zero, zero_add, add_zero,
            smul_smul]
          norm_num
          rw [add_assoc, ← neg_smul, ← add_smul]
          congr 1
          congr 1
          ring
        · rw [derZero_apply_basisY hd₀ n]
          have hf1 : fY₁ d₀ n = 0 := hl3.1 n
          have hf2 : fY₂ d₀ n = a * n + abar := hl3.2.1 n
          have hf3 : fY₃ d₀ n = bhat * n := by simpa [fY₃] using hl3.2.2.2 rfl n
          simp only [hf1, hf2, hf3, α₂, LieDerivation.add_apply, LieDerivation.smul_apply,
            LieDerivation.ad_apply_apply, add_lie, smul_lie, lie_basisL_basisY, lie_basisY_basisY,
            lie_basisM_basisY, derivD_basisY, derivNegOne_basisY, smul_zero, add_zero, zero_smul,
            zero_add, smul_smul]
          rw [add_right_comm, ← add_smul]
          refine congr_arg₂ (· + ·) ?_ ?_ <;>
            · congr 1; push_cast; ring
        · simpa only [α₂, LieDerivation.add_apply, LieDerivation.ad_apply_apply,
            LieDerivation.smul_apply] using
            derZero_eq_ad_plus_derivD_basisM hValid hd₀ a bhat ((c - 4 * cbar) / 2) abar
              rfl (by simp [abar, a]) (D_extra := ((c - 2 * cbar) / 2) • derivNegOne)
              (fun k ↦ by simp) n
      exact mem_ad_sup_span_pair α₂ abar ((c - 2 * cbar) / 2) heq
    exact Submodule.add_mem _ hd₀_in
      (Submodule.mem_sup_left (LieDerivation.mem_ad_idealRange_iff.mpr ⟨z, rfl⟩))
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hy0 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.y 0)
      (LieDerivation.congr_fun hg (basisY (-1) 0 0))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LieDerivation.add_apply,
      LieDerivation.smul_apply, derivD_basisY, derivNegOne_basisY, smul_zero, add_zero, smul_y,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisY_y, Finsupp.single_eq_same, mul_one,
      LieDerivation.zero_apply, zero_y, Finsupp.coe_zero, Pi.zero_apply] at hy0
    have hm1 := congr_arg (fun u : TwistedDeformSV (-1) 0 ↦ u.m 1)
      (LieDerivation.congr_fun hg (basisL (-1) 0 1))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LieDerivation.add_apply,
      LieDerivation.smul_apply, derivD_basisL, derivNegOne_basisL, smul_zero, zero_add, smul_m,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m, Finsupp.single_eq_same, mul_one,
      Int.cast_one, one_pow, LieDerivation.zero_apply, zero_m, Finsupp.coe_zero, Pi.zero_apply]
      at hm1
    fin_cases i
    · exact hy0
    · exact hm1

private lemma isCompl_ad_span_at_one_zero :
    IsCompl (LieDerivation.ad ℂ (TwistedDeformSV 1 0)).idealRange.toSubmodule
      (Submodule.span ℂ {derivD 1 0, derivOne}) ∧
    LinearIndependent ℂ ![derivD 1 0, derivOne] := by
  have hValid : ValidParams (1 : ℂ) 0 := Or.inl ⟨rfl, by norm_num⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro d hd_ad hd_sp
    obtain ⟨z, rfl⟩ := LieDerivation.mem_ad_idealRange_iff.mp hd_ad
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hd_sp
    have hc₁ : c₁ = 0 := coeff_derivD_eq_zero_of_ad_eq z c₁ (c₂ • derivOne)
      (fun n ↦ by simp) hc.symm
    rw [hc₁, zero_smul, zero_add] at hc
    have ev0 := congr_arg (fun u : TwistedDeformSV 1 0 ↦ u.m 0)
      (LieDerivation.congr_fun hc.symm (basisY 1 0 0))
    simp only [LieDerivation.ad_apply_apply, LieDerivation.smul_apply, derivOne_basisY, smul_m,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m, Finsupp.single_eq_same, mul_one,
      ad_basisY_zero_m_zero] at ev0
    rw [← hc, ← ev0, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro d _
    obtain ⟨d₀, hd₀, z, rfl⟩ := exists_add_ad_of_derivation hValid d
    have hd₀_in : d₀ ∈
        (LieDerivation.ad ℂ (TwistedDeformSV 1 0)).idealRange.toSubmodule ⊔
          Submodule.span ℂ {derivD 1 0, derivOne} := by
      have hl2 := derZero_lemma2 hValid hd₀
      have hl3 := derZero_lemma3 hValid hd₀
      dsimp only at hl2 hl3
      set a := (d₀ (basisL 1 0 1)).l 1
      set b := (d₀ (basisL 1 0 1)).y 1
      set cbar := (d₀ (basisL 1 0 1)).m 1
      set abar := (d₀ (basisY 1 0 0)).y 0
      set bbar := (d₀ (basisY 1 0 0)).m 0
      let α₄ : TwistedDeformSV 1 0 :=
        a • basisL 1 0 0 + b • basisY 1 0 0 + cbar • basisM 1 0 0
      have heq : d₀ = LieDerivation.ad ℂ (TwistedDeformSV 1 0) α₄ +
          (abar • derivD 1 0 + bbar • derivOne) := by
        refine lieDerivation_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
        · rw [derZero_apply_basisL hd₀ n]
          have hf1 : fL₁ d₀ n = a * n := hl2.1 n
          have hf2 : fL₂ d₀ n = b * n := by
            simpa [fL₂, show ((1 : ℂ) = -1) ↔ False by norm_num] using (hl2.2.1 n).2 rfl
          have hf3 : fL₃ d₀ n = cbar * n := by
            simpa [fL₃, show ((1 : ℂ) = -2) ↔ False by norm_num,
              show ((1 : ℂ) = -1) ↔ False by norm_num] using hl2.2.2.2 rfl n
          simp only [hf1, hf2, hf3, α₄, LieDerivation.add_apply, LieDerivation.smul_apply,
            LieDerivation.ad_apply_apply, add_lie, smul_lie, lie_basisL_basisL, lie_basisY_basisL,
            lie_basisM_basisL, derivD_basisL, derivOne_basisL, smul_zero, add_zero, zero_add,
            smul_smul]
          refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_ <;>
            · congr 1; push_cast; ring
        · rw [derZero_apply_basisY hd₀ n]
          have hf1 : fY₁ d₀ n = 0 := hl3.1 n
          have hf2 : fY₂ d₀ n = a * n + abar := hl3.2.1 n
          have hf3 : fY₃ d₀ n = b * n + bbar := by
            simpa [fY₃, show ((1 : ℂ) = -1) ↔ False by norm_num] using hl3.2.2.2 rfl n
          simp only [hf1, hf2, hf3, α₄, LieDerivation.add_apply, LieDerivation.smul_apply,
            LieDerivation.ad_apply_apply, add_lie, smul_lie, lie_basisL_basisY, lie_basisY_basisY,
            lie_basisM_basisY, derivD_basisY, derivOne_basisY, smul_zero, add_zero, zero_smul,
            zero_add, smul_smul]
          rw [add_add_add_comm, ← add_smul, ← add_smul]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; push_cast; ring
        · simpa only [α₄, LieDerivation.add_apply, LieDerivation.ad_apply_apply,
            LieDerivation.smul_apply] using
            derZero_eq_ad_plus_derivD_basisM hValid hd₀ a b cbar abar
              rfl (by simp [abar, a]) (D_extra := bbar • derivOne) (fun k ↦ by simp) n
      exact mem_ad_sup_span_pair α₄ abar bbar heq
    exact Submodule.add_mem _ hd₀_in
      (Submodule.mem_sup_left (LieDerivation.mem_ad_idealRange_iff.mpr ⟨z, rfl⟩))
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hy0 := congr_arg (fun u : TwistedDeformSV 1 0 ↦ u.y 0)
      (LieDerivation.congr_fun hg (basisY 1 0 0))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LieDerivation.add_apply,
      LieDerivation.smul_apply, derivD_basisY, derivOne_basisY, add_y, smul_y, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisY_y, basisM_y,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero, add_zero,
      LieDerivation.zero_apply, zero_y] at hy0
    have hm0 := congr_arg (fun u : TwistedDeformSV 1 0 ↦ u.m 0)
      (LieDerivation.congr_fun hg (basisY 1 0 0))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LieDerivation.add_apply,
      LieDerivation.smul_apply, derivD_basisY, derivOne_basisY, add_m, smul_m, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisY_m, basisM_m,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero, zero_add,
      LieDerivation.zero_apply, zero_m] at hm0
    fin_cases i
    · exact hy0
    · exact hm0

/-- Sharp classification of `LieDerivation ℂ (TwistedDeformSV lam mu) (TwistedDeformSV lam mu)`
under `ValidParams lam mu` (corrected at `(λ, μ) = (-1, 0)` where `\overline{D}_{-1}` is inner). -/
theorem derivation_classification {lam mu : ℂ} (hValid : ValidParams lam mu) :
    ((mu ≠ 0 ∨ (mu = 0 ∧ lam ≠ -2 ∧ lam ≠ -1 ∧ lam ≠ 1)) →
      IsCompl (LieDerivation.ad ℂ (TwistedDeformSV lam mu)).idealRange.toSubmodule
        (Submodule.span ℂ {derivD lam mu}) ∧
      derivD lam mu ≠ 0) ∧
    (mu = 0 ∧ lam = -2 →
      IsCompl (LieDerivation.ad ℂ (TwistedDeformSV (-2) 0)).idealRange.toSubmodule
        (Submodule.span ℂ {derivD (-2) 0, derivNegTwo}) ∧
      LinearIndependent ℂ ![derivD (-2) 0, derivNegTwo]) ∧
    (mu = 0 ∧ lam = -1 →
      IsCompl (LieDerivation.ad ℂ (TwistedDeformSV (-1) 0)).idealRange.toSubmodule
        (Submodule.span ℂ {derivD (-1) 0, derivNegOne}) ∧
      LinearIndependent ℂ ![derivD (-1) 0, derivNegOne]) ∧
    (mu = 0 ∧ lam = 1 →
      IsCompl (LieDerivation.ad ℂ (TwistedDeformSV 1 0)).idealRange.toSubmodule
        (Submodule.span ℂ {derivD 1 0, derivOne}) ∧
      LinearIndependent ℂ ![derivD 1 0, derivOne]) :=
  ⟨fun h ↦ ⟨isCompl_ad_span_derivD_generic hValid h, derivD_ne_zero lam mu⟩,
   fun _ ↦ isCompl_ad_span_at_negTwo_zero,
   fun _ ↦ isCompl_ad_span_at_negOne_zero,
   fun _ ↦ isCompl_ad_span_at_one_zero⟩

end Classification

/-! ### 5. Basis-shift isomorphism (`μ ∈ ℤ`) -/

section ShiftMu

private lemma lieHom_map_lie_of_basis {lam₁ mu₁ lam₂ mu₂ : ℂ}
    (f : TwistedDeformSV lam₁ mu₁ →ₗ[ℂ] TwistedDeformSV lam₂ mu₂)
    (hLL : ∀ n m : ℤ, f ⁅basisL lam₁ mu₁ n, basisL lam₁ mu₁ m⁆ =
      ⁅f (basisL lam₁ mu₁ n), f (basisL lam₁ mu₁ m)⁆)
    (hLY : ∀ n m : ℤ, f ⁅basisL lam₁ mu₁ n, basisY lam₁ mu₁ m⁆ =
      ⁅f (basisL lam₁ mu₁ n), f (basisY lam₁ mu₁ m)⁆)
    (hYL : ∀ n m : ℤ, f ⁅basisY lam₁ mu₁ n, basisL lam₁ mu₁ m⁆ =
      ⁅f (basisY lam₁ mu₁ n), f (basisL lam₁ mu₁ m)⁆)
    (hYY : ∀ n m : ℤ, f ⁅basisY lam₁ mu₁ n, basisY lam₁ mu₁ m⁆ =
      ⁅f (basisY lam₁ mu₁ n), f (basisY lam₁ mu₁ m)⁆)
    (hLM : ∀ n m : ℤ, f ⁅basisL lam₁ mu₁ n, basisM lam₁ mu₁ m⁆ =
      ⁅f (basisL lam₁ mu₁ n), f (basisM lam₁ mu₁ m)⁆)
    (hML : ∀ n m : ℤ, f ⁅basisM lam₁ mu₁ n, basisL lam₁ mu₁ m⁆ =
      ⁅f (basisM lam₁ mu₁ n), f (basisL lam₁ mu₁ m)⁆)
    (hYM : ∀ n m : ℤ, f ⁅basisY lam₁ mu₁ n, basisM lam₁ mu₁ m⁆ =
      ⁅f (basisY lam₁ mu₁ n), f (basisM lam₁ mu₁ m)⁆)
    (hMY : ∀ n m : ℤ, f ⁅basisM lam₁ mu₁ n, basisY lam₁ mu₁ m⁆ =
      ⁅f (basisM lam₁ mu₁ n), f (basisY lam₁ mu₁ m)⁆)
    (hMM : ∀ n m : ℤ, f ⁅basisM lam₁ mu₁ n, basisM lam₁ mu₁ m⁆ =
      ⁅f (basisM lam₁ mu₁ n), f (basisM lam₁ mu₁ m)⁆)
    (x z : TwistedDeformSV lam₁ mu₁) :
    f ⁅x, z⁆ = ⁅f x, f z⁆ := by
  have step_right : ∀ a,
      (∀ m, f ⁅a, basisL lam₁ mu₁ m⁆ = ⁅f a, f (basisL lam₁ mu₁ m)⁆) →
      (∀ m, f ⁅a, basisY lam₁ mu₁ m⁆ = ⁅f a, f (basisY lam₁ mu₁ m)⁆) →
      (∀ m, f ⁅a, basisM lam₁ mu₁ m⁆ = ⁅f a, f (basisM lam₁ mu₁ m)⁆) →
      ∀ v, f ⁅a, v⁆ = ⁅f a, f v⁆ := by
    intro a haL haY haM v
    induction v using TwistedDeformSV.induction_on with
    | hzero => simp
    | hadd v₁ v₂ ih₁ ih₂ => simp only [lie_add, map_add, ih₁, ih₂]
    | hsmul c v₁ ih => simp only [lie_smul, map_smul, ih]
    | hL m => exact haL m
    | hY m => exact haY m
    | hM m => exact haM m
  induction x using TwistedDeformSV.induction_on with
  | hzero => simp
  | hadd x₁ x₂ ih₁ ih₂ => simp only [add_lie, map_add, ih₁, ih₂]
  | hsmul c x₁ ih => simp only [smul_lie, map_smul, ih]
  | hL n => exact step_right _ (hLL n) (hLY n) (hLM n) z
  | hY n => exact step_right _ (hYL n) (hYY n) (hYM n) z
  | hM n => exact step_right _ (hML n) (hMY n) (hMM n) z

private noncomputable def shiftMuLinearMap (lam : ℂ) (k : ℤ) :
    TwistedDeformSV lam (k : ℂ) →ₗ[ℂ] TwistedDeformSV lam 0 where
  toFun x :=
    ⟨x.l,
     Finsupp.equivMapDomain (Equiv.addRight k) x.y,
     Finsupp.equivMapDomain (Equiv.addRight (2 * k)) x.m⟩
  map_add' x z := by
    ext i <;> simp [Finsupp.equivMapDomain_apply]
  map_smul' c x := by
    ext i <;> simp [Finsupp.equivMapDomain_apply]

@[simp]
private lemma shiftMuLinearMap_basisL (lam : ℂ) (k n : ℤ) :
    shiftMuLinearMap lam k (basisL lam (k : ℂ) n) = basisL lam 0 n := by
  ext i <;> simp [shiftMuLinearMap, Finsupp.equivMapDomain_zero]

@[simp]
private lemma shiftMuLinearMap_basisY (lam : ℂ) (k n : ℤ) :
    shiftMuLinearMap lam k (basisY lam (k : ℂ) n) = basisY lam 0 (n + k) := by
  ext i <;> simp [shiftMuLinearMap, Finsupp.equivMapDomain_zero, Finsupp.equivMapDomain_single,
    Equiv.coe_addRight]

@[simp]
private lemma shiftMuLinearMap_basisM (lam : ℂ) (k n : ℤ) :
    shiftMuLinearMap lam k (basisM lam (k : ℂ) n) = basisM lam 0 (n + 2 * k) := by
  ext i <;> simp [shiftMuLinearMap, Finsupp.equivMapDomain_zero, Finsupp.equivMapDomain_single,
    Equiv.coe_addRight]

/-- Basis-shift Lie algebra isomorphism `TwistedDeformSV lam (k : ℂ) ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0`
for integer `μ = k`, sending `L_n ↦ L_n`, `Y_n ↦ Y_{n + k}`, `M_n ↦ M_{n + 2k}` (with inverse
`L_n ↦ L_n`, `Y_n ↦ Y_{n - k}`, `M_n ↦ M_{n - 2k}`). -/
noncomputable def shiftMuEquiv (lam : ℂ) (k : ℤ) :
    TwistedDeformSV lam (k : ℂ) ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 where
  toLinearMap := shiftMuLinearMap lam k
  map_lie' {x z} := by
    refine lieHom_map_lie_of_basis (shiftMuLinearMap lam k)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z <;>
      intro n m <;>
      simp only [lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
        lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
        lie_basisM_basisM, map_smul, map_zero, shiftMuLinearMap_basisL,
        shiftMuLinearMap_basisY, shiftMuLinearMap_basisM, add_zero, mul_zero]
    · rw [show n + (m + k) = n + m + k by ring]
      congr 1; push_cast; ring
    · rw [show (n + k) + m = n + m + k by ring]
      congr 1; push_cast; ring
    · rw [show (n + k) + (m + k) = n + m + 2 * k by ring]
      congr 1; push_cast; ring
    · rw [show n + (m + 2 * k) = n + m + 2 * k by ring]
      congr 1; push_cast; ring
    · rw [show (n + 2 * k) + m = n + m + 2 * k by ring]
      congr 1; push_cast; ring
  invFun x :=
    ⟨x.l,
     Finsupp.equivMapDomain (Equiv.addRight (-k)) x.y,
     Finsupp.equivMapDomain (Equiv.addRight (-(2 * k))) x.m⟩
  left_inv x := by
    ext i <;>
      simp [shiftMuLinearMap, Finsupp.equivMapDomain_apply, Equiv.addRight_symm,
        Equiv.coe_addRight]
  right_inv x := by
    ext i <;>
      simp [shiftMuLinearMap, Finsupp.equivMapDomain_apply, Equiv.addRight_symm,
        Equiv.coe_addRight]

@[simp]
lemma shiftMuEquiv_basisL (lam : ℂ) (k n : ℤ) :
    shiftMuEquiv lam k (basisL lam (k : ℂ) n) = basisL lam 0 n :=
  shiftMuLinearMap_basisL lam k n

@[simp]
lemma shiftMuEquiv_basisY (lam : ℂ) (k n : ℤ) :
    shiftMuEquiv lam k (basisY lam (k : ℂ) n) = basisY lam 0 (n + k) :=
  shiftMuLinearMap_basisY lam k n

@[simp]
lemma shiftMuEquiv_basisM (lam : ℂ) (k n : ℤ) :
    shiftMuEquiv lam k (basisM lam (k : ℂ) n) = basisM lam 0 (n + 2 * k) :=
  shiftMuLinearMap_basisM lam k n

@[simp]
lemma shiftMuEquiv_symm_basisL (lam : ℂ) (k n : ℤ) :
    (shiftMuEquiv lam k).symm (basisL lam 0 n) = basisL lam (k : ℂ) n := by
  apply (shiftMuEquiv lam k).injective
  simp

@[simp]
lemma shiftMuEquiv_symm_basisY (lam : ℂ) (k n : ℤ) :
    (shiftMuEquiv lam k).symm (basisY lam 0 n) = basisY lam (k : ℂ) (n - k) := by
  apply (shiftMuEquiv lam k).injective
  simp

@[simp]
lemma shiftMuEquiv_symm_basisM (lam : ℂ) (k n : ℤ) :
    (shiftMuEquiv lam k).symm (basisM lam 0 n) = basisM lam (k : ℂ) (n - 2 * k) := by
  apply (shiftMuEquiv lam k).injective
  simp

end ShiftMu

/-! ### 6. Degree-0 subalgebra and Lemma 2.1 cohomology/hom steps -/

section Lemma1Steps

/-- The degree-0 homogeneous Lie subalgebra `ℒ_0 = ℂ L_0 ⊕ ℂ Y_0 ⊕ ℂ M_0` of
`TwistedDeformSV lam mu`. -/
@[expose] def gradeZeroSubalgebra (lam mu : ℂ) : LieSubalgebra ℂ (TwistedDeformSV lam mu) :=
  { TwistedDeformSV.gradeSubmodule lam mu 0 with
    lie_mem' := fun {x y} hx hy ↦ by
      change x ∈ TwistedDeformSV.gradeSubmodule lam mu 0 at hx
      change y ∈ TwistedDeformSV.gradeSubmodule lam mu 0 at hy
      simpa [vadd_eq_add, zero_add] using
        SetLike.GradedBracket.bracket_mem (ℒ := TwistedDeformSV.gradeSubmodule lam mu) hx hy }

lemma gradeZeroSubalgebra_toSubmodule (lam mu : ℂ) :
    (gradeZeroSubalgebra lam mu).toSubmodule = TwistedDeformSV.gradeSubmodule lam mu 0 :=
  rfl

lemma mem_gradeZeroSubalgebra_iff {lam mu : ℂ} {x : TwistedDeformSV lam mu} :
    x ∈ gradeZeroSubalgebra lam mu ↔ x ∈ TwistedDeformSV.gradeSubmodule lam mu 0 :=
  Iff.rfl

/-- Scoped `LieRingModule` action of `gradeZeroSubalgebra lam mu` on each homogeneous component
`TwistedDeformSV.gradeSubmodule lam mu n`. -/
noncomputable scoped instance instLieRingModuleGradeZero {lam mu : ℂ} {n : ℤ} :
    LieRingModule (gradeZeroSubalgebra lam mu) (TwistedDeformSV.gradeSubmodule lam mu n) where
  bracket x v :=
    ⟨⁅(x : TwistedDeformSV lam mu), (v : TwistedDeformSV lam mu)⁆, by
      have hx : (x : TwistedDeformSV lam mu) ∈ TwistedDeformSV.gradeSubmodule lam mu 0 :=
        mem_gradeZeroSubalgebra_iff.mp x.2
      simpa [vadd_eq_add, zero_add] using
        SetLike.GradedBracket.bracket_mem (ℒ := TwistedDeformSV.gradeSubmodule lam mu) hx v.2⟩
  add_lie x y v := Subtype.ext
    (add_lie (x : TwistedDeformSV lam mu) (y : TwistedDeformSV lam mu)
      (v : TwistedDeformSV lam mu))
  lie_add x u v := Subtype.ext
    (lie_add (x : TwistedDeformSV lam mu) (u : TwistedDeformSV lam mu)
      (v : TwistedDeformSV lam mu))
  leibniz_lie x y v := by
    apply Subtype.ext
    change ⁅(x : TwistedDeformSV lam mu),
        ⁅(y : TwistedDeformSV lam mu), (v : TwistedDeformSV lam mu)⁆⁆ =
      ⁅((⁅x, y⁆ : gradeZeroSubalgebra lam mu) : TwistedDeformSV lam mu),
        (v : TwistedDeformSV lam mu)⁆ +
        ⁅(y : TwistedDeformSV lam mu),
          ⁅(x : TwistedDeformSV lam mu), (v : TwistedDeformSV lam mu)⁆⁆
    rw [LieSubalgebra.coe_bracket]
    exact leibniz_lie _ _ _

/-- Scoped `LieModule` structure over `ℂ` of `gradeZeroSubalgebra lam mu` on
`TwistedDeformSV.gradeSubmodule lam mu n`. -/
scoped instance instLieModuleGradeZero {lam mu : ℂ} {n : ℤ} :
    LieModule ℂ (gradeZeroSubalgebra lam mu) (TwistedDeformSV.gradeSubmodule lam mu n) where
  smul_lie c x v := Subtype.ext
    (smul_lie c (x : TwistedDeformSV lam mu) (v : TwistedDeformSV lam mu))
  lie_smul c x v := Subtype.ext
    (lie_smul c (x : TwistedDeformSV lam mu) (v : TwistedDeformSV lam mu))

@[simp]
lemma gradeZero_lie_coe {lam mu : ℂ} {n : ℤ} (x : gradeZeroSubalgebra lam mu)
    (v : TwistedDeformSV.gradeSubmodule lam mu n) :
    ((⁅x, v⁆ : TwistedDeformSV.gradeSubmodule lam mu n) : TwistedDeformSV lam mu) =
      ⁅(x : TwistedDeformSV lam mu), (v : TwistedDeformSV lam mu)⁆ :=
  rfl

/-- First degree-0 cohomology reduction: for `n ≠ 0`, every `ℂ`-Lie derivation from
`gradeZeroSubalgebra lam mu` into `TwistedDeformSV.gradeSubmodule lam mu n` is inner under
`ValidParams lam mu`. -/
theorem lemma1_step1 {lam mu : ℂ} (hValid : ValidParams lam mu) {n : ℤ} (hn : n ≠ 0)
    (d : LieDerivation ℂ (gradeZeroSubalgebra lam mu) (TwistedDeformSV.gradeSubmodule lam mu n)) :
    ∃ α : TwistedDeformSV.gradeSubmodule lam mu n,
      ∀ x : gradeZeroSubalgebra lam mu, d x = ⁅x, α⁆ := by
  let L₀ : gradeZeroSubalgebra lam mu := ⟨basisL lam mu 0, basisL_mem_gradeSubmodule 0⟩
  let Y₀ : gradeZeroSubalgebra lam mu := ⟨basisY lam mu 0, basisY_mem_gradeSubmodule 0⟩
  let M₀ : gradeZeroSubalgebra lam mu := ⟨basisM lam mu 0, basisM_mem_gradeSubmodule 0⟩
  have hL0Y0 : ⁅L₀, Y₀⁆ = mu • Y₀ := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul]
    simp [L₀, Y₀]
  have hL0M0 : ⁅L₀, M₀⁆ = (2 * mu) • M₀ := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul]
    simp [L₀, M₀]
  set eL1 : ℂ := (d L₀ : TwistedDeformSV lam mu).l n
  set eL2 : ℂ := (d L₀ : TwistedDeformSV lam mu).y n
  set eL3 : ℂ := (d L₀ : TwistedDeformSV lam mu).m n
  set eY1 : ℂ := (d Y₀ : TwistedDeformSV lam mu).l n
  set eY2 : ℂ := (d Y₀ : TwistedDeformSV lam mu).y n
  set eY3 : ℂ := (d Y₀ : TwistedDeformSV lam mu).m n
  set eM1 : ℂ := (d M₀ : TwistedDeformSV lam mu).l n
  set eM2 : ℂ := (d M₀ : TwistedDeformSV lam mu).y n
  set eM3 : ℂ := (d M₀ : TwistedDeformSV lam mu).m n
  have hdL0_exp : (d L₀ : TwistedDeformSV lam mu) =
      eL1 • basisL lam mu n + eL2 • basisY lam mu n + eL3 • basisM lam mu n :=
    mem_gradeSubmodule_eq_combination (d L₀).2
  have hdY0_exp : (d Y₀ : TwistedDeformSV lam mu) =
      eY1 • basisL lam mu n + eY2 • basisY lam mu n + eY3 • basisM lam mu n :=
    mem_gradeSubmodule_eq_combination (d Y₀).2
  have hdM0_exp : (d M₀ : TwistedDeformSV lam mu) =
      eM1 • basisL lam mu n + eM2 • basisY lam mu n + eM3 • basisM lam mu n :=
    mem_gradeSubmodule_eq_combination (d M₀).2
  have hLY := congr_arg Subtype.val (d.leibniz' L₀ Y₀)
  rw [hL0Y0, map_smul, Submodule.coe_smul, Submodule.coe_sub, gradeZero_lie_coe,
    gradeZero_lie_coe] at hLY
  change mu • (d Y₀ : TwistedDeformSV lam mu) =
    ⁅basisL lam mu 0, (d Y₀ : TwistedDeformSV lam mu)⁆ -
      ⁅basisY lam mu 0, (d L₀ : TwistedDeformSV lam mu)⁆ at hLY
  rw [hdY0_exp, hdL0_exp] at hLY
  simp only [lie_add, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisL_basisM, lie_basisY_basisL, lie_basisY_basisY, lie_basisY_basisM, smul_add,
    smul_smul, smul_zero, sub_zero, zero_sub, zero_add, add_zero, Int.cast_zero, mul_zero]
    at hLY
  have heY1_eq := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l n) hLY
  have heY2_eq := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y n) hLY
  have heY3_eq := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m n) hLY
  simp only [add_l, add_y, add_m, sub_l, sub_y, sub_m, smul_l, smul_y, smul_m, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    basisL_l, basisL_y, basisL_m, basisY_l, basisY_y, basisY_m, basisM_l, basisM_y, basisM_m,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero, add_zero,
    zero_add, sub_zero] at heY1_eq heY2_eq heY3_eq
  have heY1 : eY1 = 0 := by
    have hmul : ((n : ℂ) - mu) * eY1 = 0 := by linear_combination -heY1_eq
    exact (mul_eq_zero.mp hmul).resolve_left (hValid.sub_mu_ne_zero hn)
  have heY2 : (n : ℂ) * eY2 = (((lam + 1) / 2) * (n : ℂ) - mu) * eL1 := by
    linear_combination -heY2_eq
  have heY3 : ((n : ℂ) + mu) * eY3 = (n : ℂ) * eL2 := by
    linear_combination -heY3_eq
  have hLM := congr_arg Subtype.val (d.leibniz' L₀ M₀)
  rw [hL0M0, map_smul, Submodule.coe_smul, Submodule.coe_sub, gradeZero_lie_coe,
    gradeZero_lie_coe] at hLM
  change (2 * mu) • (d M₀ : TwistedDeformSV lam mu) =
    ⁅basisL lam mu 0, (d M₀ : TwistedDeformSV lam mu)⁆ -
      ⁅basisM lam mu 0, (d L₀ : TwistedDeformSV lam mu)⁆ at hLM
  rw [hdM0_exp, hdL0_exp] at hLM
  simp only [lie_add, lie_smul, lie_basisL_basisL, lie_basisL_basisY,
    lie_basisL_basisM, lie_basisM_basisL, lie_basisM_basisY, lie_basisM_basisM, smul_add,
    smul_smul, smul_zero, sub_zero, zero_sub, zero_add, add_zero, Int.cast_zero, mul_zero]
    at hLM
  have heM1_eq := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l n) hLM
  have heM2_eq := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y n) hLM
  have heM3_eq := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m n) hLM
  simp only [add_l, add_y, add_m, sub_l, sub_y, sub_m, smul_l, smul_y, smul_m, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    basisL_l, basisL_y, basisL_m, basisY_l, basisY_y, basisY_m, basisM_l, basisM_y, basisM_m,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, mul_one, mul_zero, add_zero,
    zero_add, sub_zero] at heM1_eq heM2_eq heM3_eq
  have heM1 : eM1 = 0 := by
    have hmul : ((n : ℂ) - 2 * mu) * eM1 = 0 := by linear_combination -heM1_eq
    exact (mul_eq_zero.mp hmul).resolve_left (hValid.sub_two_mu_ne_zero hn)
  have heM2 : eM2 = 0 := by
    have hmul : ((n : ℂ) - mu) * eM2 = 0 := by linear_combination -heM2_eq
    exact (mul_eq_zero.mp hmul).resolve_left (hValid.sub_mu_ne_zero hn)
  have heM3 : (n : ℂ) * eM3 = (lam * (n : ℂ) - 2 * mu) * eL1 := by
    linear_combination -heM3_eq
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmu1 : (n : ℂ) + mu ≠ 0 := hValid.add_mu_ne_zero hn
  have hmu2 : (n : ℂ) + 2 * mu ≠ 0 := hValid.add_two_mu_ne_zero hn
  let αVal : TwistedDeformSV lam mu :=
    (eL1 / (n : ℂ)) • basisL lam mu n +
    (eL2 / ((n : ℂ) + mu)) • basisY lam mu n +
    (eL3 / ((n : ℂ) + 2 * mu)) • basisM lam mu n
  have hαMem : αVal ∈ TwistedDeformSV.gradeSubmodule lam mu n :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (basisL_mem_gradeSubmodule n))
        (Submodule.smul_mem _ _ (basisY_mem_gradeSubmodule n)))
      (Submodule.smul_mem _ _ (basisM_mem_gradeSubmodule n))
  refine ⟨⟨αVal, hαMem⟩, fun x ↦ ?_⟩
  have hdL0 : d L₀ = ⁅L₀, ⟨αVal, hαMem⟩⁆ := by
    apply Subtype.ext
    rw [gradeZero_lie_coe, hdL0_exp]
    change _ = ⁅basisL lam mu 0, αVal⁆
    simp only [αVal, lie_add, lie_smul, lie_basisL_basisL, lie_basisL_basisY, lie_basisL_basisM,
      zero_add, Int.cast_zero, mul_zero, sub_zero, smul_smul]
    rw [div_mul_cancel₀ _ hnC, div_mul_cancel₀ _ hmu1, div_mul_cancel₀ _ hmu2]
  have hdY0 : d Y₀ = ⁅Y₀, ⟨αVal, hαMem⟩⁆ := by
    apply Subtype.ext
    rw [gradeZero_lie_coe, hdY0_exp, heY1, zero_smul, zero_add]
    change _ = ⁅basisY lam mu 0, αVal⁆
    simp only [αVal, lie_add, lie_smul, lie_basisY_basisL, lie_basisY_basisY, lie_basisY_basisM,
      zero_add, Int.cast_zero, zero_sub, sub_zero, smul_zero, add_zero, smul_smul]
    refine congr_arg₂ (· + ·) ?_ ?_
    · congr 1
      have hr : -(-((lam + 1) / 2 * (n : ℂ)) + mu) = ((lam + 1) / 2) * (n : ℂ) - mu := by ring
      rw [hr, div_mul_eq_mul_div, mul_comm eL1 _, ← heY2, mul_div_cancel_left₀ _ hnC]
    · congr 1
      rw [div_mul_eq_mul_div, mul_comm eL2 _, ← heY3, mul_div_cancel_left₀ _ hmu1]
  have hdM0 : d M₀ = ⁅M₀, ⟨αVal, hαMem⟩⁆ := by
    apply Subtype.ext
    rw [gradeZero_lie_coe, hdM0_exp]
    simp only [heM1, heM2, zero_smul, zero_add]
    change _ = ⁅basisM lam mu 0, αVal⁆
    simp only [αVal, lie_add, lie_smul, lie_basisM_basisL, lie_basisM_basisY, lie_basisM_basisM,
      zero_add, Int.cast_zero, zero_sub, smul_zero, add_zero, smul_smul]
    congr 1
    have hr : -(-(lam * (n : ℂ)) + 2 * mu) = lam * (n : ℂ) - 2 * mu := by ring
    rw [hr, div_mul_eq_mul_div, mul_comm eL1 _, ← heM3, mul_div_cancel_left₀ _ hnC]
  have hx_eq : x = (x : TwistedDeformSV lam mu).l 0 • L₀ +
      (x : TwistedDeformSV lam mu).y 0 • Y₀ +
      (x : TwistedDeformSV lam mu).m 0 • M₀ := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, SetLike.val_smul]
    exact mem_gradeSubmodule_eq_combination (mem_gradeZeroSubalgebra_iff.mp x.2)
  conv_lhs => rw [hx_eq]
  conv_rhs => rw [hx_eq]
  simp only [map_add, map_smul, add_lie, smul_lie, hdL0, hdY0, hdM0]

private lemma gradeSubmodule_eq_zero_of_lie_basisL_zero_smul {lam mu : ℂ} {m : ℤ}
    {w : TwistedDeformSV.gradeSubmodule lam mu m} {c : ℂ}
    (hw : c • (w : TwistedDeformSV lam mu) = ⁅basisL lam mu 0, (w : TwistedDeformSV lam mu)⁆)
    (hl0 : (m : ℂ) - c ≠ 0) (hy0 : (m : ℂ) + mu - c ≠ 0)
    (hm0 : (m : ℂ) + 2 * mu - c ≠ 0) :
    w = 0 := by
  have hl := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.l m) hw
  have hy := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.y m) hw
  have hm := congr_arg (fun u : TwistedDeformSV lam mu ↦ u.m m) hw
  simp only [smul_l, smul_y, smul_m, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    lie_basisL_zero_l_coeff, lie_basisL_zero_y_coeff, lie_basisL_zero_m_coeff] at hl hy hm
  have hc1 : (w : TwistedDeformSV lam mu).l m = 0 := by
    have hmul : ((m : ℂ) - c) * (w : TwistedDeformSV lam mu).l m = 0 := by
      linear_combination -hl
    exact (mul_eq_zero.mp hmul).resolve_left hl0
  have hc2 : (w : TwistedDeformSV lam mu).y m = 0 := by
    have hmul : ((m : ℂ) + mu - c) * (w : TwistedDeformSV lam mu).y m = 0 := by
      linear_combination -hy
    exact (mul_eq_zero.mp hmul).resolve_left hy0
  have hc3 : (w : TwistedDeformSV lam mu).m m = 0 := by
    have hmul : ((m : ℂ) + 2 * mu - c) * (w : TwistedDeformSV lam mu).m m = 0 := by
      linear_combination -hm
    exact (mul_eq_zero.mp hmul).resolve_left hm0
  apply Subtype.ext
  rw [mem_gradeSubmodule_eq_combination w.2, hc1, hc2, hc3]
  simp

/-- Second degree-0 cohomology reduction: for `n ≠ m`, every
`gradeZeroSubalgebra lam mu`-module homomorphism from `TwistedDeformSV.gradeSubmodule lam mu n` to
`TwistedDeformSV.gradeSubmodule lam mu m` is zero under `ValidParams lam mu`. -/
theorem lemma1_step2 {lam mu : ℂ} (hValid : ValidParams lam mu) {n m : ℤ} (hnm : n ≠ m)
    (f : (TwistedDeformSV.gradeSubmodule lam mu n) →ₗ⁅ℂ,gradeZeroSubalgebra lam mu⁆
      (TwistedDeformSV.gradeSubmodule lam mu m)) :
    f = 0 := by
  let L₀ : gradeZeroSubalgebra lam mu := ⟨basisL lam mu 0, basisL_mem_gradeSubmodule 0⟩
  let Ln : TwistedDeformSV.gradeSubmodule lam mu n :=
    ⟨basisL lam mu n, basisL_mem_gradeSubmodule n⟩
  let Yn : TwistedDeformSV.gradeSubmodule lam mu n :=
    ⟨basisY lam mu n, basisY_mem_gradeSubmodule n⟩
  let Mn : TwistedDeformSV.gradeSubmodule lam mu n :=
    ⟨basisM lam mu n, basisM_mem_gradeSubmodule n⟩
  have hmn : m - n ≠ 0 := sub_ne_zero.mpr hnm.symm
  have hL0Ln : ⁅L₀, Ln⁆ = (n : ℂ) • Ln := by
    apply Subtype.ext
    rw [gradeZero_lie_coe, Submodule.coe_smul]
    simp [L₀, Ln]
  have hL0Yn : ⁅L₀, Yn⁆ = ((n : ℂ) + mu) • Yn := by
    apply Subtype.ext
    rw [gradeZero_lie_coe, Submodule.coe_smul]
    simp [L₀, Yn]
  have hL0Mn : ⁅L₀, Mn⁆ = ((n : ℂ) + 2 * mu) • Mn := by
    apply Subtype.ext
    rw [gradeZero_lie_coe, Submodule.coe_smul]
    simp [L₀, Mn]
  have hfLn : f Ln = 0 := by
    have hlie := congr_arg Subtype.val (f.map_lie L₀ Ln)
    rw [hL0Ln, map_smul, Submodule.coe_smul, gradeZero_lie_coe] at hlie
    refine gradeSubmodule_eq_zero_of_lie_basisL_zero_smul hlie ?_ ?_ ?_
    · rw [← Int.cast_sub]; exact Int.cast_ne_zero.mpr hmn
    · rw [show (m : ℂ) + mu - (n : ℂ) = ((m - n : ℤ) : ℂ) + mu by push_cast; ring]
      exact hValid.add_mu_ne_zero hmn
    · rw [show (m : ℂ) + 2 * mu - (n : ℂ) = ((m - n : ℤ) : ℂ) + 2 * mu by push_cast; ring]
      exact hValid.add_two_mu_ne_zero hmn
  have hfYn : f Yn = 0 := by
    have hlie := congr_arg Subtype.val (f.map_lie L₀ Yn)
    rw [hL0Yn, map_smul, Submodule.coe_smul, gradeZero_lie_coe] at hlie
    refine gradeSubmodule_eq_zero_of_lie_basisL_zero_smul hlie ?_ ?_ ?_
    · rw [show (m : ℂ) - ((n : ℂ) + mu) = ((m - n : ℤ) : ℂ) - mu by push_cast; ring]
      exact hValid.sub_mu_ne_zero hmn
    · rw [show (m : ℂ) + mu - ((n : ℂ) + mu) = ((m - n : ℤ) : ℂ) by push_cast; ring]
      exact Int.cast_ne_zero.mpr hmn
    · rw [show (m : ℂ) + 2 * mu - ((n : ℂ) + mu) = ((m - n : ℤ) : ℂ) + mu by push_cast; ring]
      exact hValid.add_mu_ne_zero hmn
  have hfMn : f Mn = 0 := by
    have hlie := congr_arg Subtype.val (f.map_lie L₀ Mn)
    rw [hL0Mn, map_smul, Submodule.coe_smul, gradeZero_lie_coe] at hlie
    refine gradeSubmodule_eq_zero_of_lie_basisL_zero_smul hlie ?_ ?_ ?_
    · rw [show (m : ℂ) - ((n : ℂ) + 2 * mu) = ((m - n : ℤ) : ℂ) - 2 * mu by push_cast; ring]
      exact hValid.sub_two_mu_ne_zero hmn
    · rw [show (m : ℂ) + mu - ((n : ℂ) + 2 * mu) = ((m - n : ℤ) : ℂ) - mu by push_cast; ring]
      exact hValid.sub_mu_ne_zero hmn
    · rw [show (m : ℂ) + 2 * mu - ((n : ℂ) + 2 * mu) = ((m - n : ℤ) : ℂ) by push_cast; ring]
      exact Int.cast_ne_zero.mpr hmn
  apply LieModuleHom.ext
  intro v
  have hv_eq : v = (v : TwistedDeformSV lam mu).l n • Ln +
      (v : TwistedDeformSV lam mu).y n • Yn +
      (v : TwistedDeformSV lam mu).m n • Mn := by
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      Submodule.coe_smul]
    exact mem_gradeSubmodule_eq_combination v.2
  rw [hv_eq, map_add, map_add, map_smul, map_smul, map_smul, hfLn, hfYn, hfMn]
  simp

end Lemma1Steps

/-! ### 7. Non-vacuity witnesses for `ValidParams` -/

section ValidParamsWitnesses

/-- Non-vacuity witness for the `μ ∉ (1 / 2) ℤ` (`μ ≠ 0`) regime of `ValidParams`. -/
theorem validParams_one_oneThird : ValidParams (1 : ℂ) (1 / 3 : ℂ) := by
  right
  intro k hk
  have h3 : ((3 * k : ℤ) : ℂ) = ((2 : ℤ) : ℂ) := by
    push_cast
    linear_combination -3 * hk
  have hkZ : 3 * k = 2 := Int.cast_injective h3
  omega

/-- Non-vacuity witness for the generic `μ = 0`, `λ ∉ {-2, 0, ±1}` regime of `ValidParams`. -/
theorem validParams_two_zero : ValidParams (2 : ℂ) 0 :=
  Or.inl ⟨rfl, by norm_num⟩

end ValidParamsWitnesses

end Papers.arxiv_1005_5506
