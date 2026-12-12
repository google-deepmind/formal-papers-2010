/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_1004_0665.Appendix.TotallyPositive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Appendix A: a fusion category with an object of dimension `(√3 + √7)/2`

Appendix A of the paper, by Victor Ostrik, constructs a fusion category `𝒱` with a simple object
of Frobenius-Perron dimension `(√3 + √7)/2`, the smallest of the five exceptional values of
Theorem 1.0.1, and computes its fusion rules.

**The category `𝒱` is not constructed here**, and neither is the Izumi-Xu category `ℐ𝒳`. Their
existence rests on results that are not formalized: the modular categories attached to affine Lie
algebras, the conformal embeddings `(G₂)₃ ⊂ (E₆)₁` and `(sl₂)₄ ⊂ (sl₃)₁`, Theorem A.2.1
(dimensions of module categories over an algebra in a modular category) and Theorem A.2.2
(a modular category with a suitable Tannakian subcategory is the centre of a graded category).
What is formalized is the combinatorial part of the appendix: *given* a fusion category with the
properties that the paper obtains from those results, its simple objects, their dimensions and
its fusion rules are as stated. The assumed properties are packaged in two structures,
`IzumiXuInput` and `OstrikCategoryInput`. Neither structure is shown to be inhabited, so
Proposition A.4.1, Theorem A.5.1 and Proposition A.6.1 are proved here only conditionally.

## Main definitions

* `IzumiXuInput IX`: the assumptions on a fusion category `IX` used for Proposition A.4.1: the
  global dimension of `IX` and the number `3` are expressed through a real number `dim A₁` as in
  Theorem A.2.1 (i), and `IX` has invertible simple objects `g`, `g²` forming a group `ℤ/3`.
* `OstrikCategoryInput V`: the assumptions on a fusion category `V` used for Theorem A.5.1 and
  Proposition A.6.1: a `ℤ/2`-grading whose degree `0` part has the simple objects and fusion
  rules of Proposition A.4.1, an object of dimension `√3`, and the two facts about the Drinfeld
  centre `𝒵(V)` used in Section A.6: Lemma 8.49 of Etingof, Nikshych and Ostrik for `V`, and
  self-duality of the objects underlying `𝒵(V)`.
* `IsForgetCenterRationallySurjective C`: the forgetful map `K(𝒵(C)) ⊗ ℚ → K₀(C) ⊗ ℚ` is
  surjective, stated in terms of the classes in `K₀(C)` of the objects underlying `𝒵(C)`.
* `OstrikVRing`: the ring `ℤ⁸` with the multiplication given by the fusion rules of
  Proposition A.6.1.

## Main results

* `isTotallyPosMax_sq_frobeniusPerronDim`: in any fusion category over `ℂ`, the square of the
  Frobenius-Perron dimension of a simple object is a totally positive algebraic integer equal to
  its own house. This is proved outright.
* `simple_of_frobeniusPerronDim_lt_two`: a nonzero object of Frobenius-Perron dimension `< 2` is
  simple. This is proved outright.
* `IzumiXuInput.simples_and_fusion_rules`: Proposition A.4.1, assuming `IzumiXuInput IX`. The
  category `IX` has exactly four simple objects `𝟙, g, g², X`, with `FP(X) = (3 + √21)/2`,
  `gX = g²X = Xg = Xg² = X` and `X² = 𝟙 + g + g² + 3X`.
* `OstrikCategoryInput.odd_simples`: part (iii) of Theorem A.5.1, assuming
  `OstrikCategoryInput V`. The odd part of `V` has exactly four simple objects, one of dimension
  `√3` and three of dimension `(√3 + √7)/2`.
* `OstrikCategoryInput.fusion_rules`: Proposition A.6.1, assuming `OstrikCategoryInput V`. The
  category `V` has eight simple objects `𝟙, g, g², X, M, V, gV, g²V` with the fusion rules stated
  in the paper; in particular `V g = g² V ≠ g V`.
* `OstrikVRing.noncommutative`, `OstrikVRing.fpChar_V`: `OstrikVRing` is a non-commutative ring
  with a ring homomorphism to `ℝ` taking the value `(√3 + √7)/2` on the basis element `V`.

## Implementation notes

* Parts (i) and (ii) of Theorem A.5.1 (`𝒵(𝒱) ≃ 𝒞(G₂, 3) ⊠ 𝒞(sl₂, 4)`, and the grading with
  neutral component `ℐ𝒳`) are not proved. Part (ii) enters as fields of `OstrikCategoryInput`,
  and part (i) only through the field `center_obj_self_dual`: every object of
  `𝒞(G₂, 3) ⊠ 𝒞(sl₂, 4)` is self-dual.
* The Drinfeld centre is Mathlib's `CategoryTheory.Center`. Its Grothendieck ring is not formed:
  the image of `K(𝒵(C))` in `K₀(C)` is the subgroup generated by the classes of the objects
  `Z.fst` for `Z : Center C`, and this is how `IsForgetCenterRationallySurjective` is stated.
* `OstrikVRing` shows that the fusion rules of Proposition A.6.1 are associative and compatible
  with the stated dimensions. It is not shown to be the Grothendieck ring of a fusion category,
  and it does not provide an instance of `OstrikCategoryInput`.
* The elementary number theory (Lemma A.4.2 and the trigonometric identity for the dimension of
  `𝒞(G₂, 3)`) is in `Appendix/TotallyPositive.lean`.
* Categories are assumed essentially small in universe `0`, and `SplitK0 C` is the Grothendieck
  ring `K₀(C)` with its basis `simpleBasis` of classes of simple objects.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Complex Polynomial TauCeti
  PaperLib.CategoryTheory
open IntermediateField (adjoin normalClosure le_normalClosure subset_adjoin fixedField)
open SimpleClasses (classOf)
open SplitK0 (simpleBasis)
open Finset (univ filter mem_univ mem_filter mem_insert sum_congr sum_pair sum_insert sum_singleton
  sum_filter sum_mul mul_sum sum_add_distrib card_eq_three card_eq_one card_le_card
  card_union_of_disjoint sum_subset subset_univ single_le_sum mem_erase mem_sdiff)
open Multiset (mem_map mem_cons map_cons map_singleton sum_cons sum_nonneg exists_cons_of_mem)
open Finsupp (single_eq_same single_eq_of_ne single_apply)

namespace Papers.arxiv_1004_0665

/-! ### Frobenius-Perron dimensions in a fusion category

The results of this section hold in every fusion category over `ℂ`. -/

/-- Abbreviation for the type of isomorphism classes of simple objects of `C`. -/
private abbrev SC (C : Type*) [Category* C] [Abelian C] := SimpleClasses C

/-- Abbreviation for the basis of `SplitK0 C` given by the classes of simple objects. -/
private noncomputable abbrev k0b (C : Type*) [Category* C] [Abelian C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{0} C] := SplitK0.simpleBasis.{0} C

/-- Abbreviation for the class of the unit object. -/
private noncomputable abbrev k0e (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [Simple (𝟙_ C)] : SC C := SimpleClasses.classOf (𝟙_ C)

section FusionCategoryLemmas
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [IsFusionCategory ℂ C]

/-- Abbreviation for the fusion coefficients: `fc A B U` is the multiplicity of `U` in `A ⊗ B`. -/
private noncomputable abbrev fc := fusionCoeff (C := C) ℂ

private lemma fc_dl (A B U : SC C) : fc A.dual B U = fc A U B := fusionCoeff_dual_left ℂ A B U

private lemma fc_dr (A B U : SC C) : fc A B.dual U = fc U B A := fusionCoeff_dual_right ℂ A B U

private lemma fc_unit [Simple (𝟙_ C)] [DecidableEq (SC C)] (A B : SC C) :
    fc A B (k0e C) = if A = B.dual then 1 else 0 := fusionCoeff_classOf_unit ℂ A B

variable [EssentiallySmall.{0} C]

private lemma repr_mul_basis (A B U : SC C) : (k0b C).repr (k0b C A * k0b C B) U = fc A B U :=
  SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff ℂ A B U

private lemma fusionCoeff_of_mul_basis {A B D : SC C} (h : k0b C A * k0b C B = k0b C D) :
    fc A B D = 1 := by
  have h1 := congr_arg (fun x => (k0b C).repr x D) h
  rw [repr_mul_basis, (k0b C).repr_self, single_eq_same] at h1; exact_mod_cast h1

/-- For simple classes `S`, `T`: `FP(S) * FP(T) = ∑ U, N_{S,T}^U * FP(U)`, where `N_{S,T}^U` is
the multiplicity of `U` in `S ⊗ T`. -/
theorem frobeniusPerronDim_mul_eq_sum_fusionCoeff [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]
    (S T : SimpleClasses C) : frobeniusPerronDim.{0} ℂ S.repr * frobeniusPerronDim.{0} ℂ T.repr =
      ∑ U : SimpleClasses C, (fusionCoeff ℂ S T U : ℝ) * frobeniusPerronDim.{0} ℂ U.repr := by
  simpa [map_mul, map_sum, zsmul_eq_mul] using congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ C)
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T)

section FiniteSimple
variable [Simple (𝟙_ C)] [Finite (SimpleClasses C)]

/-- Abbreviation for the Frobenius-Perron dimension of a simple class. -/
private noncomputable abbrev fpDim (S : SC C) : ℝ := frobeniusPerronDim.{0} ℂ S.repr

private lemma fpPos (S : SC C) : 0 < fpDim S := frobeniusPerronDim_pos_of_simple ℂ S.repr

private lemma fpDim_dual (S : SC C) : fpDim S.dual = fpDim S :=
  (frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.dualReprIso S)).trans
    (frobeniusPerronDim_rightDual ℂ S.repr)

/-- In a fusion category over `ℂ`, the square of the Frobenius-Perron dimension of a simple
object `S` is a totally positive algebraic integer equal to its own house (`IsTotallyPosMax`).
This is the remark preceding Lemma A.4.2: every Galois conjugate of `FP(S)` is the value at `[S]`
of a dimension function, which is real because `[S*]` is sent to the complex conjugate and
`FP(S*) = FP(S)`, and which is bounded in absolute value by `FP(S)`. -/
theorem isTotallyPosMax_sq_frobeniusPerronDim (S : SimpleClasses C) :
    IsTotallyPosMax (((frobeniusPerronDim.{0} ℂ S.repr) ^ 2 : ℝ) : ℂ) := by
  let _ : Fintype (SC C) := Fintype.ofFinite _; let d : SC C → ℝ := fun T ↦ fpDim T
  have hd_int (T : SC C) : IsIntegral ℤ (d T : ℂ) := by
    simpa [d, fpDim] using SplitK0.isIntegral_ringHom_apply
      ((algebraMap ℝ ℂ).comp (SplitK0.frobeniusPerronChar.{0} ℂ C)) (SplitK0.of T.repr)
  let s : Set ℂ := Set.range fun T : SC C ↦ (d T : ℂ)
  have _ : Finite s := (Set.finite_range _).to_subtype
  obtain ⟨_, hE_norm, _, hmemS⟩ := normalClosure_adjoin_galois s fun _ ⟨T, hT⟩ =>
    hT ▸ (hd_int T).tower_top
  let E : IntermediateField ℚ ℂ := normalClosure ℚ (adjoin ℚ s) ℂ
  have hmemE (T : SC C) : (d T : ℂ) ∈ E := hmemS _ ⟨T, rfl⟩
  let dE : SC C → E := fun T => ⟨(d T : ℂ), hmemE T⟩
  let φ : SplitK0.{0} C →+* E :=
    { toFun := fun x => ⟨((SplitK0.frobeniusPerronChar.{0} ℂ C x : ℝ) : ℂ), by
        rw [← (k0b C).sum_repr x, map_sum, ofReal_sum]; refine sum_mem fun T _ => by
          simp only [zsmul_eq_mul, map_mul, map_intCast, ofReal_mul, ofReal_intCast, k0b,
            SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of]
          exact mul_mem (intCast_mem E _) (hmemE T)⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ => Subtype.ext (by simp) }
  set α : ℂ := (((d S) ^ 2 : ℝ) : ℂ); set αE : E := dE S ^ 2
  have hα_int : IsIntegral ℤ α := (by simpa [α] using (hd_int S).pow 2)
  refine isTotallyPosMax_of_roots hα_int (ofReal_im _)
    (by rw [ofReal_re]; exact sq_pos_of_pos (fpPos S)) fun z hz => ?_
  have hminE : minpoly ℚ αE = minpoly ℚ α :=
    (show α = E.val αE by simp [αE, dE, α]) ▸ (minpoly.algHom_eq E.val E.val.injective αE).symm
  have hz_root : z ∈ ((minpoly ℚ α).map (algebraMap ℚ E)).roots.map E.val := by
    have hcardE := (hminE ▸ hE_norm.splits αE).natDegree_eq_card_roots; rw [natDegree_map] at hcardE
    rw [show ((minpoly ℚ α).map (algebraMap ℚ E)).roots.map E.val =
      ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots by
        rw [show (minpoly ℚ α).map (algebraMap ℚ ℂ) =
          ((minpoly ℚ α).map (algebraMap ℚ E)).map E.val.toRingHom by rw [Polynomial.map_map]; rfl]
        exact roots_map_of_injective_of_card_eq_natDegree E.val.injective
          (by rw [← hcardE, natDegree_map]),
      mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hα_int.tower_top)), IsRoot.def,
      ← eval₂_eq_eval_map, ← aeval_def]; exact (mem_rootSet.mp hz).right
  rcases mem_map.mp hz_root with ⟨zE, _, rfl⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsIntegral.isIntegral αE).isAlgebraic (E.val.injective <| by
      change E.val (aeval zE (minpoly ℚ αE)) = E.val 0 -- coe_val
      rw [map_zero, ← aeval_algHom_apply E.val, hminE]; exact (mem_rootSet.mp hz).right)
  let ψ : SplitK0.{0} C →+* ℂ := (E.val.toRingHom.comp σ.toRingHom).comp φ
  have hψ (T : SC C) : ψ (k0b C T) = E.val (σ (dE T)) := (by simp [ψ, φ, dE, d, fpDim, k0b])
  have hσ_im : (E.val (σ (dE S))).im = 0 := conj_eq_iff_im.mp <| by
    have h1 := SplitK0.ringHom_apply_simpleBasis_dual.{0} ℂ ψ S
    rw [show simpleBasis C S.dual = k0b C S.dual from rfl, show simpleBasis C S = k0b C S from rfl,
      hψ S.dual, hψ S, show dE S.dual = dE S from Subtype.ext (by simp [dE, d, fpDim_dual])] at h1
    exact h1.symm
  have hnorm : ‖E.val (σ (dE S))‖ ≤ d S := by
    rw [← hψ]; simpa only [d, fpDim, k0b, SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of]
      using SplitK0.norm_ringHom_simpleBasis_le_frobeniusPerronChar.{0} ℂ ψ S
  have hz_sq : E.val zE = (E.val (σ (dE S))) ^ 2 := (by rw [← hσ, map_pow, map_pow])
  have hσ_ne : (E.val (σ (dE S))).re ≠ 0 := fun h0 => (fpPos S).ne' <| by
    have h2 := congr_arg Subtype.val (σ.injective (E.val.injective
      (by rw [map_zero, map_zero]; exact Complex.ext h0 hσ_im)) : dE S = 0)
    simpa only [dE, d, ZeroMemClass.coe_zero, ofReal_eq_zero] using h2
  have hz_re : E.val zE = (((E.val (σ (dE S))).re ^ 2 : ℝ) : ℂ) := by
    rw [hz_sq, ofReal_pow]; exact congr_arg (· ^ 2) (Complex.ext (ofReal_re _).symm (by simpa))
  exact ⟨by rw [hz_re, ofReal_im], by rw [hz_re, ofReal_re]; exact sq_pos_of_ne_zero hσ_ne,
    by rw [hz_sq, norm_pow, ofReal_re]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2⟩

/-- A nonzero object of Frobenius-Perron dimension `< 2` in a fusion category over `ℂ` is simple
(used in the appendix as "the object is automatically simple"). -/
theorem simple_of_frobeniusPerronDim_lt_two {X : C} (hX : ¬ IsZero X)
    (hlt : frobeniusPerronDim.{0} ℂ X < 2) : Simple X := by
  classical
  let _ : Fintype (SC C) := Fintype.ofFinite _
  have hsum := frobeniusPerronDim_eq_sum.{0} ℂ X
  have htot_lt2 : ∑ S : SC C, simpleMultiplicities X S < 2 := by
    have hle : (∑ S : SC C, (simpleMultiplicities X S : ℝ)) ≤ frobeniusPerronDim.{0} ℂ X := by
      rw [hsum]; exact Finset.sum_le_sum fun S _ => by
        nlinarith [one_le_frobeniusPerronDim ℂ (Simple.not_isZero S.repr),
          (Nat.cast_nonneg (simpleMultiplicities X S) : (0 : ℝ) ≤ _)]
    exact_mod_cast (by push_cast; linarith : ((∑ S : SC C, simpleMultiplicities X S : ℕ) : ℝ) < 2)
  have htot_ne0 : ∑ S : SC C, simpleMultiplicities X S ≠ 0 := fun h0 =>
    hX ((frobeniusPerronDim_eq_zero_iff ℂ X).mp (by
      rw [hsum]; simp [fun S => (Finset.sum_eq_zero_iff.mp h0) S (mem_univ S)]))
  have htot1 : ∑ S : SC C, simpleMultiplicities X S = 1 := (by omega)
  obtain ⟨S, -, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htot_ne0
  have hS1 : simpleMultiplicities X S = 1 := le_antisymm
    (htot1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ S)) (Nat.pos_of_ne_zero hSne)
  obtain ⟨e⟩ := (SplitK0.of_eq_of_iff_nonempty_iso X S.repr).mp <| (k0b C).repr.injective <|
    Finsupp.ext fun T => by
      rw [show (k0b C).repr = (simpleBasis C).repr from rfl, SplitK0.simpleBasis_repr_of,
        SplitK0.simpleBasis_repr_of]
      by_cases hTS : T = S; · subst hTS; simp [hS1]
      · have h0 : simpleMultiplicities X T = 0 := by
          have := Finset.add_sum_erase univ (simpleMultiplicities X) (mem_univ S)
          rw [hS1, htot1] at this
          exact (Finset.sum_eq_zero_iff.mp (by omega)) T (mem_erase.mpr ⟨hTS, mem_univ T⟩)
        simp [h0, Ne.symm hTS]
  exact Simple.of_iso e

omit [Simple (𝟙_ C)] in
private lemma basis_mul_eq_sum_of_supp (A B : SC C) (s : Finset (SC C))
    (h0 : ∀ U, U ∉ s → fc A B U = 0) : k0b C A * k0b C B = ∑ U ∈ s, (fc A B U : ℤ) • k0b C U := by
  let _ : Fintype (SC C) := Fintype.ofFinite _
  rw [show k0b C A * k0b C B = ∑ U : SC C, (fc A B U : ℤ) • k0b C U from
    SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ A B, ← sum_subset (subset_univ s)]
  intro U _ hU; rw [h0 U hU, Nat.cast_zero, zero_smul]

/-- If `g * g = g2` and `g * g2 = 1` in `K₀(C)` then `𝟙`, `g`, `g2` have dimension `1`. -/
private lemma z3_invertible_dims {g g2 : SC C} (hgg : k0b C g * k0b C g = k0b C g2)
    (hgg2 : k0b C g * k0b C g2 = k0b C (k0e C)) :
    fpDim (k0e C) = 1 ∧ fpDim g = 1 ∧ fpDim g2 = 1 := by
  have hfe : fpDim (k0e C) = 1 :=
    (frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _)).trans
      (frobeniusPerronDim_tensorUnit ℂ)
  have hm1 := congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ C) hgg
  have hm2 := congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ C) hgg2
  simp only [map_mul, k0b, SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] at hm1 hm2
  dsimp only [fpDim, k0e] at hfe ⊢
  rw [hfe] at hm2; have hfg : fpDim g = 1 := (by nlinarith [fpPos g, sq_nonneg (fpDim g - 1)])
  exact ⟨hfe, hfg, by dsimp only [fpDim] at hfg ⊢; rw [hfg] at hm1; linarith⟩

private lemma dim_le_of_pos_fusionCoeff {A B z : SC C} (hpos : 0 < fc A B z) :
    fpDim z ≤ fpDim A * fpDim B := by
  let _ : Fintype (SC C) := Fintype.ofFinite _
  have hm : fpDim A * fpDim B = ∑ U : SC C, (fc A B U : ℝ) * fpDim U :=
    frobeniusPerronDim_mul_eq_sum_fusionCoeff A B
  have hle := single_le_sum (f := fun U => (fc A B U : ℝ) * fpDim U)
    (fun U _ => mul_nonneg (Nat.cast_nonneg _) (fpPos U).le) (mem_univ z)
  have : (1 : ℝ) ≤ (fc A B z : ℝ) := (by exact_mod_cast hpos); nlinarith [fpPos z]

/-- If every simple constituent of `A ⊗ B` has dimension at least `FP(A) * FP(B)`, then `A ⊗ B`
is simple. -/
private lemma mul_invertible_core {A B : SC C}
    (hge : ∀ z, 0 < fc A B z → fpDim A * fpDim B ≤ fpDim z) :
    ∃ z : SC C, k0b C A * k0b C B = k0b C z ∧ 0 < fc A B z ∧ fpDim z = fpDim A * fpDim B := by
  classical
  let _ : Fintype (SC C) := Fintype.ofFinite _
  have hm : fpDim A * fpDim B = ∑ U : SC C, (fc A B U : ℝ) * fpDim U :=
    frobeniusPerronDim_mul_eq_sum_fusionCoeff A B
  obtain ⟨z, hpos⟩ : ∃ z : SC C, 0 < fc A B z := by
    by_contra hnone; push Not at hnone
    have : ∑ U : SC C, (fc A B U : ℝ) * fpDim U = 0 :=
      Finset.sum_eq_zero fun U _ => by simp [Nat.eq_zero_of_le_zero (hnone U)]
    linarith [mul_pos (fpPos A) (fpPos B)]
  have hfz : fpDim z = fpDim A * fpDim B :=
    le_antisymm (dim_le_of_pos_fusionCoeff hpos) (hge z hpos)
  have hc1 : fc A B z = 1 := by
    have hle := single_le_sum (f := fun U => (fc A B U : ℝ) * fpDim U)
      (fun U _ => mul_nonneg (Nat.cast_nonneg _) (fpPos U).le) (mem_univ z)
    have : (1 : ℝ) ≤ (fc A B z : ℝ) := (by exact_mod_cast hpos)
    exact_mod_cast (by nlinarith [fpPos z] : (fc A B z : ℝ) = 1)
  refine ⟨z, ?_, hpos, hfz⟩
  rw [basis_mul_eq_sum_of_supp A B {z} (fun U hU => by
    by_contra hne
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (s := ({z, U} : Finset _)) (subset_univ _)
      (f := fun W : SC C => (fc A B W : ℝ) * fpDim W)
      (fun W _ _ => mul_nonneg (Nat.cast_nonneg _) (fpPos W).le)
    rw [sum_pair (Ne.symm (Finset.notMem_singleton.mp hU)), ← hm, hc1, hfz] at hle2
    have : (1 : ℝ) ≤ (fc A B U : ℝ) := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
    push_cast at hle2; nlinarith [fpPos U]), sum_singleton, hc1]; simp

/-- Tensoring a simple object on the left with a simple object of dimension `1` gives a simple
object of the same dimension. -/
private lemma mul_invertible_left {u w : SC C} (hfu : fpDim u = 1) :
    ∃ z : SC C, k0b C u * k0b C w = k0b C z ∧ 0 < fc u w z ∧ fpDim z = fpDim w := by
  obtain ⟨z, hbz, hz, hfz⟩ := mul_invertible_core (A := u) (B := w) fun z hz => by
    have := dim_le_of_pos_fusionCoeff (by rwa [fc_dl] : 0 < fc u.dual z w)
    rw [fpDim_dual] at this; rw [hfu, one_mul] at this ⊢; exact this
  exact ⟨z, hbz, hz, by rw [hfz, hfu, one_mul]⟩

/-- Tensoring a simple object on the right with a simple object of dimension `1` gives a simple
object of the same dimension. -/
private lemma mul_invertible_right {w u : SC C} (hfu : fpDim u = 1) :
    ∃ z : SC C, k0b C w * k0b C u = k0b C z ∧ 0 < fc w u z ∧ fpDim z = fpDim w := by
  obtain ⟨z, hbz, hz, hfz⟩ := mul_invertible_core (A := w) (B := u) fun z hz => by
    have := dim_le_of_pos_fusionCoeff (by rwa [fc_dr] : 0 < fc z u.dual w)
    rw [fpDim_dual] at this; rw [hfu, mul_one] at this ⊢; exact this
  exact ⟨z, hbz, hz, by rw [hfz, hfu, mul_one]⟩

private lemma fpDim_eq_ostrik_of_sq_C (U : SC C)
    (hU : ((fpDim U ^ 2 : ℝ) : ℂ) = (5 + (√21 : ℂ)) / 2) : fpDim U = (√3 + √7) / 2 := by
  have hsq := congr_arg Complex.re hU; simp only [ofReal_re, div_ofNat_re, add_re, re_ofNat] at hsq
  rw [← sqrt_five_add_sqrt_21, ← hsq, Real.sqrt_sq (fpPos U).le]

/-- Lemma A.4.2 applied to the squared dimensions of a finite set of simple classes. -/
private lemma ostrik_decom_of_finset (R : Finset (SC C))
    (hR : ∑ S ∈ R, fpDim S ^ 2 = (15 + 3 * √21) / 2) :
    let M : Multiset ℂ := R.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))
    M = {(15 + 3 * (√21 : ℂ)) / 2} ∨ M = {(5 + (√21 : ℂ)) / 2, 5 + (√21 : ℂ)} ∨
    M = {(5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2} :=
  totallyPositive_decomposition_classification _ (fun _ hα => by
    rcases mem_map.mp hα with ⟨S, _, rfl⟩; exact isTotallyPosMax_sq_frobeniusPerronDim S)
    (by
      rw [show (R.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))).sum =
            ((∑ S ∈ R, fpDim S ^ 2 : ℝ) : ℂ) by
          rw [Finset.sum_eq_multiset_sum]; change (R.val.map (ofRealHom ∘ _)).sum = _
          rw [← Multiset.map_map, ← map_multiset_sum]; rfl, hR]; push_cast; ring)

end FiniteSimple

end FusionCategoryLemmas

/-! ### Proposition A.4.1: the Izumi-Xu fusion rules -/

private lemma finset_sum_three {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → M) :
    ∑ x ∈ ({a, b, c} : Finset α), f x = f a + f b + f c := by
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc]

private lemma finset_sum_four {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (f : α → M) : ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + f b + f c + f d := by
  rw [sum_insert (by simp [hab, hac, had]), finset_sum_three hbc hbd hcd, ← add_assoc, ← add_assoc]

private lemma finset_card_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma finset_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), finset_card_three hbc hbd hcd]

/-- The real number
`147 / (64 sin(π/21) sin(4π/21) sin(5π/21) sin(π/7) sin(2π/7) sin(3π/7))²`, which the proof of
Proposition A.4.1 quotes as the global dimension of the modular category `𝒞(G₂, 3)`. It equals
`3 ((7 + √21)/2)²` by `dim_G2_level3_eq`. The category `𝒞(G₂, 3)` itself is not formalized. -/
noncomputable def dimG2Level3Formula : ℝ :=
  147 / (64 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) *
    Real.sin (π / 7) * Real.sin (2 * π / 7) * Real.sin (3 * π / 7)) ^ 2

section IzumiXu
variable (IX : Type*) [Category* IX] [Abelian IX] [Linear ℂ IX] [MonoidalCategory IX]
  [MonoidalPreadditive IX] [MonoidalLinear ℂ IX] [RigidCategory IX] [PivotalCategory IX]
  [IsFiniteSemisimpleCategory IX] [EssentiallySmall.{0} IX] [IsSphericalFusionCategory ℂ IX]
  [Simple (𝟙_ IX)] [Fintype (SimpleClasses IX)]

/-- The properties of the Izumi-Xu category `ℐ𝒳 = 𝒞(G₂, 3)_{A₁}` that the proof of
Proposition A.4.1 takes from the literature, as assumptions on a spherical fusion category `IX`
over `ℂ`.

In the paper, `A₁` is the algebra in the modular category `𝒞(G₂, 3)` coming from the conformal
embedding `(G₂)₃ ⊂ (E₆)₁`, the category of its modules is `ℐ𝒳`, and the dyslectic modules form a
copy of `𝒞(E₆, 1)`, which is pointed with group `ℤ/3` and has global dimension `3`. Theorem A.2.1
(i) then gives `dim ℐ𝒳 = dim 𝒞(G₂, 3) / dim A₁` and `3 = dim 𝒞(G₂, 3) / (dim A₁)²`, and
`dim 𝒞(G₂, 3)` is given by `dimG2Level3Formula`. None of this is formalized: the fields below
record the resulting numerical and combinatorial facts. The structure is not shown to be
inhabited, that is, no category `IX` with these properties is constructed. -/
structure IzumiXuInput where
  /-- The dimension of the algebra `A₁`. -/
  dimA1 : ℝ
  /-- The dimension of `A₁` is positive. -/
  dimA1_pos : 0 < dimA1
  /-- Theorem A.2.1 (i) for the category of modules: `dim IX = dim 𝒞(G₂, 3) / dim A₁`. -/
  dim_IX_eq : frobeniusPerronGlobalDim.{0} ℂ IX = dimG2Level3Formula / dimA1
  /-- Theorem A.2.1 (i) for the dyslectic modules, a category of global dimension `3`:
  `3 = dim 𝒞(G₂, 3) / (dim A₁)²`. -/
  dim_IX0_eq : (3 : ℝ) = dimG2Level3Formula / dimA1 ^ 2
  /-- A simple object `g` generating the pointed subcategory with group `ℤ/3`. -/
  g : SimpleClasses IX
  /-- The simple object `g²`. -/
  g2 : SimpleClasses IX
  /-- `g` is not the unit object. -/
  g_ne_unit : g ≠ classOf (𝟙_ IX)
  /-- `g²` is not the unit object. -/
  g2_ne_unit : g2 ≠ classOf (𝟙_ IX)
  /-- `g` and `g²` are distinct. -/
  g_ne_g2 : g ≠ g2
  /-- `g ⊗ g = g²` in `K₀(IX)`. -/
  g_mul_g : simpleBasis.{0} IX g * simpleBasis.{0} IX g = simpleBasis.{0} IX g2
  /-- `g ⊗ g² = 𝟙` in `K₀(IX)`. -/
  g_mul_g2 : simpleBasis.{0} IX g * simpleBasis.{0} IX g2 = simpleBasis.{0} IX (classOf (𝟙_ IX))
variable {IX}

/-- **Proposition A.4.1**, conditional on `IzumiXuInput IX`. Let `IX` be a spherical fusion
category over `ℂ` with the properties in `IzumiXuInput` (these stand for the unformalized
construction of the Izumi-Xu category). Then `dim A₁ = (7 + √21)/2`, the global dimension of `IX`
is `(21 + 3√21)/2`, and `IX` has exactly four simple objects `𝟙, g, g², X`, where
`FP(X) = (3 + √21)/2` and, in `K₀(IX)`,
`g X = g² X = X g = X g² = X` and `X X = 𝟙 + g + g² + 3 X`. -/
theorem IzumiXuInput.simples_and_fusion_rules (h : IzumiXuInput IX) :
    h.dimA1 = (7 + √21) / 2 ∧ frobeniusPerronGlobalDim.{0} ℂ IX = (21 + 3 * √21) / 2 ∧
    ∃ X : SimpleClasses IX, let e := classOf (𝟙_ IX); let b := simpleBasis.{0} IX
      X ≠ e ∧ X ≠ h.g ∧ X ≠ h.g2 ∧ (∀ S : SimpleClasses IX, S = e ∨ S = h.g ∨ S = h.g2 ∨ S = X) ∧
      frobeniusPerronDim.{0} ℂ X.repr = (3 + √21) / 2 ∧
      b h.g * b X = b X ∧ b h.g2 * b X = b X ∧ b X * b h.g = b X ∧ b X * b h.g2 = b X ∧
      b X * b X = b e + b h.g + b h.g2 + (3 : ℤ) • b X := by
  classical
  have hG2 : dimG2Level3Formula = 3 * ((7 + √21) / 2) ^ 2 := dim_G2_level3_eq
  have hdimA1 : h.dimA1 = (7 + √21) / 2 := by
    have h1 := h.dim_IX0_eq; rw [hG2, eq_div_iff (pow_ne_zero 2 h.dimA1_pos.ne')] at h1
    nlinarith [h.dimA1_pos, sqrt_twentyOne_pos]
  have hdimIX : frobeniusPerronGlobalDim.{0} ℂ IX = (21 + 3 * √21) / 2 := by
    rw [h.dim_IX_eq, hG2, hdimA1]; field_simp [(by positivity : (7 + √21) / 2 ≠ 0)]; ring
  set e := k0e IX; set b := k0b IX
  obtain ⟨hfe, hfg, hfg2⟩ := z3_invertible_dims h.g_mul_g h.g_mul_g2
  let P : Finset (SC IX) := {e, h.g, h.g2}; let R := univ \ P
  have hR_sum : ∑ S ∈ R, fpDim S ^ 2 = (15 + 3 * √21) / 2 := by
    have : ∑ S ∈ R, fpDim S ^ 2 + ∑ S ∈ P, fpDim S ^ 2 = frobeniusPerronGlobalDim.{0} ℂ IX := by
      rw [frobeniusPerronGlobalDim_def, ← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (subset_univ P)]
    rw [finset_sum_three h.g_ne_unit.symm h.g2_ne_unit.symm h.g_ne_g2, hfe, hfg, hfg2] at this
    linarith
  let S_mult : Multiset ℂ := R.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))
  have hcase1 : S_mult = {(15 + 3 * (√21 : ℂ)) / 2} := by
    have hno_23 : (5 + (√21 : ℂ)) / 2 ∈ S_mult →
        (∀ α ∈ S_mult, α = (5 + (√21 : ℂ)) / 2 ∨ α = 5 + (√21 : ℂ)) → False := by
      intro hmem1 hmem23; rcases mem_map.mp hmem1 with ⟨S₁, _, hS₁⟩
      set d1 := (√3 + √7) / 2; set d2 := √(5 + √21)
      have hd1 : fpDim S₁ = d1 := fpDim_eq_ostrik_of_sq_C S₁ hS₁
      have hvals (U : SC IX) : fpDim U = 1 ∨ fpDim U = d1 ∨ fpDim U = d2 := by
        by_cases hUP : U ∈ P
        · simp only [P, mem_insert, Finset.mem_singleton] at hUP
          rcases hUP with rfl | rfl | rfl <;> exact Or.inl ‹_›
        · rcases hmem23 _ (mem_map.mpr ⟨U, mem_sdiff.mpr ⟨mem_univ U, hUP⟩, rfl⟩) with hU1 | hU2
          · exact Or.inr (Or.inl (fpDim_eq_ostrik_of_sq_C U hU1))
          · right; right; have hsq := congr_arg Complex.re hU2
            simp only [ofReal_re, add_re, re_ofNat] at hsq
            simp only [d2]; rw [← hsq, Real.sqrt_sq (fpPos U).le]
      refine not_exists_sq_eq_int_combination_sqrt
        ⟨∑ U : SC IX, if fpDim U = 1 then (fc S₁ S₁ U : ℤ) else 0,
         ∑ U : SC IX, if fpDim U ≠ 1 ∧ fpDim U = d1 then (fc S₁ S₁ U : ℤ) else 0,
         ∑ U : SC IX, if fpDim U ≠ 1 ∧ fpDim U ≠ d1 then (fc S₁ S₁ U : ℤ) else 0, ?_⟩
      change d1 ^ 2 = _; conv_lhs => rw [sq, ← hd1] -- fold d1
      rw [show fpDim S₁ * fpDim S₁ = ∑ U : SC IX, (fc S₁ S₁ U : ℝ) * fpDim U from
        frobeniusPerronDim_mul_eq_sum_fusionCoeff S₁ S₁]
      simp only [Int.cast_sum, sum_mul, ← sum_add_distrib]; refine sum_congr rfl fun U _ => ?_
      by_cases h1 : fpDim U = 1
      · simp [h1]
      · by_cases h2 : fpDim U = d1
        · simp only [ne_eq, h1, not_false_eq_true, true_and, ↓reduceIte]; simp [h2, d1]
        · have h3 := (hvals U).resolve_left h1 |>.resolve_left h2
          simp only [ne_eq, h1, h2, not_false_eq_true, and_self, and_false, ↓reduceIte]
          rw [h3]; simp [d2]
    have hdec : S_mult = _ ∨ S_mult = _ ∨ S_mult = _ := ostrik_decom_of_finset R hR_sum
    rcases hdec with h1 | h2 | h3
    · exact h1
    · exact (hno_23 (by rw [h2]; exact Multiset.mem_cons_self _ _) fun α hα => by
        rw [h2] at hα; exact (mem_cons.mp hα).elim Or.inl fun h' =>
          Or.inr (Multiset.mem_singleton.mp h')).elim
    · exact (hno_23 (by rw [h3]; exact Multiset.mem_cons_self _ _) fun α hα => by
        rw [h3] at hα; exact (mem_cons.mp hα).elim Or.inl fun h' =>
          (mem_cons.mp h').elim Or.inl fun h'' => Or.inl (Multiset.mem_singleton.mp h'')).elim
  obtain ⟨X, hRX⟩ := card_eq_one.mp (by simpa [S_mult] using congr_arg Multiset.card hcase1)
  have hX_notP : X ∉ P := (mem_sdiff.mp (hRX ▸ Finset.mem_singleton_self X)).right
  have hXne (u : SC IX) (hu : u ∈ P) : X ≠ u := fun h => hX_notP (h ▸ hu)
  have hXe := hXne e (by simp [P]); have hXg := hXne h.g (by simp [P])
  have hXg2 := hXne h.g2 (by simp [P])
  have hall (S : SC IX) : S = e ∨ S = h.g ∨ S = h.g2 ∨ S = X :=
    if hSP : S ∈ P then by simp only [P, mem_insert, Finset.mem_singleton] at hSP; tauto
    else Or.inr <| Or.inr <| Or.inr <|
      Finset.mem_singleton.mp (hRX ▸ mem_sdiff.mpr ⟨mem_univ S, hSP⟩)
  have hfX : fpDim X = (3 + √21) / 2 := by
    rw [hRX, sum_singleton] at hR_sum
    rw [← sqrt_fifteen_add_three_sqrt_21, ← hR_sum, Real.sqrt_sq (fpPos X).le]
  have h_uniq_X (S : SC IX) (hS : fpDim S = (3 + √21) / 2) : S = X := by
    rcases hall S with rfl | rfl | rfl | rfl <;> first | rfl | nlinarith [sqrt_twentyOne_pos]
  have hX_dual : X.dual = X := h_uniq_X X.dual (by rw [fpDim_dual, hfX])
  have h_g_X : b h.g * b X = b X := by
    obtain ⟨z, hz, _, hfz⟩ := mul_invertible_left hfg (w := X)
    rwa [h_uniq_X z (hfz.trans hfX)] at hz
  have h_g2_X : b h.g2 * b X = b X := (by rw [← h.g_mul_g, mul_assoc, h_g_X, h_g_X])
  have h_X_g : b X * b h.g = b X := by
    obtain ⟨z, hz, _, hfz⟩ := mul_invertible_right hfg (w := X)
    rwa [h_uniq_X z (hfz.trans hfX)] at hz
  have h_X_g2 : b X * b h.g2 = b X := (by rw [← h.g_mul_g, ← mul_assoc, h_X_g, h_X_g])
  have h_X_X : b X * b X = b e + b h.g + b h.g2 + (3 : ℤ) • b X := by
    have hNe : fc X X e = 1 := (by rw [fc_unit, hX_dual]; simp)
    have hNu {u : SC IX} (hu : b X * b u = b X) : fc X X u = 1 := by
      rw [← hX_dual, fc_dl, hX_dual]; exact fusionCoeff_of_mul_basis hu
    have hNg := hNu h_X_g; have hNg2 := hNu h_X_g2
    have huniv : (univ : Finset (SC IX)) = {e, h.g, h.g2, X} := by
      ext U; simp only [mem_univ, mem_insert, Finset.mem_singleton, true_iff]; exact hall U
    have hNX : fc X X X = 3 := by
      have hm : fpDim X * fpDim X = ∑ U : SC IX, (fc X X U : ℝ) * fpDim U :=
        frobeniusPerronDim_mul_eq_sum_fusionCoeff X X
      rw [huniv, finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm hXe.symm
        h.g_ne_g2 hXg.symm hXg2.symm, hNe, hNg, hNg2, hfe, hfg, hfg2, hfX] at hm
      exact_mod_cast (by nlinarith [sq_sqrt_twentyOne, sqrt_twentyOne_pos] : (fc X X X : ℝ) = 3)
    rw [show b X * b X = ∑ U : SC IX, (fc X X U : ℤ) • b U from
      SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ X X, huniv,
      finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm hXe.symm h.g_ne_g2 hXg.symm hXg2.symm,
      hNe, hNg, hNg2, hNX]; simp only [Nat.cast_one, one_smul, Nat.cast_ofNat]; rfl
  exact ⟨hdimA1, hdimIX, X, hXe, hXg, hXg2, hall, hfX, h_g_X, h_g2_X, h_X_g, h_X_g2, h_X_X⟩

end IzumiXu

/-! ### Theorem A.5.1 and Proposition A.6.1: the category `𝒱` -/

/-- The forgetful map `K(𝒵(C)) ⊗ ℚ → K₀(C) ⊗ ℚ` from the Grothendieck ring of the Drinfeld centre
is surjective. The image of `K(𝒵(C))` in `K₀(C)` is the subgroup generated by the classes of the
objects `Z.fst` underlying objects `Z` of the centre, so the statement is: every `x : K₀(C)` has a
positive multiple in that subgroup. -/
def IsForgetCenterRationallySurjective (C : Type*) [Category* C] [Abelian C]
    [MonoidalCategory C] [EssentiallySmall.{0} C] : Prop :=
  ∀ x : SplitK0.{0} C, ∃ n : ℕ, 0 < n ∧
    n • x ∈ AddSubgroup.closure (Set.range fun Z : Center C => (SplitK0.of Z.fst : SplitK0.{0} C))

section OstrikTheory
variable (V : Type*) [Category* V] [Abelian V] [Linear ℂ V] [MonoidalCategory V]
  [MonoidalPreadditive V] [MonoidalLinear ℂ V] [RigidCategory V] [PivotalCategory V]
  [IsFiniteSemisimpleCategory V] [EssentiallySmall.{0} V] [IsSphericalFusionCategory ℂ V]
  [Simple (𝟙_ V)] [Fintype (SimpleClasses V)]

/-- The properties of Ostrik's category `𝒱` that the proofs of Theorem A.5.1 and
Proposition A.6.1 take from the literature, as assumptions on a spherical fusion category `V`
over `ℂ`.

In the paper `𝒱` is obtained from Theorem A.2.2 applied to `𝒞(G₂, 3) ⊠ 𝒞(sl₂, 4)`, together with
Remark A.4.3: it satisfies `𝒵(𝒱) ≃ 𝒞(G₂, 3) ⊠ 𝒞(sl₂, 4)` and is `ℤ/2`-graded with neutral
component the Izumi-Xu category. None of that is formalized. The fields record three
consequences:

* a `ℤ/2`-grading on the simple objects whose degree `0` part consists of `𝟙, g, g², X` with the
  fusion rules of Proposition A.4.1 (Theorem A.5.1 (ii));
* an object `mObj` of dimension `√3` (in the paper, the image of an object of `𝒵(𝒱)`);
* the two facts about the Drinfeld centre `𝒵(𝒱)` that Section A.6 uses to show
  `V ⊗ g ≄ g ⊗ V`: the conclusion of Lemma 8.49 of Etingof, Nikshych and Ostrik,
  *On fusion categories*, for `V` (field `forget_center_surjective_of_comm`), and the fact that
  the object underlying any object of `𝒵(𝒱)` is self-dual (field `center_obj_self_dual`).

The structure is not shown to be inhabited, that is, no category `V` with these properties is
constructed. -/
structure OstrikCategoryInput where
  /-- The `ℤ/2`-grading, as a function on simple classes. -/
  deg : SimpleClasses V → ZMod 2
  /-- The unit object has degree `0`. -/
  deg_unit : deg (classOf (𝟙_ V)) = 0
  /-- The grading is compatible with the tensor product: every simple constituent `U` of `S ⊗ T`
  has degree `deg S + deg T`. -/
  deg_mul : ∀ S T U : SimpleClasses V, 0 < fusionCoeff ℂ S T U → deg U = deg S + deg T
  /-- Duality preserves the degree. -/
  deg_dual : ∀ S : SimpleClasses V, deg S.dual = deg S
  /-- The simple object `g` of the neutral component. -/
  g : SimpleClasses V
  /-- The simple object `g²` of the neutral component. -/
  g2 : SimpleClasses V
  /-- The simple object `X` of the neutral component. -/
  X : SimpleClasses V
  /-- `g` has degree `0`. -/
  g_deg : deg g = 0
  /-- `g²` has degree `0`. -/
  g2_deg : deg g2 = 0
  /-- `X` has degree `0`. -/
  X_deg : deg X = 0
  /-- `g` is not the unit object. -/
  g_ne_unit : g ≠ classOf (𝟙_ V)
  /-- `g²` is not the unit object. -/
  g2_ne_unit : g2 ≠ classOf (𝟙_ V)
  /-- `X` is not the unit object. -/
  X_ne_unit : X ≠ classOf (𝟙_ V)
  /-- `g` and `g²` are distinct. -/
  g_ne_g2 : g ≠ g2
  /-- `g` and `X` are distinct. -/
  g_ne_X : g ≠ X
  /-- `g²` and `X` are distinct. -/
  g2_ne_X : g2 ≠ X
  /-- The simple objects of degree `0` are exactly `𝟙, g, g², X`. -/
  V0_complete : ∀ S : SimpleClasses V, deg S = 0 → S = classOf (𝟙_ V) ∨ S = g ∨ S = g2 ∨ S = X
  /-- `g ⊗ g = g²` in `K₀(V)`. -/
  g_mul_g : simpleBasis.{0} V g * simpleBasis.{0} V g = simpleBasis.{0} V g2
  /-- `g ⊗ g² = 𝟙` in `K₀(V)`. -/
  g_mul_g2 : simpleBasis.{0} V g * simpleBasis.{0} V g2 = simpleBasis.{0} V (classOf (𝟙_ V))
  /-- `X ⊗ X = 𝟙 + g + g² + 3X` in `K₀(V)`, as in Proposition A.4.1. -/
  X_mul_X : simpleBasis.{0} V X * simpleBasis.{0} V X = simpleBasis.{0} V (classOf (𝟙_ V)) +
    simpleBasis.{0} V g + simpleBasis.{0} V g2 + (3 : ℤ) • simpleBasis.{0} V X
  /-- An object of `V` of Frobenius-Perron dimension `√3`. It is not assumed to be simple or to
  have degree `1`; both are proved. -/
  mObj : V
  /-- `mObj` has Frobenius-Perron dimension `√3`. -/
  mObj_dim : frobeniusPerronDim.{0} ℂ mObj = √3
  /-- Assumption: the conclusion of Lemma 8.49 of Etingof, Nikshych and Ostrik, *On fusion
  categories*, for `V`. **If the Grothendieck ring `K₀(V)` is commutative, then the forgetful map
  `K(𝒵(V)) ⊗ ℚ → K₀(V) ⊗ ℚ` is surjective.** The lemma holds for every fusion category; it is
  assumed here because its proof is not formalized. -/
  forget_center_surjective_of_comm : (∀ x y : SplitK0.{0} V, x * y = y * x) →
    IsForgetCenterRationallySurjective V
  /-- Assumption: **the object of `V` underlying any object of the Drinfeld centre `𝒵(V)` is
  isomorphic to its dual.** In the paper every object of `𝒵(𝒱) ≃ 𝒞(G₂, 3) ⊠ 𝒞(sl₂, 4)` is
  self-dual, and the forgetful functor `𝒵(𝒱) ⥤ 𝒱` is monoidal, so it preserves duals. This is
  specific to `𝒱` and is the only trace of the equivalence `𝒵(𝒱) ≃ 𝒞(G₂, 3) ⊠ 𝒞(sl₂, 4)` in
  this structure. -/
  center_obj_self_dual : ∀ Z : Center V, Nonempty (Z.fstᘁ ≅ Z.fst)
variable {V}

/-- If `K₀(V)` is commutative, then every `x : K₀(V)` has a positive multiple fixed by the duality
involution of `K₀(V)`: by `forget_center_surjective_of_comm` a multiple of `x` is an integer
combination of classes of objects underlying `𝒵(V)`, and these are self-dual by
`center_obj_self_dual`. Since the other fields force `g* = g² ≠ g`, it follows that `K₀(V)` is
not commutative; this is the argument of Section A.6 of the paper. -/
theorem OstrikCategoryInput.dual_smul_eq_self_of_comm (h : OstrikCategoryInput V)
    (hcomm : ∀ x y : SplitK0.{0} V, x * y = y * x) (x : SplitK0.{0} V) :
    ∃ n : ℕ, 0 < n ∧ SplitK0.dual (n • x) = n • x := by
  obtain ⟨n, hn, hmem⟩ := h.forget_center_surjective_of_comm hcomm x
  refine ⟨n, hn, ?_⟩
  generalize n • x = y at hmem
  induction hmem using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨Z, rfl⟩ := hz
    rw [SplitK0.dual_of]
    exact SplitK0.of_congr (h.center_obj_self_dual Z).some
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | neg a _ ha => rw [map_neg, ha]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma ostrik_g2_mul_g (h : OstrikCategoryInput V) :
    k0b V h.g2 * k0b V h.g = k0b V (k0e V) := by rw [← h.g_mul_g, mul_assoc, h.g_mul_g, h.g_mul_g2]

private lemma ostrik_g2_mul_g2 (h : OstrikCategoryInput V) :
    k0b V h.g2 * k0b V h.g2 = k0b V h.g := by
  conv_lhs => arg 1; rw [← h.g_mul_g]
  rw [mul_assoc, h.g_mul_g2, ← SplitK0.one_eq_simpleBasis, mul_one]

private lemma ostrik_V0_filter [DecidableEq (SC V)] (h : OstrikCategoryInput V) :
    univ.filter (fun Z : SC V => h.deg Z = 0) = {k0e V, h.g, h.g2, h.X} := by
  ext Z; simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_singleton]
  exact ⟨h.V0_complete Z, fun hZ => by
    rcases hZ with rfl | rfl | rfl | rfl; exacts [h.deg_unit, h.g_deg, h.g2_deg, h.X_deg]⟩

/-- Dimensions and duals in the neutral component: `𝟙, g, g²` have dimension `1`,
`FP(X) = (3 + √21)/2`, `g* = g²` and `X* = X`. -/
private lemma ostrik_V0_dims (h : OstrikCategoryInput V) :
    fpDim (k0e V) = 1 ∧ fpDim h.g = 1 ∧ fpDim h.g2 = 1 ∧ fpDim h.X = (3 + √21) / 2 ∧
    h.g.dual = h.g2 ∧ h.g2.dual = h.g ∧ h.X.dual = h.X := by
  classical
  obtain ⟨hfe, hfg, hfg2⟩ := z3_invertible_dims h.g_mul_g h.g_mul_g2
  have hfX : fpDim h.X = (3 + √21) / 2 := by
    have hm := congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ V) h.X_mul_X
    rw [map_mul, map_add, map_add, map_add, map_zsmul, zsmul_eq_mul, Int.cast_ofNat] at hm
    simp only [SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] at hm -- fold fpDim
    change fpDim h.X * fpDim h.X = fpDim (k0e V) + fpDim h.g + fpDim h.g2 + 3 * fpDim h.X at hm
    rw [hfe, hfg, hfg2] at hm
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by nlinarith [sq_sqrt_twentyOne] : (fpDim h.X - 3 / 2) ^ 2 = (√21 / 2) ^ 2)).elim
      (fun _ => by linarith) (fun _ => by nlinarith [sqrt_twentyOne_pos, fpPos h.X])
  have hg_dual : h.g.dual = h.g2 := by
    have h1 := fusionCoeff_of_mul_basis h.g_mul_g2; rw [fc_unit] at h1; split_ifs at h1 with heq
    exact (congr_arg SimpleClasses.dual heq).trans (SimpleClasses.dual_dual h.g2)
  have hX_dual : h.X.dual = h.X := by
    have hfd : fpDim h.X.dual = (3 + √21) / 2 := (by rw [fpDim_dual, hfX])
    have hne1 : (3 + √21) / 2 ≠ 1 := (by nlinarith [sqrt_twentyOne_pos])
    rcases h.V0_complete h.X.dual (by rw [h.deg_dual, h.X_deg]) with heq | heq | heq | heq
    exacts [absurd (by rw [heq, show fpDim (k0e V) = 1 from hfe] at hfd; exact hfd.symm) hne1,
      absurd (by rw [heq, hfg] at hfd; exact hfd.symm) hne1,
      absurd (by rw [heq, hfg2] at hfd; exact hfd.symm) hne1, heq]
  exact ⟨hfe, hfg, hfg2, hfX, hg_dual, by rw [← hg_dual, SimpleClasses.dual_dual], hX_dual⟩

/-- The product of two simple objects `A`, `B` of degree `1` has only constituents of degree `0`,
so `FP(A) * FP(B)` is the corresponding combination of the dimensions of `𝟙, g, g², X`. -/
private lemma ostrik_sum_deg0_mul (h : OstrikCategoryInput V) {A B : SC V}
    (hAd : h.deg A = 1) (hBd : h.deg B = 1) :
    fpDim A * fpDim B = (fc A B (k0e V) : ℝ) + (fc A B h.g : ℝ) + (fc A B h.g2 : ℝ) +
      (fc A B h.X : ℝ) * ((3 + √21) / 2) ∧ ∀ Z : SC V, h.deg Z ≠ 0 → fc A B Z = 0 := by
  classical
  obtain ⟨hfe, hfg, hfg2, hfX, -, -, -⟩ := ostrik_V0_dims h
  have hZ0 (Z : SC V) (hZ : h.deg Z ≠ 0) : fc A B Z = 0 := by
    by_contra hne; have hd0 := h.deg_mul A B Z (Nat.pos_of_ne_zero hne)
    rw [hAd, hBd, show (1 + 1 : ZMod 2) = 0 by decide] at hd0; exact hZ hd0
  have hm : fpDim A * fpDim B = ∑ U : SC V, (fc A B U : ℝ) * fpDim U :=
    frobeniusPerronDim_mul_eq_sum_fusionCoeff A B
  rw [← sum_subset (subset_univ (univ.filter (fun Z => h.deg Z = 0)))
    (fun Z _ hZ => by simp [hZ0 Z (by simpa using hZ)]), ostrik_V0_filter h,
    finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm h.X_ne_unit.symm
      h.g_ne_g2 h.g_ne_X h.g2_ne_X, hfe, hfg, hfg2, hfX] at hm; exact ⟨by linarith, hZ0⟩

private lemma ostrik_mul_deg1_eq (h : OstrikCategoryInput V) {A B : SC V}
    (hAd : h.deg A = 1) (hBd : h.deg B = 1) :
    k0b V A * k0b V B = (fc A B (k0e V) : ℤ) • k0b V (k0e V) + (fc A B h.g : ℤ) • k0b V h.g +
      (fc A B h.g2 : ℤ) • k0b V h.g2 + (fc A B h.X : ℤ) • k0b V h.X := by
  classical
  rw [basis_mul_eq_sum_of_supp A B {k0e V, h.g, h.g2, h.X} fun U hU =>
    (ostrik_sum_deg0_mul h hAd hBd).right U fun h0 => hU (by
      rcases h.V0_complete U h0 with rfl | rfl | rfl | rfl <;> simp [k0e]),
    finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm h.X_ne_unit.symm
      h.g_ne_g2 h.g_ne_X h.g2_ne_X]

private lemma ostrik_deg0_coeffs_of_prod (h : OstrikCategoryInput V) {A B : SC V} {m : ℕ}
    (hAd : h.deg A = 1) (hBd : h.deg B = 1)
    (hAB : fpDim A * fpDim B = ((2 * m + 3 : ℕ) + √21) / 2) :
    fc A B h.X = 1 ∧ fc A B (k0e V) + fc A B h.g + fc A B h.g2 = m := by
  obtain ⟨hm, -⟩ := ostrik_sum_deg0_mul h hAd hBd; rw [hAB] at hm
  have hrat := rat_linear_indep_sqrt_21
    (q₁ := (fc A B (k0e V) : ℚ) + (fc A B h.g : ℚ) + (fc A B h.g2 : ℚ) + (3 / 2 : ℚ) * fc A B h.X)
    (r₁ := (1 / 2 : ℚ) * fc A B h.X) (q₂ := (m : ℚ) + 3 / 2) (r₂ := 1 / 2)
    (by push_cast at hm ⊢; linarith)
  have hNX : fc A B h.X = 1 := (by exact_mod_cast (by linarith [hrat.right] : (fc A B h.X : ℚ) = 1))
  have h1 := hrat.left; rw [hNX] at h1
  exact ⟨hNX, by exact_mod_cast (by push_cast at h1 ⊢; linarith :
    ((fc A B (k0e V) + fc A B h.g + fc A B h.g2 : ℕ) : ℚ) = m)⟩

/-- If the odd part is nonzero, the sums of squared dimensions over the odd and the even simple
objects agree. -/
private lemma ostrik_V1_dim_eq_V0 (h : OstrikCategoryInput V) (T : SC V) (hT : h.deg T = 1) :
    ∑ S ∈ univ.filter (fun S => h.deg S = 1), fpDim S ^ 2 =
      ∑ S ∈ univ.filter (fun S => h.deg S = 0), fpDim S ^ 2 := by
  let F (c : ZMod 2) := univ.filter (fun S : SC V => h.deg S = c)
  have hfilt (A B : SC V) (c : ZMod 2) (hc : h.deg A + h.deg B = c) :
      fpDim A * fpDim B = ∑ U ∈ F c, (fc A B U : ℝ) * fpDim U := by
    rw [show fpDim A * fpDim B = ∑ U : SC V, (fc A B U : ℝ) * fpDim U from
      frobeniusPerronDim_mul_eq_sum_fusionCoeff A B, sum_filter]
    refine sum_congr rfl fun U _ => ?_; split_ifs with hU
    exacts [rfl, by simp [show fc A B U = 0 by
      by_contra hne; exact hU ((h.deg_mul A B U (Nat.pos_of_ne_zero hne)).trans hc)]]
  have heq : fpDim T * ∑ S ∈ F 0, fpDim S ^ 2 = fpDim T * ∑ U ∈ F 1, fpDim U ^ 2 := calc
    _ = ∑ S ∈ F 0, ∑ U ∈ F 1, (fc T S U : ℝ) * fpDim S * fpDim U := by
      rw [mul_sum]; refine sum_congr rfl fun S hS => ?_
      rw [sq, ← mul_assoc, hfilt T S 1 (by rw [hT, (mem_filter.mp hS).right, add_zero]), sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm, mul_sum]; refine sum_congr rfl fun U hU => ?_
      have hm := hfilt T.dual U 0 (by rw [h.deg_dual, hT, (mem_filter.mp hU).right]; decide)
      rw [fpDim_dual] at hm; simp_rw [← fc_dl T U]; rw [← sum_mul, ← hm]; ring
  nlinarith [fpPos T]

private lemma ostrik_exists_fixed_of_involution {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → α) (hf : Function.Involutive f)
    (hclosed : ∀ x, (x = a ∨ x = b ∨ x = c) → (f x = a ∨ f x = b ∨ f x = c)) :
    ∃ x, (x = a ∨ x = b ∨ x = c) ∧ f x = x := by
  by_contra hno; push Not at hno
  have h1 := hf a; have h2 := hf b; have h3 := hf c
  rcases hclosed a (by simp) with ha | ha | ha <;> rcases hclosed b (by simp) with hb | hb | hb <;>
    rcases hclosed c (by simp) with hc | hc | hc <;> simp_all

/-- `v ⊗ g ≄ g ⊗ v`: otherwise `K₀(V)`, which is generated by `g` and `v`, would be commutative,
and `dual_smul_eq_self_of_comm` would make `g` self-dual, contradicting `g* = g²`. -/
private lemma ostrik_comm_K0_absurd (h : OstrikCategoryInput V) {M v gv g2v : SC V}
    (hall : ∀ S : SC V, S = k0e V ∨ S = h.g ∨ S = h.g2 ∨ S = h.X ∨ S = M ∨ S = v ∨ S = gv ∨ S = g2v)
    (hg_dual : h.g.dual = h.g2) (h_g_v : k0b V h.g * k0b V v = k0b V gv)
    (h_g2_v : k0b V h.g2 * k0b V v = k0b V g2v)
    (hvv : k0b V v * k0b V v = k0b V (k0e V) + k0b V h.X)
    (hXv : k0b V h.X * k0b V v = k0b V M + k0b V v + k0b V gv + k0b V g2v)
    (hcomm_gv : k0b V v * k0b V h.g = k0b V h.g * k0b V v) : False := by
  set b := k0b V; set R := Subring.closure ({b h.g, b v} : Set (SplitK0.{0} V))
  have hgR : b h.g ∈ R := Subring.subset_closure (by simp)
  have hvR : b v ∈ R := Subring.subset_closure (by simp)
  have heR : b (k0e V) ∈ R := (by rw [← SplitK0.one_eq_simpleBasis]; exact one_mem R)
  have hg2R : b h.g2 ∈ R := h.g_mul_g ▸ mul_mem hgR hgR
  have hXR : b h.X ∈ R := (by rw [eq_sub_of_add_eq' hvv.symm]; exact sub_mem (mul_mem hvR hvR) heR)
  have hgvR : b gv ∈ R := h_g_v ▸ mul_mem hgR hvR; have hg2vR := h_g2_v ▸ mul_mem hg2R hvR
  have hMR : b M ∈ R := by
    rw [show b M = b h.X * b v - b v - b gv - b g2v by rw [hXv]; abel]
    exact sub_mem (sub_mem (sub_mem (mul_mem hXR hvR) hvR) hgvR) hg2vR
  have htop : R = ⊤ := eq_top_iff.mpr fun x _ => by
    rw [← b.sum_repr x]; refine sum_mem fun S _ => zsmul_mem ?_ _
    rcases hall S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcent (a : SplitK0.{0} V) (hag : b h.g * a = a * b h.g) (hav : b v * a = a * b v)
      (y : SplitK0.{0} V) : y * a = a * y :=
    Subring.closure_induction (p := fun z _ => z * a = a * z)
      (fun _ hz => (Set.mem_insert_iff.mp hz).elim (· ▸ hag) fun h' =>
        (Set.mem_singleton_iff.mp h') ▸ hav)
      (by simp) (by simp) (fun _ _ _ _ hx hy => by rw [add_mul, mul_add, hx, hy])
      (fun _ _ hx => by rw [neg_mul, mul_neg, hx])
      (fun _ _ _ _ hx hy => by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc])
      (by change y ∈ R; rw [htop]; trivial)
  obtain ⟨n, hn_pos, hn_dual⟩ := h.dual_smul_eq_self_of_comm (fun x y =>
    hcent y (hcent (b h.g) rfl hcomm_gv y).symm (hcent (b v) hcomm_gv.symm rfl y).symm x) (b h.g)
  rw [map_nsmul, SplitK0.dual_simpleBasis, hg_dual] at hn_dual
  have hcoord := congr_arg (fun x => b.repr x h.g) hn_dual
  rw [map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply, b.repr_self, b.repr_self,
    single_eq_of_ne h.g_ne_g2, single_eq_same, smul_zero, nsmul_eq_mul, mul_one] at hcoord; omega

/-- The multiplicities of the simple constituents of `X ⊗ M` have squares summing to `3`
(in the paper: `Hom(X ⊗ M, X ⊗ M) = ℂ³`). -/
private lemma ostrik_XM_sq (h : OstrikCategoryInput V) {M : SC V} (hX_dual : h.X.dual = h.X)
    (hgM : k0b V h.g * k0b V M = k0b V M) (hg2M : k0b V h.g2 * k0b V M = k0b V M)
    (hXM_M : fc h.X M M = 0) : ∑ U : SC V, fc h.X M U ^ 2 = 3 := by
  set b := k0b V
  have hlhs : b.repr ((b h.X * b h.X) * b M) M = 3 := by
    rw [h.X_mul_X, add_mul, add_mul, add_mul, smul_mul_assoc, ← SplitK0.one_eq_simpleBasis,
      one_mul, hgM, hg2M, map_add, map_add, map_add, map_zsmul]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, b.repr_self, single_eq_same]
    rw [show b.repr (b h.X * b M) M = 0 by rw [repr_mul_basis, hXM_M]; rfl]; norm_num
  have hrhs : b.repr ((b h.X * b h.X) * b M) M = ∑ U, (fc h.X M U : ℤ) ^ 2 := by
    rw [mul_assoc, SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ h.X M, mul_sum,
      map_sum, show (∑ U : SC V, b.repr (b h.X * ((fc h.X M U : ℤ) • b U))) M =
        ∑ U : SC V, b.repr (b h.X * ((fc h.X M U : ℤ) • b U)) M from
        map_sum (AddMonoidHom.mk' (fun f : SC V →₀ ℤ => f M) fun _ _ => rfl) _ _]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, repr_mul_basis,
      (by simpa [hX_dual] using (fc_dl h.X M U).symm : fc h.X U M = fc h.X M U), sq]; rfl
  exact_mod_cast (by push_cast; exact hrhs.symm.trans hlhs : ((∑ U, fc h.X M U ^ 2 : ℕ) : ℤ) = 3)

/-- **Theorem A.5.1 (iii)**, conditional on `OstrikCategoryInput V`. Let `V` be a spherical
fusion category over `ℂ` with the properties in `OstrikCategoryInput` (these stand for the
unformalized existence of `𝒱`, including parts (i) and (ii) of the theorem). Then the simple
objects of degree `1` are exactly four distinct objects `M, V₁, V₂, V₃`, with `FP(M) = √3` and
`FP(V₁) = FP(V₂) = FP(V₃) = (√3 + √7)/2`. Moreover `M` is self-dual, `M M = 𝟙 + g + g²` and
`X M = V₁ + V₂ + V₃` in `K₀(V)`, as shown in the course of the paper's proof. -/
theorem OstrikCategoryInput.odd_simples (h : OstrikCategoryInput V) :
    ∃ (M V₁ V₂ V₃ : SimpleClasses V), let b := simpleBasis.{0} V
      h.deg M = 1 ∧ h.deg V₁ = 1 ∧ h.deg V₂ = 1 ∧ h.deg V₃ = 1 ∧
      M ≠ V₁ ∧ M ≠ V₂ ∧ M ≠ V₃ ∧ V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      (∀ S : SimpleClasses V, h.deg S = 1 → S = M ∨ S = V₁ ∨ S = V₂ ∨ S = V₃) ∧
      frobeniusPerronDim.{0} ℂ M.repr = √3 ∧ frobeniusPerronDim.{0} ℂ V₁.repr = (√3 + √7) / 2 ∧
      frobeniusPerronDim.{0} ℂ V₂.repr = (√3 + √7) / 2 ∧
      frobeniusPerronDim.{0} ℂ V₃.repr = (√3 + √7) / 2 ∧
      M.dual = M ∧ b M * b M = b (classOf (𝟙_ V)) + b h.g + b h.g2 ∧
      b h.X * b M = b V₁ + b V₂ + b V₃ := by
  classical
  obtain ⟨hfe, hfg, hfg2, hfX, -, -, hX_dual⟩ := ostrik_V0_dims h
  set e := k0e V; set b := k0b V; set d := (√3 + √7) / 2
  have : Simple h.mObj := simple_of_frobeniusPerronDim_lt_two
    (by rw [← frobeniusPerronDim_pos_iff ℂ, h.mObj_dim]; exact sqrt_three_pos)
    (by rw [h.mObj_dim]; nlinarith [sq_sqrt_three, sqrt_three_pos])
  set M : SC V := classOf h.mObj
  have hfM : fpDim M = √3 := by
    rw [fpDim, frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _), h.mObj_dim]
  have hM_deg : h.deg M = 1 := (zmod2_eq_zero_or_one _).elim (fun h0 => False.elim <| by
    have : fpDim M = 1 ∨ fpDim M = (3 + √21) / 2 := by
      rcases h.V0_complete M h0 with heq | heq | heq | heq
      exacts [Or.inl (by rw [heq]; exact hfe), Or.inl (by rw [heq]; exact hfg),
        Or.inl (by rw [heq]; exact hfg2), Or.inr (by rw [heq]; exact hfX)]
    rcases this with h1 | h1 <;> nlinarith
        [sq_sqrt_three, sqrt_three_pos, sq_sqrt_twentyOne, sqrt_twentyOne_pos]) id
  have hMdual_deg : h.deg M.dual = 1 := (by rw [h.deg_dual, hM_deg])
  obtain ⟨hMMd_dim, -⟩ := ostrik_sum_deg0_mul h hM_deg hMdual_deg
  rw [hfM, fpDim_dual, hfM] at hMMd_dim
  have hMMd_X : fc M M.dual h.X = 0 := by
    by_contra hne; have : (1 : ℝ) ≤ fc M M.dual h.X := (by exact_mod_cast Nat.pos_of_ne_zero hne)
    nlinarith [sq_sqrt_three, sq_sqrt_twentyOne, sqrt_twentyOne_pos, Nat.cast_nonneg (α := ℝ)
        (fc M M.dual h.g),
      Nat.cast_nonneg (α := ℝ) (fc M M.dual h.g2)]
  have hMMd_sum : fc M M.dual h.g + fc M M.dual h.g2 = 2 := by
    rw [fc_unit, SimpleClasses.dual_dual, hMMd_X] at hMMd_dim; simp only [ite_true] at hMMd_dim
    exact_mod_cast (by push_cast; nlinarith [sq_sqrt_three] :
      ((fc M M.dual h.g + fc M M.dual h.g2 : ℕ) : ℝ) = 2)
  have h_g_M : b h.g * b M = b M := by
    have hfix (u : SC V) (hfu : fpDim u = 1) (hp : 0 < fc u M M) : b u * b M = b M := by
      obtain ⟨z, hz, _, _⟩ := mul_invertible_left hfu (w := M)
      have := congr_arg (fun x => b.repr x M) hz
      rw [repr_mul_basis, b.repr_self, single_apply] at this
      split_ifs at this with heq <;> [exact heq ▸ hz; omega]
    rcases (by have := fc_dr M M h.g; have := fc_dr M M h.g2; omega :
        0 < fc h.g M M ∨ 0 < fc h.g2 M M) with h1 | h2
    · exact hfix h.g hfg h1
    · have hg2M := hfix h.g2 hfg2 h2; rw [← ostrik_g2_mul_g2 h, mul_assoc, hg2M, hg2M]
  have h_g2_M : b h.g2 * b M = b M := (by rw [← h.g_mul_g, mul_assoc, h_g_M, h_g_M])
  have hXM_M : fc h.X M M = 0 := (by rw [← fc_dr M M h.X]; exact hMMd_X)
  have hXM_sq := ostrik_XM_sq h hX_dual h_g_M h_g2_M hXM_M
  let S_XM : Finset (SC V) := univ.filter (fun U => 0 < fc h.X M U)
  have hXM_le1 (U : SC V) : fc h.X M U ≤ 1 := by
    have := single_le_sum (f := fun W => fc h.X M W ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ U)
    rw [hXM_sq] at this; nlinarith
  have hXM_card : S_XM.card = 3 := by
    simpa using (show ∑ U ∈ S_XM, 1 = 3 by
      rw [← hXM_sq, sum_filter]; refine sum_congr rfl fun U _ => ?_
      have := hXM_le1 U; split_ifs <;> nlinarith)
  obtain ⟨V₁, V₂, V₃, h12, h13, h23, hS_XM_eq⟩ := card_eq_three.mp hXM_card
  have hV_mem (U : SC V) (hU : U ∈ ({V₁, V₂, V₃} : Finset _)) :
      h.deg U = 1 ∧ U ≠ M ∧ fc h.X M U = 1 := by
    have hp : 0 < fc h.X M U := (mem_filter.mp (hS_XM_eq ▸ hU : U ∈ S_XM)).right
    have hdU := h.deg_mul h.X M U hp; rw [h.X_deg, hM_deg, zero_add] at hdU
    exact ⟨hdU, fun heq => by rw [heq, hXM_M] at hp; omega, by have := hXM_le1 U; omega⟩
  have hV1 := hV_mem V₁ (by simp); have hV2 := hV_mem V₂ (by simp); have hV3 := hV_mem V₃ (by simp)
  let V1_set := univ.filter (fun S : SC V => h.deg S = 1); let R1 := V1_set.erase M
  have hR1_sum : ∑ S ∈ R1, fpDim S ^ 2 = (15 + 3 * √21) / 2 := by
    have hsp := Finset.add_sum_erase V1_set (fun S => fpDim S ^ 2)
      (mem_filter.mpr ⟨mem_univ M, hM_deg⟩)
    rw [hfM, sq_sqrt_three, ostrik_V1_dim_eq_V0 h M hM_deg, ostrik_V0_filter h, finset_sum_four
      h.g_ne_unit.symm h.g2_ne_unit.symm h.X_ne_unit.symm h.g_ne_g2 h.g_ne_X h.g2_ne_X,
      hfe, hfg, hfg2, hfX] at hsp; nlinarith [sq_sqrt_twentyOne]
  have hsub3 : ({V₁, V₂, V₃} : Finset (SC V)) ⊆ R1 := fun U hU => mem_erase.mpr
    ⟨(hV_mem U hU).right.left, mem_filter.mpr ⟨mem_univ U, (hV_mem U hU).left⟩⟩
  have hR1_ge3 : 3 ≤ R1.card := finset_card_three h12 h13 h23 ▸ card_le_card hsub3
  let S1_mult : Multiset ℂ := R1.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))
  have hS1_case3 : S1_mult = {(5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2} := by
    have hdec : S1_mult = _ ∨ S1_mult = _ ∨ S1_mult = _ := ostrik_decom_of_finset R1 hR1_sum
    have hcs : S1_mult.card = R1.card := by simp [S1_mult]
    rcases hdec with h1 | h2 | h3
    · have := congr_arg Multiset.card h1; rw [hcs, Multiset.card_singleton] at this; omega
    · have := congr_arg Multiset.card h2; rw [hcs, Multiset.card_pair] at this; omega
    · exact h3
  have hR1_eq : R1 = {V₁, V₂, V₃} := (Finset.eq_of_subset_of_card_le hsub3 (by
    have : R1.card = 3 := (by simpa [S1_mult] using congr_arg Multiset.card hS1_case3)
    rw [finset_card_three h12 h13 h23]; omega)).symm
  have hV_dim (U : SC V) (hU : U ∈ ({V₁, V₂, V₃} : Finset _)) : fpDim U = d :=
    fpDim_eq_ostrik_of_sq_C U <| by
      have hUm : ((fpDim U ^ 2 : ℝ) : ℂ) ∈ S1_mult := mem_map.mpr ⟨U, hR1_eq ▸ hU, rfl⟩
      rw [hS1_case3] at hUm
      exact (mem_cons.mp hUm).elim id fun h' => (mem_cons.mp h').elim id Multiset.mem_singleton.mp
  have hmemV3 (S : SC V) (hS1 : h.deg S = 1) (hSM : S ≠ M) : S = V₁ ∨ S = V₂ ∨ S = V₃ := by
    have hSR : S ∈ R1 := mem_erase.mpr ⟨hSM, mem_filter.mpr ⟨mem_univ _, hS1⟩⟩
    simpa only [hR1_eq, mem_insert, Finset.mem_singleton] using hSR
  have hM_dual : M.dual = M := by
    by_contra hne; rcases hmemV3 M.dual hMdual_deg hne with h1 | h1 | h1 <;>
      · have := hV_dim M.dual (by simp [h1]); rw [fpDim_dual, hfM] at this
        simp only [d] at this; nlinarith
            [sq_sqrt_three, sq_sqrt_seven, sqrt_three_pos, sqrt_seven_pos]
  have hMM_eq : b M * b M = b e + b h.g + b h.g2 := by
    have hMu {u : SC V} (hu : b u * b M = b M) : fc M M u = 1 := by
      rw [← hM_dual, fc_dr, hM_dual]; exact fusionCoeff_of_mul_basis hu
    rw [ostrik_mul_deg1_eq h hM_deg hM_deg, show fc M M (k0e V) = 1 by rw [fc_unit, hM_dual]; simp,
      hMu h_g_M, hMu h_g2_M, show fc M M h.X = 0 by simpa [hM_dual] using hMMd_X]
    simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]; rfl
  have hXM_eq : b h.X * b M = b V₁ + b V₂ + b V₃ := by
    rw [basis_mul_eq_sum_of_supp h.X M {V₁, V₂, V₃} (fun U hU => by
      by_contra hne; exact hU (hS_XM_eq ▸ mem_filter.mpr ⟨mem_univ U, Nat.pos_of_ne_zero hne⟩)),
      finset_sum_three h12 h13 h23, hV1.right.right, hV2.right.right, hV3.right.right]
    simp only [Nat.cast_one, one_smul]; rfl
  exact ⟨M, V₁, V₂, V₃, hM_deg, hV1.left, hV2.left, hV3.left, hV1.right.left.symm,
    hV2.right.left.symm, hV3.right.left.symm, h12, h13, h23,
    fun S hS1 => if hSM : S = M then Or.inl hSM else Or.inr (hmemV3 S hS1 hSM),
    hfM, hV_dim V₁ (by simp), hV_dim V₂ (by simp), hV_dim V₃ (by simp), hM_dual, hMM_eq, hXM_eq⟩

/-- The products `M v`, `v M`, `M X`, `X v`, `v X` in `K₀(V)`, by comparing dimensions. -/
private lemma ostrik_fusion_V1_products (h : OstrikCategoryInput V) {M v gv g2v : SC V}
    (hMd : h.deg M = 1) (hvd : h.deg v = 1) (hgvd : h.deg gv = 1) (hg2vd : h.deg g2v = 1)
    (hfM : fpDim M = √3) (hfv : fpDim v = (√3 + √7) / 2) (hfgv : fpDim gv = (√3 + √7) / 2)
    (hfg2v : fpDim g2v = (√3 + √7) / 2) (hM_dual : M.dual = M) (hv_dual : v.dual = v)
    (hMM : k0b V M * k0b V M = k0b V (k0e V) + k0b V h.g + k0b V h.g2)
    (hV1 : ∀ S : SC V, h.deg S = 1 → S = M ∨ S = v ∨ S = gv ∨ S = g2v)
    (hvM : v ≠ M) (hgvM : gv ≠ M) (hg2vM : g2v ≠ M) (hgvv : gv ≠ v) (hg2vv : g2v ≠ v)
    (hgvg2v : gv ≠ g2v) : let b := k0b V
    b M * b v = b h.X ∧ b v * b M = b h.X ∧ b M * b h.X = b v + b gv + b g2v ∧
    b h.X * b v = b M + b v + b gv + b g2v ∧ b v * b h.X = b M + b v + b gv + b g2v := by
  classical
  set b := k0b V; set d := (√3 + √7) / 2
  have hd_sq : d * d = ((2 * 1 + 3 : ℕ) + √21) / 2 :=
    (by simp only [d]; push_cast; nlinarith
        [sqrt_three_mul_sqrt_seven, sq_sqrt_three, sq_sqrt_seven])
  have hprod_X (A B : SC V) (hAd : h.deg A = 1) (hBd : h.deg B = 1)
      (hAB : fpDim A * fpDim B = √3 * d) : b A * b B = b h.X := by
    obtain ⟨hNX, hsum0⟩ := ostrik_deg0_coeffs_of_prod h (m := 0) hAd hBd
      (by rw [hAB]; simp only [d]; push_cast; nlinarith [sqrt_three_mul_sqrt_seven, sq_sqrt_three])
    rw [ostrik_mul_deg1_eq h hAd hBd, show fc A B (k0e V) = 0 by omega, -- from hsum0
      show fc A B h.g = 0 by omega, show fc A B h.g2 = 0 by omega, hNX]
    simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_one, one_smul]; rfl
  have hMU (U : SC V) (hUd : h.deg U = 1) (hUf : fpDim U = d) :
      b M * b U = b h.X ∧ b U * b M = b h.X :=
    ⟨hprod_X M U hMd hUd (by rw [hfM, hUf]), hprod_X U M hUd hMd (by rw [hfM, hUf, mul_comm])⟩
  have hV1_1 (A B : SC V) (hd : h.deg A + h.deg B = 1) (cM : ℕ) (hM : fc A B M = cM)
      (hU : ∀ U, h.deg U = 1 → fpDim U = d → fc A B U = 1) :
      b A * b B = (cM : ℤ) • b M + b v + b gv + b g2v := by
    rw [basis_mul_eq_sum_of_supp A B {M, v, gv, g2v} (fun U hU' => by
      by_contra hne; rcases hV1 U ((h.deg_mul A B U (Nat.pos_of_ne_zero hne)).trans hd) with
        rfl | rfl | rfl | rfl <;> exact hU' (by simp)),
      finset_sum_four hvM.symm hgvM.symm hg2vM.symm hgvv.symm hg2vv.symm hgvg2v,
      hM, hU v hvd hfv, hU gv hgvd hfgv, hU g2v hg2vd hfg2v]
    simp only [Nat.cast_one, one_smul]; rfl
  have hNM : fc M h.X M = 0 := by
    rw [show fc M h.X M = fc M M h.X by simpa [hM_dual] using fc_dl M h.X M]
    have hX := congr_arg (fun x => b.repr x h.X) hMM; rw [repr_mul_basis] at hX
    simp only [map_add, Finsupp.add_apply, b.repr_self, single_eq_of_ne h.X_ne_unit,
      single_eq_of_ne h.g_ne_X.symm, single_eq_of_ne h.g2_ne_X.symm, add_zero] at hX
    exact_mod_cast hX
  refine ⟨(hMU v hvd hfv).left, (hMU v hvd hfv).right, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_smul, zero_add] using
      hV1_1 M h.X (by rw [hMd, h.X_deg, add_zero]) 0 hNM fun U hUd hUf => by
        rw [show fc M h.X U = fc M U h.X by simpa [hM_dual] using fc_dl M h.X U]
        exact fusionCoeff_of_mul_basis (hMU U hUd hUf).left
  · simpa only [Nat.cast_one, one_smul] using hV1_1 h.X v (by rw [h.X_deg, hvd, zero_add]) 1
      (by rw [← fc_dr M v h.X, hv_dual]; exact fusionCoeff_of_mul_basis (hMU v hvd hfv).left)
      fun U hUd hUf => by
        rw [← fc_dr U v h.X, hv_dual]
        exact (ostrik_deg0_coeffs_of_prod h (m := 1) hUd hvd (by rw [hUf, hfv, hd_sq])).left
  · simpa only [Nat.cast_one, one_smul] using hV1_1 v h.X (by rw [hvd, h.X_deg, add_zero]) 1
      (by rw [show fc v h.X M = fc v M h.X by simpa [hv_dual] using fc_dl v h.X M]
          exact fusionCoeff_of_mul_basis (hMU v hvd hfv).right) fun U hUd hUf => by
        rw [show fc v h.X U = fc v U h.X by simpa [hv_dual] using fc_dl v h.X U]
        exact (ostrik_deg0_coeffs_of_prod h (m := 1) hvd hUd (by rw [hfv, hUf, hd_sq])).left

/-- **Proposition A.6.1**, conditional on `OstrikCategoryInput V`. Let `V` be a spherical fusion
category over `ℂ` with the properties in `OstrikCategoryInput`. Then `V` has exactly eight simple
objects `𝟙, g, g², X, M, v, gv, g²v`, where `v` is self-dual of dimension `(√3 + √7)/2`,
`gv = g ⊗ v` and `g²v = g² ⊗ v`, and in `K₀(V)`

* `v g = g²v`,
* `X M = M X = v + gv + g²v`,
* `X v = v X = M + v + gv + g²v`,
* `M M = 𝟙 + g + g²`, `M v = v M = X`, `v v = 𝟙 + X`.

These are the fusion rules displayed in the paper (where `v` is called `𝐕`); with
Proposition A.4.1 they determine all products. In particular `K₀(V)` is not commutative. -/
theorem OstrikCategoryInput.fusion_rules (h : OstrikCategoryInput V) :
    ∃ (M v gv g2v : SimpleClasses V), let e := classOf (𝟙_ V); let b := simpleBasis.{0} V
      (∀ S : SimpleClasses V,
        S = e ∨ S = h.g ∨ S = h.g2 ∨ S = h.X ∨ S = M ∨ S = v ∨ S = gv ∨ S = g2v) ∧
      Fintype.card (SimpleClasses V) = 8 ∧ v.dual = v ∧
      frobeniusPerronDim.{0} ℂ v.repr = (√3 + √7) / 2 ∧
      b h.g * b v = b gv ∧ b h.g2 * b v = b g2v ∧ b v * b h.g = b g2v ∧
      b h.X * b M = b v + b gv + b g2v ∧ b M * b h.X = b v + b gv + b g2v ∧
      b h.X * b v = b M + b v + b gv + b g2v ∧ b v * b h.X = b M + b v + b gv + b g2v ∧
      b M * b M = b e + b h.g + b h.g2 ∧ b M * b v = b h.X ∧ b v * b M = b h.X ∧
      b v * b v = b e + b h.X := by
  classical
  obtain ⟨-, hfg, hfg2, -, hg_dual, -, -⟩ := ostrik_V0_dims h
  obtain ⟨M, V₁, V₂, V₃, hM_deg, hV1_deg, hV2_deg, hV3_deg, hMV1, hMV2, hMV3, h12, h13, h23,
    hV1_orig, hfM, hfV1, hfV2, hfV3, hM_dual, hMM_eq, hXM_eq⟩ :=
    OstrikCategoryInput.odd_simples h -- fold fpDim
  change fpDim M = √3 at hfM; set e := k0e V; set b := k0b V; set d := (√3 + √7) / 2
  have hmemV3 (S : SC V) (hS1 : h.deg S = 1) (hSM : S ≠ M) : S = V₁ ∨ S = V₂ ∨ S = V₃ :=
    (hV1_orig S hS1).resolve_left hSM
  have hd_ne_M : d ≠ √3 :=
      (by simp only [d]; nlinarith [sq_sqrt_three, sq_sqrt_seven, sqrt_three_pos, sqrt_seven_pos])
  obtain ⟨v, hv_mem, hv_dual⟩ := ostrik_exists_fixed_of_involution h12 h13 h23
    SimpleClasses.dual SimpleClasses.dual_dual fun U hU => hmemV3 U.dual
      (by rw [h.deg_dual]; rcases hU with rfl | rfl | rfl; exacts [hV1_deg, hV2_deg, hV3_deg])
      (fun heq => by
        have h1 := congr_arg SimpleClasses.dual heq; rw [SimpleClasses.dual_dual, hM_dual] at h1
        rcases hU with rfl | rfl | rfl; exacts [hMV1 h1.symm, hMV2 h1.symm, hMV3 h1.symm])
  have hv_deg : h.deg v = 1 := (by rcases hv_mem with rfl | rfl | rfl <;> assumption)
  have hfv : fpDim v = d := (by rcases hv_mem with rfl | rfl | rfl <;> assumption)
  have hvv : b v * b v = b e + b h.X := by
    obtain ⟨hNX, hsum1⟩ := ostrik_deg0_coeffs_of_prod h (m := 1) hv_deg hv_deg
      (by rw [hfv]; simp only [d]; push_cast; nlinarith
          [sqrt_three_mul_sqrt_seven, sq_sqrt_three, sq_sqrt_seven])
    have hve : fc v v (k0e V) = 1 := (by rw [fc_unit, hv_dual]; simp)
    rw [ostrik_mul_deg1_eq h hv_deg hv_deg, hve, show fc v v h.g = 0 by omega, -- from hsum1
      show fc v v h.g2 = 0 by omega, hNX]
    simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]; rfl
  obtain ⟨gv, h_g_v, hgv_pos, hfgv⟩ := mul_invertible_left hfg (w := v)
  obtain ⟨g2v, h_g2_v, hg2v_pos, hfg2v⟩ := mul_invertible_left hfg2 (w := v)
  have hdeg1 {u w : SC V} (hu : h.deg u = 0) (hp : 0 < fc u v w) : h.deg w = 1 := by
    have := h.deg_mul u v w hp; rwa [hu, hv_deg, zero_add] at this
  have hgv_deg := hdeg1 h.g_deg hgv_pos; have hg2v_deg := hdeg1 h.g2_deg hg2v_pos
  rw [hfv] at hfgv hfg2v
  have hvv_g0 (u : SC V) (hue : u ≠ e) (huX : u ≠ h.X) : fc v v u = 0 := by
    have := congr_arg (fun x => b.repr x u) hvv; rw [repr_mul_basis] at this
    simp only [map_add, Finsupp.add_apply, b.repr_self, single_eq_of_ne hue,
      single_eq_of_ne huX, add_zero] at this; exact_mod_cast this
  have hne_v (u w : SC V) (hue : u ≠ e) (huX : u ≠ h.X) (hp : 0 < fc u v w) : w ≠ v := fun heq => by
    have := fc_dr v v u; rw [hv_dual] at this; have := hvv_g0 u hue huX; rw [heq] at hp; omega
  have hgvv := hne_v h.g gv h.g_ne_unit h.g_ne_X hgv_pos
  have hg2vv := hne_v h.g2 g2v h.g2_ne_unit h.g2_ne_X hg2v_pos
  have hgvg2v : gv ≠ g2v := fun heq => by
    have h1 : b h.g2 * (b h.g * b v) = b h.g2 * (b h.g2 * b v) := (by rw [h_g_v, h_g2_v, heq])
    rw [← mul_assoc, ← mul_assoc, ostrik_g2_mul_g h, ostrik_g2_mul_g2 h,
      ← SplitK0.one_eq_simpleBasis, one_mul, h_g_v] at h1; exact hgvv (b.injective h1.symm)
  have hne_M (U : SC V) (hU : fpDim U = d) : U ≠ M := fun heq => hd_ne_M (by rw [← hU, heq, hfM])
  have hvM := hne_M v hfv; have hgvM := hne_M gv hfgv; have hg2vM := hne_M g2v hfg2v
  have hV3_eq : ({v, gv, g2v} : Finset (SC V)) = {V₁, V₂, V₃} :=
    Finset.eq_of_subset_of_card_le (fun U hU => by
      simp only [mem_insert, Finset.mem_singleton] at hU ⊢; rcases hU with hU | hU | hU
      exacts [hU ▸ hv_mem, hU ▸ hmemV3 gv hgv_deg hgvM, hU ▸ hmemV3 g2v hg2v_deg hg2vM])
      (by rw [finset_card_three h12 h13 h23, finset_card_three hgvv.symm hg2vv.symm hgvg2v])
  have hV1_in (S : SC V) (hS1 : h.deg S = 1) : S = M ∨ S = v ∨ S = gv ∨ S = g2v :=
    if hSM : S = M then Or.inl hSM else Or.inr <| by
      simpa only [← hV3_eq, mem_insert, Finset.mem_singleton] using
        (by simpa using hmemV3 S hS1 hSM : S ∈ ({V₁, V₂, V₃} : Finset _))
  have hall8 (S : SC V) :
      S = e ∨ S = h.g ∨ S = h.g2 ∨ S = h.X ∨ S = M ∨ S = v ∨ S = gv ∨ S = g2v :=
    (zmod2_eq_zero_or_one (h.deg S)).elim
      (fun h0 => by rcases h.V0_complete S h0 with rfl | rfl | rfl | rfl <;> simp [e, k0e])
      (fun h1 => by rcases hV1_in S h1 with rfl | rfl | rfl | rfl <;> simp)
  have hcard8 : Fintype.card (SC V) = 8 := by
    have hdisj : Disjoint ({e, h.g, h.g2, h.X} : Finset _) ({M, v, gv, g2v} : Finset _) :=
      Finset.disjoint_left.mpr fun S hS hT => by
        simp only [mem_insert, Finset.mem_singleton] at hS hT
        have h0 : h.deg S = 0 := by
          rcases hS with rfl | rfl | rfl | rfl; exacts [h.deg_unit, h.g_deg, h.g2_deg, h.X_deg]
        have h1 : h.deg S = 1 := (by rcases hT with rfl | rfl | rfl | rfl <;> assumption)
        rw [h1] at h0; exact absurd h0 (by decide)
    rw [← Finset.card_univ, show (univ : Finset (SC V)) = {e, h.g, h.g2, h.X} ∪ {M, v, gv, g2v} by
      ext S; simp only [mem_univ, Finset.mem_union, mem_insert, Finset.mem_singleton, true_iff]
      rcases hall8 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      card_union_of_disjoint hdisj, finset_card_four h.g_ne_unit.symm h.g2_ne_unit.symm
      h.X_ne_unit.symm h.g_ne_g2 h.g_ne_X h.g2_ne_X,
      finset_card_four hvM.symm hgvM.symm hg2vM.symm hgvv.symm hg2vv.symm hgvg2v]
  have hXM_v : b h.X * b M = b v + b gv + b g2v := by
    rw [hXM_eq, ← finset_sum_three h12 h13 h23, ← hV3_eq,
      finset_sum_three hgvv.symm hg2vv.symm hgvg2v]
  obtain ⟨hMv, hvM, hMX_v, hXv, hvX⟩ := ostrik_fusion_V1_products h hM_deg hv_deg hgv_deg hg2v_deg
    hfM hfv hfgv hfg2v hM_dual hv_dual hMM_eq hV1_in hvM hgvM hg2vM hgvv hg2vv hgvg2v
  obtain ⟨w, h_v_g, hvg_pos, hfw⟩ := mul_invertible_right hfg (w := v)
  have hw_eq_g2v : w = g2v := by
    rcases hV1_in w (by
      have := h.deg_mul v h.g w hvg_pos; rwa [hv_deg, h.g_deg, add_zero] at this) with p | p | p | p
    exacts [absurd (by rw [← hfv, ← hfw, p, hfM]) hd_ne_M,
      by have := fc_dl v v h.g; rw [hv_dual] at this
         have := hvv_g0 h.g h.g_ne_unit h.g_ne_X; rw [p] at hvg_pos; omega,
      by rw [p] at h_v_g; exact (ostrik_comm_K0_absurd h hall8 hg_dual h_g_v h_g2_v hvv hXv
        (h_v_g.trans h_g_v.symm)).elim, p]
  rw [hw_eq_g2v] at h_v_g
  exact ⟨M, v, gv, g2v, hall8, hcard8, hv_dual, hfv, h_g_v, h_g2_v, h_v_g, hXM_v, hMX_v, hXv, hvX,
    hMM_eq, hMv, hvM, hvv⟩

end OstrikTheory

/-! ### The fusion ring of Proposition A.6.1

The fusion rules of Proposition A.6.1 define a ring structure on `ℤ⁸`, constructed here
explicitly. This shows that the rules are consistent (the multiplication is associative and
admits a positive character with the stated dimensions). The ring is not shown to be the
Grothendieck ring of a fusion category, and it does not give an instance of
`OstrikCategoryInput`. -/

/-- The structure constants `N_{i,j}^k` of the fusion rules of Proposition A.6.1, with basis
indexed by `Fin 8` in the order `0 = 𝟙, 1 = g, 2 = g², 3 = X, 4 = M, 5 = V, 6 = gV, 7 = g²V`:
`ostrikMult i j k` is the multiplicity of the `k`-th basis element in the product of the `i`-th
and the `j`-th. -/
@[expose] def ostrikMult (i j k : Fin 8) : ℕ := match i.val, j.val with
  | 0, b => if k.val = b then 1 else 0 | a, 0 => if k.val = a then 1 else 0
  | 1, 1 => if k.val = 2 then 1 else 0 | 1, 2 | 2, 1 => if k.val = 0 then 1 else 0
  | 2, 2 => if k.val = 1 then 1 else 0
  | 1, 3 | 2, 3 | 3, 1 | 3, 2 => if k.val = 3 then 1 else 0
  | 1, 4 | 2, 4 | 4, 1 | 4, 2 => if k.val = 4 then 1 else 0
  | 1, 5 | 5, 2 => if k.val = 6 then 1 else 0 | 1, 6 | 6, 2 => if k.val = 7 then 1 else 0
  | 1, 7 | 7, 2 => if k.val = 5 then 1 else 0 | 2, 5 | 5, 1 => if k.val = 7 then 1 else 0
  | 2, 6 | 6, 1 => if k.val = 5 then 1 else 0 | 2, 7 | 7, 1 => if k.val = 6 then 1 else 0
  | 3, 3 => if k.val ≤ 2 then 1 else if k.val = 3 then 3 else 0
  | 4, 4 => if k.val ≤ 2 then 1 else 0 | 3, 4 | 4, 3 => if 5 ≤ k.val then 1 else 0
  | 4, 5 | 4, 6 | 4, 7 | 5, 4 | 6, 4 | 7, 4 => if k.val = 3 then 1 else 0
  | 3, 5 | 3, 6 | 3, 7 | 5, 3 | 6, 3 | 7, 3 => if 4 ≤ k.val then 1 else 0
  | 5, 5 | 6, 6 | 7, 7 => if k.val = 0 ∨ k.val = 3 then 1 else 0
  | 5, 6 | 6, 7 | 7, 5 => if k.val = 2 ∨ k.val = 3 then 1 else 0
  | 5, 7 | 6, 5 | 7, 6 => if k.val = 1 ∨ k.val = 3 then 1 else 0 | _, _ => 0

private lemma ostrikMult_assoc (i j k m : Fin 8) : ∑ a, ostrikMult i j a * ostrikMult a k m =
    ∑ b, ostrikMult i b m * ostrikMult j k b := by revert i j k m; decide

private lemma ostrikMult_zero : (∀ j k : Fin 8, ostrikMult 0 j k = if k = j then 1 else 0) ∧
    (∀ i k : Fin 8, ostrikMult i 0 k = if k = i then 1 else 0) := by decide

private lemma fin8_sum_rot {R : Type*} [AddCommMonoid R] (f : Fin 8 → Fin 8 → Fin 8 → R) :
    ∑ k, ∑ i, ∑ j, f i j k = ∑ i, ∑ j, ∑ k, f i j k :=
  Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The free abelian group `ℤ⁸` with the multiplication whose structure constants are
`ostrikMult`, that is, the fusion rules of Proposition A.6.1. It is a non-commutative ring
(`OstrikVRing.noncommutative`). It is not shown to be the Grothendieck ring of a fusion
category. -/
@[ext] structure OstrikVRing where
  /-- The coordinates with respect to the basis `𝟙, g, g², X, M, V, gV, g²V`. -/
  coeff : Fin 8 → ℤ

namespace OstrikVRing

/-- The `i`-th basis element of `OstrikVRing`. -/
@[expose] def basis (i : Fin 8) : OstrikVRing := ⟨fun k => if k = i then 1 else 0⟩

instance : Zero OstrikVRing := ⟨⟨fun _ => 0⟩⟩

instance : One OstrikVRing := ⟨basis 0⟩

instance : Add OstrikVRing := ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩

instance : Neg OstrikVRing := ⟨fun x => ⟨fun k => -x.coeff k⟩⟩

instance : Sub OstrikVRing := ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩

instance : Mul OstrikVRing :=
  ⟨fun x y => ⟨fun k => ∑ i, ∑ j, x.coeff i * y.coeff j * (ostrikMult i j k : ℤ)⟩⟩

private lemma zero_coeff (k : Fin 8) : (0 : OstrikVRing).coeff k = 0 := rfl

private lemma one_coeff (k : Fin 8) : (1 : OstrikVRing).coeff k = if k = 0 then 1 else 0 := rfl

private lemma add_coeff (x y : OstrikVRing) (k) : (x + y).coeff k = x.coeff k + y.coeff k := rfl

private lemma mul_coeff (x y : OstrikVRing) (k : Fin 8) :
    (x * y).coeff k = ∑ i, ∑ j, x.coeff i * y.coeff j * (ostrikMult i j k : ℤ) := rfl

instance : Ring OstrikVRing where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _); add_comm _ _ := (by ext; exact add_comm _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  neg_add_cancel a := (by ext k; exact neg_add_cancel _)
  sub_eq_add_neg a b := (by ext k; exact sub_eq_add_neg _ _)
  zero_mul a := (by ext k; simp [mul_coeff, zero_coeff])
  mul_zero a := (by ext k; simp [mul_coeff, zero_coeff])
  one_mul a := (by ext k; simp [mul_coeff, one_coeff, ostrikMult_zero.left])
  mul_one a := (by ext k; simp [mul_coeff, one_coeff, ostrikMult_zero.right])
  left_distrib a b c := by
    ext k; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  right_distrib a b c := by
    ext k; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  mul_assoc a b c := by
    ext m; simp only [mul_coeff]
    trans ∑ i, ∑ j, ∑ k, a.coeff i * b.coeff j * c.coeff k *
        ((∑ x, ostrikMult i j x * ostrikMult x k m : ℕ) : ℤ)
    · simp_rw [sum_mul, Nat.cast_sum, Nat.cast_mul, mul_sum]; rw [fin8_sum_rot]
      refine (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm).trans <|
        (fin8_sum_rot _).trans <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp_rw [ostrikMult_assoc _ _ _ m, mul_sum, sum_mul, Nat.cast_sum, Nat.cast_mul, mul_sum]
      exact (sum_congr rfl fun _ _ => (fin8_sum_rot _).trans <| sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring).symm

/-- `OstrikVRing` is not commutative: `V * g = g²V` while `g * V = gV`. -/
theorem noncommutative : basis 5 * basis 1 ≠ basis 1 * basis 5 := fun h => by
  have h7 := congr_arg (fun x : OstrikVRing => x.coeff 7) h; revert h7; decide

/-- The dimensions assigned to the basis elements of `OstrikVRing`: `1` for `𝟙, g, g²`,
`(3 + √21)/2` for `X`, `√3` for `M` and `(√3 + √7)/2` for `V, gV, g²V`. -/
noncomputable def fpVal (i : Fin 8) : ℝ :=
  match i.val with | 0 | 1 | 2 => 1 | 3 => (3 + √21) / 2 | 4 => √3 | _ => (√3 + √7) / 2

/-- The basis elements grouped by dimension. -/
private def dimClass (i : Fin 8) : Fin 4 :=
  match i.val with | 0 | 1 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 3

private lemma ostrikMult_class_sum (i j : Fin 8) :
    (ostrikMult i j 0 + ostrikMult i j 1 + ostrikMult i j 2, ostrikMult i j 3,
      ostrikMult i j 4, ostrikMult i j 5 + ostrikMult i j 6 + ostrikMult i j 7) =
    match (dimClass i).val, (dimClass j).val with
    | 0, 0 => (1, 0, 0, 0) | 0, 1 | 1, 0 => (0, 1, 0, 0) | 0, 2 | 2, 0 => (0, 0, 1, 0)
    | 0, 3 | 3, 0 => (0, 0, 0, 1) | 1, 1 => (3, 3, 0, 0) | 1, 2 | 2, 1 => (0, 0, 0, 3)
    | 1, 3 | 3, 1 => (0, 0, 1, 3) | 2, 2 => (3, 0, 0, 0) | 2, 3 | 3, 2 => (0, 1, 0, 0)
    | 3, 3 => (1, 1, 0, 0) | _, _ => (0, 0, 0, 0) := by revert i j; decide

private lemma fpVal_mul (i j : Fin 8) :
    fpVal i * fpVal j = ∑ k : Fin 8, (ostrikMult i j k : ℝ) * fpVal k := by
  have hfp (x : Fin 8) : fpVal x = match (dimClass x).val with
      | 0 => 1 | 1 => (3 + √21) / 2 | 2 => √3 | _ => (√3 + √7) / 2 := (by fin_cases x <;> rfl)
  have hc := ostrikMult_class_sum i j
  have hc1 := congr_arg Prod.fst hc; have hc2 := congr_arg (fun p => p.snd.fst) hc
  have hc3 := congr_arg (fun p => p.snd.snd.fst) hc
  have hc4 := congr_arg (fun p => p.snd.snd.snd) hc; dsimp only at hc1 hc2 hc3 hc4
  rw [hfp i, hfp j, show ∑ k : Fin 8, (ostrikMult i j k : ℝ) * fpVal k =
      ((ostrikMult i j 0 + ostrikMult i j 1 + ostrikMult i j 2 : ℕ) : ℝ) * 1 +
      (ostrikMult i j 3 : ℝ) * ((3 + √21) / 2) + (ostrikMult i j 4 : ℝ) * √3 +
      ((ostrikMult i j 5 + ostrikMult i j 6 + ostrikMult i j 7 : ℕ) : ℝ) * ((√3 + √7) / 2) by
    rw [Fin.sum_univ_eight]; simp only [fpVal, Fin.val_zero, Fin.val_one,
      show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl]; push_cast; ring, hc1, hc2, hc3, hc4]
  clear hc hc1 hc2 hc3 hc4 hfp; generalize dimClass i = a; generalize dimClass j = b
  fin_cases a <;> fin_cases b <;> norm_num <;>
    (rw [← sqrt_three_mul_sqrt_seven]; ring_nf; simp only [sq_sqrt_three, sq_sqrt_seven]; ring)

/-- The ring homomorphism `OstrikVRing →+* ℝ` sending each basis element to its dimension
`fpVal`. That it is multiplicative says that the dimensions of Proposition A.6.1 are compatible
with its fusion rules. -/
noncomputable def fpChar : OstrikVRing →+* ℝ where
  toFun x := ∑ i : Fin 8, (x.coeff i : ℝ) * fpVal i
  map_one' := (by simp [one_coeff, fpVal])
  map_zero' := (by simp [zero_coeff])
  map_add' x y := (by simp only [add_coeff, Int.cast_add, add_mul, Finset.sum_add_distrib])
  map_mul' x y := by
    simp only [mul_coeff, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; simp_rw [sum_mul, mul_sum]
    rw [fin8_sum_rot]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc]; rw [← mul_sum, ← mul_sum, ← fpVal_mul]; ring

/-- The character `fpChar` of `OstrikVRing` sends the basis element `V = basis 5` to
`(√3 + √7)/2`. -/
theorem fpChar_V : fpChar (basis 5) = (√3 + √7) / 2 := (by simp [fpChar, basis, fpVal])

/-- `fpChar` is nonnegative on every basis element. -/
theorem fpChar_basis_nonneg (i : Fin 8) : 0 ≤ fpChar (basis i) := by
  have : fpChar (basis i) = fpVal i := (by simp [fpChar, basis])
  rw [this]; fin_cases i <;> simp only [fpVal] <;> positivity

end OstrikVRing

end Papers.arxiv_1004_0665
