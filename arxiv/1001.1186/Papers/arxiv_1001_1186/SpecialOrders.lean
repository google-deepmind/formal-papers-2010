module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoying Wang, Shugong Zhang, Tian Dong, "A
   Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm", arXiv:1001.1186v1,
   https://arxiv.org/abs/1001.1186. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_1186.NewtonPoly
public import Papers.arxiv_1001_1186.CartesianSets

/-!
# Special Monomial Orders (`lex` / `inlex`) and Cartesian Lower-Set Uniqueness

Formalizes Sections 3–4 inside `namespace Papers.«arxiv-1001.1186»` from Wang, Zhang, and Dong,
*"A Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm"* (`arXiv:1001.1186v1`),
under standard Lean axioms:

1. Ordered sequences & Newton bases (`monomialOrderFinsetEquiv`, `rowLowerSetSeqEquiv`,
   `colLowerSetSeqEquiv`, `HorizontalIndexing.{newtonSeq,pointSeqEquiv}`,
   `VerticalIndexing.{newtonSeq,pointSeqEquiv}`).
2. Theorem 6 (`\label{minbasis}`: regularity, degree reduction, escaliers) and `ℚ²` DRINB
   counterexample witnesses (`WZD2009.tex` lines 525, 529:
   `not_isDegreeReducingNewtonBasis_*_witness`).
3. Theorem `\label{lowerset}`, Corollary `\label{3lower}`, Lemma `\label{subcon}`, and Remark.
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial MonomialOrder
open scoped MonomialOrder

private lemma ext_point_fin_two {F : Type*} {p q : Fin 2 → F} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

/-! ### 1. Sorted exponent sequences and Newton basis sequences -/

/-- Order-preserving enumeration `Fin k ≃ s` of `s : Finset (Fin 2 →₀ ℕ)` in `m`-increasing
order. -/
noncomputable def monomialOrderFinsetEquiv (m : MonomialOrder (Fin 2))
    (s : Finset (Fin 2 →₀ ℕ)) {k : ℕ} (hk : s.card = k) : Fin k ≃ s :=
  ((s.map m.toSyn.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hk])).toEquiv.trans
    { toFun := fun x ↦ ⟨m.toSyn.symm x.1, by
        rcases Finset.mem_map.1 x.2 with ⟨α, hα, heq⟩
        exact (by rw [← heq]; exact m.toSyn.symm_apply_apply α : m.toSyn.symm x.1 = α) ▸ hα⟩
      invFun := fun α ↦ ⟨m.toSyn α.1, Finset.mem_map_of_mem m.toSyn.toEmbedding α.2⟩
      left_inv := fun x ↦ Subtype.ext (m.toSyn.apply_symm_apply x.1)
      right_inv := fun α ↦ Subtype.ext (m.toSyn.symm_apply_apply α.1) }
/-- Strict `m`-monotonicity of `monomialOrderFinsetEquiv m s hk`. -/
theorem strictMono_monomialOrderFinsetEquiv (m : MonomialOrder (Fin 2))
    (s : Finset (Fin 2 →₀ ℕ)) {k : ℕ} (hk : s.card = k) :
    StrictMono (fun r : Fin k ↦ m.toSyn (monomialOrderFinsetEquiv m s hk r).1) := fun r₁ r₂ hr ↦
  by unfold monomialOrderFinsetEquiv
     let iso := (s.map m.toSyn.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hk])
     change m.toSyn (m.toSyn.symm (iso r₁).1) < m.toSyn (m.toSyn.symm (iso r₂).1)
     rw [m.toSyn.apply_symm_apply, m.toSyn.apply_symm_apply]; exact iso.strictMono hr
/-- Weak `m`-monotonicity of `monomialOrderFinsetEquiv m s hk`. -/
theorem monotone_monomialOrderFinsetEquiv (m : MonomialOrder (Fin 2))
    (s : Finset (Fin 2 →₀ ℕ)) {k : ℕ} (hk : s.card = k) :
    Monotone (fun r : Fin k ↦ m.toSyn (monomialOrderFinsetEquiv m s hk r).1) :=
  (strictMono_monomialOrderFinsetEquiv m s hk).monotone
/-- Enumeration `Fin Ξ.card ≃ rowLowerSet Ξ` of $S_x(\Xi)$ in `bivarInlex`-increasing order. -/
noncomputable def rowLowerSetSeqEquiv {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    Fin Ξ.card ≃ rowLowerSet Ξ :=
  monomialOrderFinsetEquiv bivarInlex (rowLowerSet Ξ) (card_rowLowerSet Ξ)
/-- Definitional formula for `rowLowerSetSeqEquiv`. -/
theorem rowLowerSetSeqEquiv_def {F : Type*} (Ξ : Finset (Fin 2 → F)) : rowLowerSetSeqEquiv Ξ =
    monomialOrderFinsetEquiv bivarInlex (rowLowerSet Ξ) (card_rowLowerSet Ξ) := by
  unfold rowLowerSetSeqEquiv; rfl
/-- Enumeration `Fin Ξ.card ≃ colLowerSet Ξ` of $S_y(\Xi)$ in `bivarLex`-increasing order. -/
noncomputable def colLowerSetSeqEquiv {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    Fin Ξ.card ≃ colLowerSet Ξ :=
  monomialOrderFinsetEquiv bivarLex (colLowerSet Ξ) (card_colLowerSet Ξ)
/-- Definitional formula for `colLowerSetSeqEquiv`. -/
theorem colLowerSetSeqEquiv_def {F : Type*} (Ξ : Finset (Fin 2 → F)) : colLowerSetSeqEquiv Ξ =
    monomialOrderFinsetEquiv bivarLex (colLowerSet Ξ) (card_colLowerSet Ξ) := by
  unfold colLowerSetSeqEquiv; rfl
private lemma isNewtonBasis_bivarMonomialSubmodule_of_subset {F : Type*} [Field F]
    {Ξ₀ : Finset (Fin 2 → F)} {A₀ : Finset (Fin 2 →₀ ℕ)}
    {q : Fin Ξ₀.card → MvPolynomial (Fin 2) F} {ξ : Fin Ξ₀.card ≃ Ξ₀}
    (hcard : A₀.card = Ξ₀.card) (hmem : ∀ r, q r ∈ bivarMonomialSubmodule F A₀)
    (htri : ∀ r₁ r₂ : Fin Ξ₀.card, r₁ ≤ r₂ → aeval (ξ r₁).1 (q r₂) = if r₁ = r₂ then 1 else 0) :
    IsNewtonBasis Ξ₀ (bivarMonomialSubmodule F A₀) q ξ := by
  classical have hN : IsNewtonBasis Ξ₀ (Submodule.span F (Set.range q)) q ξ := ⟨rfl, htri⟩
  have : Module.Finite F (bivarMonomialSubmodule F A₀) := moduleFinite_bivarMonomialSubmodule F A₀
  refine ⟨Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hmem)) ?_,
    htri⟩
  rw [hN.isInterpolationSpace.finrank_eq_card, finrank_bivarMonomialSubmodule, hcard]
private lemma strictMono_newtonSeq_aux {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {A : Finset (Fin 2 →₀ ℕ)} {k : ℕ} (hk : A.card = k) {q : Fin k → MvPolynomial (Fin 2) F}
    (hq_ne : ∀ r, q r ≠ 0)
    (hq_deg : ∀ r, m.degree (q r) = (monomialOrderFinsetEquiv m A hk r).1) :
    StrictMono (fun r ↦ m.toWithBotSyn (m.withBotDegree (q r))) := fun r₁ r₂ hr ↦ by
  dsimp only; rw [(m.withBotDegree_eq_coe_degree_iff _).2 (hq_ne r₁),
    (m.withBotDegree_eq_coe_degree_iff _).2 (hq_ne r₂), MonomialOrder.toWithBotSyn_apply_coe,
    MonomialOrder.toWithBotSyn_apply_coe, WithBot.coe_lt_coe, hq_deg r₁, hq_deg r₂]
  exact strictMono_monomialOrderFinsetEquiv m A hk hr
private lemma equiv_pair_eq_iff {s : Finset (Fin 2 →₀ ℕ)} {k : ℕ} (e : Fin k ≃ s)
    (r₁ r₂ : Fin k) : ((e r₂).1 0, (e r₂).1 1) = ((e r₁).1 0, (e r₁).1 1) ↔ r₁ = r₂ := by
  rw [Prod.mk.injEq, ← ext_fin_two, Subtype.coe_inj, e.injective.eq_iff, eq_comm]

namespace HorizontalIndexing
variable {F : Type*} [Field F] {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ)
/-- Sequence of horizontal Newton polynomials $\phi_{ij}^x$ ordered by `bivarInlex`. -/
noncomputable def newtonSeq (r : Fin Ξ.card) : MvPolynomial (Fin 2) F :=
  H.newtonPoly ((rowLowerSetSeqEquiv Ξ r).1 0) ((rowLowerSetSeqEquiv Ξ r).1 1)
/-- Definitional formula for `HorizontalIndexing.newtonSeq`. -/
theorem newtonSeq_def (r : Fin Ξ.card) : H.newtonSeq r =
    H.newtonPoly ((rowLowerSetSeqEquiv Ξ r).1 0) ((rowLowerSetSeqEquiv Ξ r).1 1) := by
  unfold newtonSeq; rfl
/-- Enumeration `Fin Ξ.card ≃ Ξ` of $u_{mn}^x$ ordered by increasing `bivarInlex`. -/
noncomputable def pointSeqEquiv : Fin Ξ.card ≃ Ξ :=
  (rowLowerSetSeqEquiv Ξ).trans H.pointEquivOfRowLowerSet
/-- Definitional formula for `HorizontalIndexing.pointSeqEquiv`. -/
theorem pointSeqEquiv_def : H.pointSeqEquiv =
    (rowLowerSetSeqEquiv Ξ).trans H.pointEquivOfRowLowerSet := by unfold pointSeqEquiv; rfl
/-- Coerced point evaluation of `HorizontalIndexing.pointSeqEquiv`. -/
@[simp, grind =] theorem coe_pointSeqEquiv_apply (r : Fin Ξ.card) :
    (H.pointSeqEquiv r : Fin 2 → F) =
      H.point ((rowLowerSetSeqEquiv Ξ r).1 0) ((rowLowerSetSeqEquiv Ξ r).1 1) := by
  rw [pointSeqEquiv_def, Equiv.trans_apply, H.coe_pointEquivOfRowLowerSet_apply]
/-- Leading `m`-degree of `H.newtonSeq r` equals `(rowLowerSetSeqEquiv Ξ r).1`. -/
@[simp] theorem degree_newtonSeq (m : MonomialOrder (Fin 2)) (r : Fin Ξ.card) :
    m.degree (H.newtonSeq r) = (rowLowerSetSeqEquiv Ξ r).1 := by
  rw [newtonSeq_def, H.degree_newtonPoly m
    (by rw [bivarExp_eta]; exact (rowLowerSetSeqEquiv Ξ r).2), bivarExp_eta]
/-- Strict monotonicity of `H.newtonSeq` with respect to `bivarInlex.withBotDegree`. -/
theorem strictMono_bivarInlex_newtonSeq :
    StrictMono (fun r ↦ bivarInlex.toWithBotSyn (bivarInlex.withBotDegree (H.newtonSeq r))) :=
  strictMono_newtonSeq_aux bivarInlex (card_rowLowerSet Ξ)
    (fun r ↦ H.newtonPoly_ne_zero (by rw [bivarExp_eta]; exact (rowLowerSetSeqEquiv Ξ r).2))
    (fun r ↦ by rw [H.degree_newtonSeq _ r, rowLowerSetSeqEquiv_def])
/-- `H.newtonSeq` and `H.pointSeqEquiv` form a Newton basis for `(Ξ, rowLowerSet Ξ)`. -/
theorem isNewtonBasis_rowLowerSet :
    IsNewtonBasis Ξ (bivarMonomialSubmodule F (rowLowerSet Ξ)) H.newtonSeq H.pointSeqEquiv := by
  have hm : ∀ r, bivarExp ((rowLowerSetSeqEquiv Ξ r).1 0) ((rowLowerSetSeqEquiv Ξ r).1 1) ∈
      rowLowerSet Ξ := fun r ↦ by rw [bivarExp_eta]; exact (rowLowerSetSeqEquiv Ξ r).2
  refine isNewtonBasis_bivarMonomialSubmodule_of_subset (card_rowLowerSet Ξ)
    (fun r ↦ H.newtonPoly_mem_bivarMonomialSubmodule (hm r)) fun r₁ r₂ hr ↦ ?_
  rw [coe_pointSeqEquiv_apply, newtonSeq_def, H.aeval_newtonPoly_of_bivarInlex_le (hm r₂) (hm r₁)
    (by rw [bivarExp_eta, bivarExp_eta, rowLowerSetSeqEquiv_def]
        exact monotone_monomialOrderFinsetEquiv bivarInlex (rowLowerSet Ξ) _ hr)]
  simp [equiv_pair_eq_iff (rowLowerSetSeqEquiv Ξ) r₁ r₂]
end HorizontalIndexing
namespace VerticalIndexing
variable {F : Type*} [Field F] {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ)
/-- Sequence of vertical Newton polynomials $\phi_{ij}^y$ ordered by `bivarLex`. -/
noncomputable def newtonSeq (r : Fin Ξ.card) : MvPolynomial (Fin 2) F :=
  V.newtonPoly ((colLowerSetSeqEquiv Ξ r).1 0) ((colLowerSetSeqEquiv Ξ r).1 1)
/-- Definitional formula for `VerticalIndexing.newtonSeq`. -/
theorem newtonSeq_def (r : Fin Ξ.card) : V.newtonSeq r =
    V.newtonPoly ((colLowerSetSeqEquiv Ξ r).1 0) ((colLowerSetSeqEquiv Ξ r).1 1) := by
  unfold newtonSeq; rfl
/-- Enumeration `Fin Ξ.card ≃ Ξ` of $u_{mn}^y$ ordered by increasing `bivarLex`. -/
noncomputable def pointSeqEquiv : Fin Ξ.card ≃ Ξ :=
  (colLowerSetSeqEquiv Ξ).trans V.pointEquivOfColLowerSet
/-- Definitional formula for `VerticalIndexing.pointSeqEquiv`. -/
theorem pointSeqEquiv_def : V.pointSeqEquiv =
    (colLowerSetSeqEquiv Ξ).trans V.pointEquivOfColLowerSet := by unfold pointSeqEquiv; rfl
/-- Coerced point evaluation of `VerticalIndexing.pointSeqEquiv`. -/
@[simp, grind =] theorem coe_pointSeqEquiv_apply (r : Fin Ξ.card) :
    (V.pointSeqEquiv r : Fin 2 → F) =
      V.point ((colLowerSetSeqEquiv Ξ r).1 0) ((colLowerSetSeqEquiv Ξ r).1 1) := by
  rw [pointSeqEquiv_def, Equiv.trans_apply, V.coe_pointEquivOfColLowerSet_apply]
/-- Leading `m`-degree of `V.newtonSeq r` equals `(colLowerSetSeqEquiv Ξ r).1`. -/
@[simp] theorem degree_newtonSeq (m : MonomialOrder (Fin 2)) (r : Fin Ξ.card) :
    m.degree (V.newtonSeq r) = (colLowerSetSeqEquiv Ξ r).1 := by
  rw [newtonSeq_def, V.degree_newtonPoly m
    (by rw [bivarExp_eta]; exact (colLowerSetSeqEquiv Ξ r).2), bivarExp_eta]
/-- Strict monotonicity of `V.newtonSeq` with respect to `bivarLex.withBotDegree`. -/
theorem strictMono_bivarLex_newtonSeq :
    StrictMono (fun r ↦ bivarLex.toWithBotSyn (bivarLex.withBotDegree (V.newtonSeq r))) :=
  strictMono_newtonSeq_aux bivarLex (card_colLowerSet Ξ)
    (fun r ↦ V.newtonPoly_ne_zero (by rw [bivarExp_eta]; exact (colLowerSetSeqEquiv Ξ r).2))
    (fun r ↦ by rw [V.degree_newtonSeq _ r, colLowerSetSeqEquiv_def])
/-- `V.newtonSeq` and `V.pointSeqEquiv` form a Newton basis for `(Ξ, colLowerSet Ξ)`. -/
theorem isNewtonBasis_colLowerSet :
    IsNewtonBasis Ξ (bivarMonomialSubmodule F (colLowerSet Ξ)) V.newtonSeq V.pointSeqEquiv := by
  have hm : ∀ r, bivarExp ((colLowerSetSeqEquiv Ξ r).1 0) ((colLowerSetSeqEquiv Ξ r).1 1) ∈
      colLowerSet Ξ := fun r ↦ by rw [bivarExp_eta]; exact (colLowerSetSeqEquiv Ξ r).2
  refine isNewtonBasis_bivarMonomialSubmodule_of_subset (card_colLowerSet Ξ)
    (fun r ↦ V.newtonPoly_mem_bivarMonomialSubmodule (hm r)) fun r₁ r₂ hr ↦ ?_
  rw [coe_pointSeqEquiv_apply, newtonSeq_def, V.aeval_newtonPoly_of_bivarLex_le (hm r₂) (hm r₁)
    (by rw [bivarExp_eta, bivarExp_eta, colLowerSetSeqEquiv_def]
        exact monotone_monomialOrderFinsetEquiv bivarLex (colLowerSet Ξ) _ hr)]
  simp [equiv_pair_eq_iff (colLowerSetSeqEquiv Ξ) r₁ r₂]
end VerticalIndexing

/-! ### 2. Regularity, lex/inlex escaliers, and DRINB erratum disproofs (`\label{minbasis}`) -/
section MinBasis
variable {F : Type*} [Field F]
/-- Regularity of $(\Xi, S_x(\Xi))$ over any field `F` (`\label{minbasis}`). -/
theorem isInterpolationSpace_rowLowerSet (Ξ : Finset (Fin 2 → F)) :
    IsInterpolationSpace Ξ (bivarMonomialSubmodule F (rowLowerSet Ξ)) :=
  let ⟨H⟩ := nonempty_horizontalIndexing Ξ; H.isNewtonBasis_rowLowerSet.isInterpolationSpace
/-- Regularity of $(\Xi, S_y(\Xi))$ over any field `F` (`\label{minbasis}`). -/
theorem isInterpolationSpace_colLowerSet (Ξ : Finset (Fin 2 → F)) :
    IsInterpolationSpace Ξ (bivarMonomialSubmodule F (colLowerSet Ξ)) :=
  let ⟨V⟩ := nonempty_verticalIndexing Ξ; V.isNewtonBasis_colLowerSet.isInterpolationSpace
private noncomputable def finsetImageEquivOfInjOn {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (hf : Set.InjOn f (s : Set α)) : s ≃ s.image f :=
  Equiv.ofBijective (fun a ↦ ⟨f a.1, Finset.mem_image_of_mem f a.2⟩)
    ⟨fun a₁ a₂ h ↦ Subtype.ext (hf a₁.2 a₂.2 (congr_arg Subtype.val h)),
     fun ⟨_, hb⟩ ↦ let ⟨a, ha, hab⟩ := Finset.mem_image.1 hb; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
private lemma withBotDegree_monomial_one (m : MonomialOrder (Fin 2)) (γ : Fin 2 →₀ ℕ) :
    m.withBotDegree (monomial γ (1 : F)) = (γ : WithBot (Fin 2 →₀ ℕ)) := by
  classical simp [m.withBotDegree_monomial]
private noncomputable def evalVarOneHom (y₀ : F) : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
  aeval ![Polynomial.X, Polynomial.C y₀]
private lemma eval_evalVarOneHom (y₀ x₀ : F) (p : MvPolynomial (Fin 2) F) :
    Polynomial.eval x₀ (evalVarOneHom y₀ p) = aeval ![x₀, y₀] p := by
  change (Polynomial.aeval x₀).comp (evalVarOneHom y₀) p = aeval ![x₀, y₀] p
  congr 1; apply algHom_ext; intro k; fin_cases k <;> simp [evalVarOneHom]
private lemma natDegree_evalVarOneHom_le (y₀ : F) {p : MvPolynomial (Fin 2) F} {d : ℕ}
    (hp : ∀ β ∈ p.support, β 0 ≤ d) : (evalVarOneHom y₀ p).natDegree ≤ d := by
  classical rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le p.support _).trans (Finset.sup_le fun β hβ ↦ ?_)
  dsimp only [Function.comp_apply]
  have hC : ∀ c : F, evalVarOneHom y₀ (C c) = Polynomial.C c := fun c ↦ by
    simp [evalVarOneHom, Polynomial.algebraMap_eq]
  have hm : evalVarOneHom y₀ (monomial β (p.coeff β)) =
      Polynomial.C (p.coeff β * y₀ ^ β 1) * Polynomial.X ^ β 0 := by
    rw [← bivarExp_eta β, monomial_bivarExp, bivarExp_zero, bivarExp_one, map_mul, map_mul,
      map_pow, map_pow, hC, show evalVarOneHom y₀ (X 0) = Polynomial.X by simp [evalVarOneHom],
      show evalVarOneHom y₀ (X 1) = Polynomial.C y₀ by simp [evalVarOneHom], Polynomial.C_mul,
      Polynomial.C_pow]; ring
  rw [hm]; exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hp β hβ)
/-- Lexicographic degree reduction of $S_x(\Xi)$ (`\label{minbasis}`(i)). -/
theorem isDegreeReducingSpace_bivarLex_rowLowerSet (Ξ : Finset (Fin 2 → F)) :
    IsDegreeReducingSpace bivarLex Ξ (bivarMonomialSubmodule F (rowLowerSet Ξ)) := by
  classical obtain ⟨H⟩ := nonempty_horizontalIndexing Ξ
  let _ : DecidableEq (Fin 2 → F) := Classical.decEq (Fin 2 → F)
  have hReg := isInterpolationSpace_rowLowerSet Ξ
  refine isDegreeReducingSpace_iff_forall_monomial.2 ⟨hReg, fun α ↦ ?_⟩
  by_cases hα : α ∈ rowLowerSet Ξ
  · rw [hReg.lagrangeProjector_of_mem (monomial_mem_bivarMonomialSubmodule_iff.2 hα)]
  · let Fα : Finset (Fin 2 →₀ ℕ) := (rowLowerSet Ξ).filter fun β ↦ β ≺[bivarLex] α
    have hFα_mem : ∀ β, β ∈ Fα ↔ β ∈ rowLowerSet Ξ ∧ β 0 ≤ α 0 := fun β ↦ by
      rw [Finset.mem_filter, bivarLex_lt_iff]
      refine ⟨fun ⟨hβ, hlt⟩ ↦ ⟨hβ, by omega⟩, fun ⟨hβ, hle⟩ ↦ ⟨hβ, ?_⟩⟩
      rcases lt_or_eq_of_le hle with hlt0 | heq0; · exact Or.inl hlt0
      · exact Or.inr ⟨heq0, lt_of_not_ge fun hge1 ↦ hα <| isLowerSet_rowLowerSet Ξ (by
          rw [← bivarExp_eta α, ← bivarExp_eta β, bivarExp_le_bivarExp]
          exact ⟨heq0.ge, hge1⟩) hβ⟩
    have hFα_low : IsLowerSet (Fα : Set (Fin 2 →₀ ℕ)) := fun β γ hγβ hβ ↦ by
      rw [Finset.mem_coe, hFα_mem] at hβ ⊢
      exact ⟨isLowerSet_rowLowerSet Ξ hγβ hβ.1, (hγβ 0).trans hβ.2⟩
    let Ξ' : Finset (Fin 2 → F) := Fα.image (fun β ↦ H.point (β 0) (β 1))
    have hinj_Fα : Set.InjOn (fun β : Fin 2 →₀ ℕ ↦ H.point (β 0) (β 1)) (Fα : Set _) :=
      fun β₁ hβ₁ β₂ hβ₂ heq ↦ ext_fin_two.2 <| H.point_injOn_rowLowerSet
        (by rw [bivarExp_eta]; exact ((hFα_mem β₁).1 hβ₁).1)
        (by rw [bivarExp_eta]; exact ((hFα_mem β₂).1 hβ₂).1) heq
    have hcard_Ξ' : Ξ'.card = Fα.card := Finset.card_image_of_injOn hinj_Fα
    let eF := monomialOrderFinsetEquiv bivarInlex Fα hcard_Ξ'.symm
    let ξ' := eF.trans (finsetImageEquivOfInjOn Fα (fun β ↦ H.point (β 0) (β 1)) hinj_Fα)
    have hFα_pt : ∀ β ∈ Fα, bivarExp (β 0) (β 1) ∈ rowLowerSet Ξ := fun β hβ ↦ by
      rw [bivarExp_eta]; exact ((hFα_mem β).1 hβ).1
    have hN' : IsNewtonBasis Ξ' (bivarMonomialSubmodule F Fα)
        (fun r ↦ H.newtonPoly ((eF r).1 0) ((eF r).1 1)) ξ' := by
      refine isNewtonBasis_bivarMonomialSubmodule_of_subset hcard_Ξ'.symm (fun r ↦
        mem_bivarMonomialSubmodule_iff.2 <| (H.support_newtonPoly_subset _ _).trans <| by
          rw [bivarExp_eta]; exact (isLowerSet_coe_iff_rectLower_subset.1 hFα_low) _ (eF r).2)
        fun r₁ r₂ hr ↦ ?_
      have hξ' : (ξ' r₁ : Fin 2 → F) = H.point ((eF r₁).1 0) ((eF r₁).1 1) := rfl
      rw [hξ', H.aeval_newtonPoly_of_bivarInlex_le (hFα_pt _ (eF r₂).2) (hFα_pt _ (eF r₁).2)
        (by rw [bivarExp_eta, bivarExp_eta]
            exact monotone_monomialOrderFinsetEquiv bivarInlex Fα hcard_Ξ'.symm hr)]
      simp [equiv_pair_eq_iff eF r₁ r₂]
    have hReg' := hN'.isInterpolationSpace; set r := hReg'.lagrangeProjector (monomial α (1 : F))
    have hr_Fα : r ∈ bivarMonomialSubmodule F Fα := hReg'.lagrangeProjector_mem _
    have hp_deg : ∀ γ ∈ (monomial α (1 : F) - r).support, γ 0 ≤ α 0 := fun γ hγ ↦ by
      rcases Finset.mem_union.1 (support_sub _ _ _ hγ) with hγm | hγr
      · rw [Finset.mem_singleton.1 (support_monomial_subset hγm)]
      · exact ((hFα_mem γ).1 (mem_bivarMonomialSubmodule_iff.1 hr_Fα hγr)).2
    have hvan' := mem_vanishingIdeal_iff.1
      (hReg'.sub_lagrangeProjector_mem_vanishingIdeal (monomial α (1 : F)))
    have hp_van : monomial α (1 : F) - r ∈ vanishingIdeal F (Ξ : Set (Fin 2 → F)) := by
      rw [mem_vanishingIdeal_iff]; intro u hu
      obtain ⟨⟨β, hβ⟩, hu_eq⟩ := H.pointEquivOfRowLowerSet.surjective ⟨u, hu⟩
      rw [show u = H.point (β 0) (β 1) from
        (congr_arg Subtype.val hu_eq).symm.trans (H.coe_pointEquivOfRowLowerSet_apply _)]
      by_cases hβ_le : β 0 ≤ α 0
      · exact hvan' _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨β, (hFα_mem β).2 ⟨hβ, hβ_le⟩, rfl⟩))
      · push Not at hβ_le; obtain ⟨hj, hi⟩ := H.bounds_of_mem_rowLowerSet (by rwa [bivarExp_eta])
        have hf_eval : ∀ s : Fin (α 0 + 1),
            (evalVarOneHom H.rows[β 1] (monomial α (1 : F) - r)).eval
              ((H.rowPoints ⟨β 1, hj⟩)[s.1]'(lt_trans (lt_of_lt_of_le s.2 hβ_le) hi)) = 0 :=
          fun s ↦ by
            have hs_lt : s.1 < (H.rowPoints ⟨β 1, hj⟩).length :=
              lt_trans (lt_of_lt_of_le s.2 hβ_le) hi
            rw [eval_evalVarOneHom, show ![(H.rowPoints ⟨β 1, hj⟩)[s.1], H.rows[β 1]] =
              H.point s.1 (β 1) from (H.point_apply_of_bounds hj hs_lt).symm]
            exact hvan' _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨bivarExp s.1 (β 1),
              (hFα_mem _).2 ⟨H.mem_rowLowerSet_of_bounds hj hs_lt, by rw [bivarExp_zero]; omega⟩,
              by rw [bivarExp_zero, bivarExp_one]⟩))
        have hq1_zero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
          (fun s₁ s₂ hs ↦ Fin.ext (((H.rowPoints_nodup ⟨β 1, hj⟩).getElem_inj_iff).1 hs)) hf_eval
          ((natDegree_evalVarOneHom_le H.rows[β 1] hp_deg).trans_lt (by simp))
        rw [H.point_apply_of_bounds hj hi, ← eval_evalVarOneHom, hq1_zero, Polynomial.eval_zero]
    rw [hReg.lagrangeProjector_eq_iff.2
      ⟨bivarMonomialSubmodule_mono F (Finset.filter_subset _ _) hr_Fα, hp_van⟩,
      withBotDegree_monomial_one, MonomialOrder.toWithBotSyn_apply_coe]
    rcases eq_or_ne r 0 with hr0 | hr0; · simp [hr0]
    · rw [(bivarLex.withBotDegree_eq_coe_degree_iff r).2 hr0,
        MonomialOrder.toWithBotSyn_apply_coe, WithBot.coe_le_coe]
      exact (Finset.mem_filter.1 (mem_bivarMonomialSubmodule_iff.1 hr_Fα
        (bivarLex.degree_mem_support hr0))).2.le
private lemma mapDomain_swap_zero (α : Fin 2 →₀ ℕ) :
    α.mapDomain (Equiv.swap (0 : Fin 2) 1) 0 = α 1 := by
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left]
private lemma mapDomain_swap_one (α : Fin 2 →₀ ℕ) :
    α.mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = α 0 := by
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_right]
private def swapPtEmb (K : Type*) : (Fin 2 → K) ↪ (Fin 2 → K) where
  toFun p := ![p 1, p 0]
  inj' _ _ h := ext_point_fin_two.2 ⟨(ext_point_fin_two.1 h).2, (ext_point_fin_two.1 h).1⟩
@[simp] private lemma swapPtEmb_apply {K : Type*} (p : Fin 2 → K) :
    swapPtEmb K p = ![p 1, p 0] := rfl
private lemma mapDomain_swap_mem_rowLowerSet_iff {K : Type*} {Ξ : Finset (Fin 2 → K)}
    {α : Fin 2 →₀ ℕ} :
    α.mapDomain (Equiv.swap (0 : Fin 2) 1) ∈ rowLowerSet (Ξ.map (swapPtEmb K)) ↔
      α ∈ colLowerSet Ξ := by
  have hyC : yCoords (Ξ.map (swapPtEmb K)) = xCoords Ξ := Finset.ext fun x ↦ by
    simp only [mem_yCoords, mem_xCoords, Finset.mem_map]
    exact ⟨fun ⟨_, ⟨p, hp, hqp⟩, hq1⟩ ↦ ⟨p, hp, by rw [← hqp, swapPtEmb_apply] at hq1; exact hq1⟩,
      fun ⟨p, hp, hpx⟩ ↦ ⟨![p 1, p 0], ⟨p, hp, rfl⟩, hpx⟩⟩
  have hslice : ∀ x : K, rowSlice (Ξ.map (swapPtEmb K)) x = colSlice Ξ x := fun x ↦
    Finset.ext fun y ↦ by
      simp only [mem_rowSlice, mem_colSlice, Finset.mem_map]
      refine ⟨fun ⟨p, hp, heq⟩ ↦ ?_, fun hp ↦ ⟨![x, y], hp, rfl⟩⟩
      exact (ext_point_fin_two.2
        ⟨(ext_point_fin_two.1 heq).2, (ext_point_fin_two.1 heq).1⟩ : p = ![x, y]) ▸ hp
  rw [mem_rowLowerSet, mem_colLowerSet, mapDomain_swap_zero, mapDomain_swap_one, hyC]
  simp_rw [hslice]
/-- Inverse-lexicographic degree reduction of $S_y(\Xi)$ (`\label{minbasis}`(ii)). -/
theorem isDegreeReducingSpace_bivarInlex_colLowerSet (Ξ : Finset (Fin 2 → F)) :
    IsDegreeReducingSpace bivarInlex Ξ (bivarMonomialSubmodule F (colLowerSet Ξ)) := by
  classical let σe := Equiv.swap (0 : Fin 2) 1; let Ξs := Ξ.map (swapPtEmb F)
  have hReg := isInterpolationSpace_colLowerSet Ξ
  have hLex := isDegreeReducingSpace_bivarLex_rowLowerSet Ξs
  refine isDegreeReducingSpace_iff_forall_monomial.2 ⟨hReg, fun α ↦ ?_⟩
  set r := hReg.lagrangeProjector (monomial α (1 : F))
  have hmem_ren : rename σe r ∈ bivarMonomialSubmodule F (rowLowerSet Ξs) := by
    rw [mem_bivarMonomialSubmodule_iff]; intro β hβ
    rw [MvPolynomial.support_rename_of_injective σe.injective, Finset.mem_image] at hβ
    rcases hβ with ⟨γ, hγ, rfl⟩
    exact mapDomain_swap_mem_rowLowerSet_iff.2
      (mem_bivarMonomialSubmodule_iff.1 (hReg.lagrangeProjector_mem _) hγ)
  have hvan_ren : rename σe (monomial α (1 : F) - r) ∈
      vanishingIdeal F (Ξs : Set (Fin 2 → F)) := by
    rw [mem_vanishingIdeal_iff]; intro q hq
    rcases Finset.mem_map.1 (Finset.mem_coe.1 hq) with ⟨u, hu, rfl⟩
    have haev : aeval (swapPtEmb F u) (rename σe (monomial α (1 : F) - r)) =
        aeval u (monomial α (1 : F) - r) := by
      rw [aeval_rename]; congr 1; ext k; fin_cases k <;> simp [σe]
    rw [haev]; exact mem_vanishingIdeal_iff.1
      (hReg.sub_lagrangeProjector_mem_vanishingIdeal (monomial α (1 : F))) u hu
  have hproj_eq : hLex.isInterpolationSpace.lagrangeProjector
      (monomial (α.mapDomain σe) (1 : F)) = rename σe r := by
    rw [← rename_monomial]
    exact hLex.isInterpolationSpace.lagrangeProjector_eq_iff.2 ⟨hmem_ren, by rwa [← map_sub]⟩
  have hdeg_le := hLex.withBotDegree_lagrangeProjector_le (monomial (α.mapDomain σe) (1 : F))
  rw [hproj_eq, withBotDegree_monomial_one, MonomialOrder.toWithBotSyn_apply_coe] at hdeg_le
  rw [withBotDegree_monomial_one, MonomialOrder.toWithBotSyn_apply_coe]
  rcases eq_or_ne r 0 with hr0 | hr0; · simp [hr0]
  have hren_ne : rename σe r ≠ 0 := fun h0 ↦
    hr0 ((rename_injective σe σe.injective) (h0.trans (map_zero _).symm))
  rw [(bivarInlex.withBotDegree_eq_coe_degree_iff r).2 hr0, MonomialOrder.toWithBotSyn_apply_coe,
    WithBot.coe_le_coe]
  rw [(bivarLex.withBotDegree_eq_coe_degree_iff _).2 hren_ne,
    MonomialOrder.toWithBotSyn_apply_coe, WithBot.coe_le_coe] at hdeg_le
  have hδ_supp : (bivarInlex.degree r).mapDomain σe ∈ (rename σe r).support := by
    rw [MvPolynomial.support_rename_of_injective σe.injective]
    exact Finset.mem_image_of_mem _ (bivarInlex.degree_mem_support hr0)
  have hle_lex := (bivarLex.le_degree hδ_supp).trans hdeg_le
  rw [bivarLex_le_iff, mapDomain_swap_zero, mapDomain_swap_zero,
    mapDomain_swap_one, mapDomain_swap_one] at hle_lex; rwa [bivarInlex_le_iff]
private lemma standardMonomialsFinset_of_isDR (m : MonomialOrder (Fin 2))
    (Ξ : Finset (Fin 2 → F)) {A : Finset (Fin 2 →₀ ℕ)}
    (h : IsDegreeReducingSpace m Ξ (bivarMonomialSubmodule F A)) :
    A = m.standardMonomialsFinset Ξ ∧ bivarMonomialSubmodule F A = escalierSubmodule m Ξ :=
  ⟨Finset.coe_injective <| by
      rw [MonomialOrder.coe_standardMonomialsFinset]
      exact eq_standardMonomials_of_isDegreeReducingSpace_span_monomial
        (bivarMonomialSubmodule_eq_span_monomial F A ▸ h),
   by rw [bivarMonomialSubmodule_eq_span_monomial]
      exact span_monomial_eq_escalierSubmodule_of_isDegreeReducingSpace
        (bivarMonomialSubmodule_eq_span_monomial F A ▸ h)⟩
/-- Lexicographic Gröbner escalier identity (`\label{minbasis}`(i)). -/
theorem rowLowerSet_eq_standardMonomialsFinset_bivarLex (Ξ : Finset (Fin 2 → F)) :
    rowLowerSet Ξ = bivarLex.standardMonomialsFinset Ξ :=
  (standardMonomialsFinset_of_isDR bivarLex Ξ (isDegreeReducingSpace_bivarLex_rowLowerSet Ξ)).1
/-- Lexicographic escalier submodule identity (`\label{minbasis}`(i)). -/
theorem bivarMonomialSubmodule_rowLowerSet_eq_escalierSubmodule_bivarLex
    (Ξ : Finset (Fin 2 → F)) :
    bivarMonomialSubmodule F (rowLowerSet Ξ) = escalierSubmodule bivarLex Ξ :=
  (standardMonomialsFinset_of_isDR bivarLex Ξ (isDegreeReducingSpace_bivarLex_rowLowerSet Ξ)).2
/-- Inverse-lexicographic Gröbner escalier identity (`\label{minbasis}`(ii)). -/
theorem colLowerSet_eq_standardMonomialsFinset_bivarInlex (Ξ : Finset (Fin 2 → F)) :
    colLowerSet Ξ = bivarInlex.standardMonomialsFinset Ξ :=
  (standardMonomialsFinset_of_isDR bivarInlex Ξ
    (isDegreeReducingSpace_bivarInlex_colLowerSet Ξ)).1
/-- Inverse-lexicographic escalier submodule identity (`\label{minbasis}`(ii)). -/
theorem bivarMonomialSubmodule_colLowerSet_eq_escalierSubmodule_bivarInlex
    (Ξ : Finset (Fin 2 → F)) :
    bivarMonomialSubmodule F (colLowerSet Ξ) = escalierSubmodule bivarInlex Ξ :=
  (standardMonomialsFinset_of_isDR bivarInlex Ξ
    (isDegreeReducingSpace_bivarInlex_colLowerSet Ξ)).2
/-- `H.newtonSeq` is a Newton basis of `escalierSubmodule bivarLex Ξ` (`\label{minbasis}`(i)). -/
theorem HorizontalIndexing.isNewtonBasis_escalierSubmodule_bivarLex {Ξ : Finset (Fin 2 → F)}
    (H : HorizontalIndexing Ξ) :
    IsNewtonBasis Ξ (escalierSubmodule bivarLex Ξ) H.newtonSeq H.pointSeqEquiv :=
  bivarMonomialSubmodule_rowLowerSet_eq_escalierSubmodule_bivarLex Ξ ▸ H.isNewtonBasis_rowLowerSet
/-- `V.newtonSeq` is a Newton basis of `escalierSubmodule bivarInlex Ξ` (`\label{minbasis}`(ii)).
-/
theorem VerticalIndexing.isNewtonBasis_escalierSubmodule_bivarInlex {Ξ : Finset (Fin 2 → F)}
    (V : VerticalIndexing Ξ) :
    IsNewtonBasis Ξ (escalierSubmodule bivarInlex Ξ) V.newtonSeq V.pointSeqEquiv :=
  bivarMonomialSubmodule_colLowerSet_eq_escalierSubmodule_bivarInlex Ξ ▸
    V.isNewtonBasis_colLowerSet
private lemma not_drinb_of_max_linear {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → ℚ)}
    {q : Fin 3 → MvPolynomial (Fin 2) ℚ} {ξ : Fin 3 ≃ Ξ}
    (h : IsDegreeReducingNewtonBasis m Ξ q ξ) (r₀ : Fin 3)
    (hmax : ∀ r : Fin 3, r ≠ r₀ → m.degree (q r) ≺[m] m.degree (q r₀))
    (k : Fin 2) (c : ℚ) {coeff : ℚ} (hcoeff : coeff ≠ 0) (hq : q r₀ = C coeff * (X k - C c))
    (hinj : ∀ x ∈ Ξ, ∀ y ∈ Ξ, x k = y k → x = y) : False := by
  have hr₀ : r₀ = 2 := by
    by_contra hne
    exact lt_asymm (h.strictMono_degree (show r₀ < 2 by omega)) (hmax 2 fun h2 ↦ hne h2.symm)
  have hvan : ∀ r : Fin 3, r < 2 → (ξ r).1 k = c := fun r hr ↦ by
    have ha := h.isNewtonBasis.aeval_of_lt hr
    rw [← hr₀, hq, map_mul, map_sub, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, mul_eq_zero, sub_eq_zero] at ha; exact ha.resolve_left hcoeff
  have hpt := hinj _ (ξ 0).2 _ (ξ 1).2 ((hvan 0 (by decide)).trans (hvan 1 (by decide)).symm)
  exact absurd (ξ.injective (Subtype.ext hpt)) (by decide)
private lemma rowLowerSet_three_witness {Ξ : Finset (Fin 2 → ℚ)}
    (hΞ : ∀ p, p ∈ Ξ ↔ p = ![0, 0] ∨ p = ![1, 0] ∨ p = ![2, 1]) :
    (bivarExp 1 0 ∈ rowLowerSet Ξ ∧ ∀ α ∈ rowLowerSet Ξ, α ≠ bivarExp 1 0 → α 0 < 1) ∧
      (∀ x ∈ Ξ, ∀ y ∈ Ξ, x 0 = y 0 → x = y) := by
  classical have h01 : (0 : ℚ) ≠ 1 := by norm_num
  have hr0 : rowSlice Ξ 0 = {0, 1} := Finset.ext fun x ↦ by
    rw [mem_rowSlice, hΞ, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (h | h | h)
      exacts [Or.inl (congr_fun h 0), Or.inr (congr_fun h 0), absurd (congr_fun h 1) h01]
    · rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  have hr1 : rowSlice Ξ 1 = {2} := Finset.ext fun x ↦ by
    rw [mem_rowSlice, hΞ, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ Or.inr (Or.inr (h ▸ rfl))⟩; rintro (h | h | h)
    exacts [absurd (congr_fun h 1) h01.symm, absurd (congr_fun h 1) h01.symm, congr_fun h 0]
  have hyC : yCoords Ξ = {0, 1} := Finset.ext fun y ↦ by
    rw [mem_yCoords, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨p, hp, hp1⟩ ↦ ?_, by rintro (rfl | rfl); exacts
      [⟨![0, 0], (hΞ _).2 (Or.inl rfl), rfl⟩, ⟨![2, 1], (hΞ _).2 (Or.inr (Or.inr rfl)), rfl⟩]⟩
    rcases (hΞ p).1 hp with rfl | rfl | rfl
    exacts [Or.inl hp1.symm, Or.inl hp1.symm, Or.inr hp1.symm]
  have hc0 : (rowSlice Ξ 0).card = 2 := by rw [hr0, Finset.card_pair h01]
  have hc1 : (rowSlice Ξ 1).card = 1 := by rw [hr1, Finset.card_singleton]
  refine ⟨⟨?_, fun α hα hne ↦ ?_⟩, fun x hx y hy hxy ↦ ?_⟩
  · rw [mem_rowLowerSet, bivarExp_zero, bivarExp_one, hyC]
    exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by omega⟩⟩
  · rw [mem_rowLowerSet, hyC] at hα; by_contra hge; push Not at hge
    have hsub : (({0, 1} : Finset ℚ).filter fun y ↦ α 0 < (rowSlice Ξ y).card) ⊆ {0} :=
      fun y hy ↦ by
        rcases Finset.mem_insert.1 (Finset.mem_filter.1 hy).1 with rfl | hy1
        · exact Finset.mem_singleton_self _
        · have := (Finset.mem_filter.1 hy).2; rw [Finset.mem_singleton.1 hy1, hc1] at this; omega
    have hle1 : α 1 < 1 :=
      hα.trans_le ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0))
    have hlt2 : α 0 < 2 := by
      by_contra hge2
      have hemp : (({0, 1} : Finset ℚ).filter fun y ↦ α 0 < (rowSlice Ξ y).card) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun y hy ↦ by
          rcases Finset.mem_insert.1 hy with rfl | hy1
          exacts [by omega, by rw [Finset.mem_singleton.1 hy1]; omega]
      simp [hemp] at hα
    exact hne (ext_fin_two.2 ⟨by rw [bivarExp_zero]; omega, by rw [bivarExp_one]; omega⟩)
  · rcases (hΞ x).1 hx with rfl | rfl | rfl <;> rcases (hΞ y).1 hy with rfl | rfl | rfl <;>
      first | rfl | exact absurd hxy (by norm_num)
/-- **Counterexample witness (`\label{minbasis}`(i)).** For `Ξ = {![0, 0], ![1, 0], ![2, 1]} ⊂
ℚ²`, no
`H : HorizontalIndexing Ξ`, `f : Fin 3 ≃ rowLowerSet Ξ`, and `ξ : Fin 3 ≃ Ξ` yields a
`bivarLex`-monotone degree-reducing Newton basis from `H.newtonPoly`. -/
theorem not_isDegreeReducingNewtonBasis_bivarLex_newtonPoly_witness
    (H : HorizontalIndexing ({![(0 : ℚ), 0], ![1, 0], ![2, 1]} : Finset (Fin 2 → ℚ)))
    (f : Fin 3 ≃ rowLowerSet ({![(0 : ℚ), 0], ![1, 0], ![2, 1]} : Finset (Fin 2 → ℚ)))
    (ξ : Fin 3 ≃ ({![(0 : ℚ), 0], ![1, 0], ![2, 1]} : Finset (Fin 2 → ℚ))) :
    ¬ IsDegreeReducingNewtonBasis bivarLex
        ({![(0 : ℚ), 0], ![1, 0], ![2, 1]} : Finset (Fin 2 → ℚ))
        (fun r ↦ H.newtonPoly ((f r).1 0) ((f r).1 1)) ξ := by
  intro h; have hΞ : ∀ p, p ∈ ({![(0 : ℚ), 0], ![1, 0], ![2, 1]} : Finset (Fin 2 → ℚ)) ↔
      p = ![0, 0] ∨ p = ![1, 0] ∨ p = ![2, 1] := fun _ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨⟨h10, hlt⟩, hinj⟩ := rowLowerSet_three_witness hΞ
  have hf_eq : (f (f.symm ⟨bivarExp 1 0, h10⟩)).1 = bivarExp 1 0 :=
    congrArg Subtype.val (f.apply_symm_apply _)
  refine not_drinb_of_max_linear h (f.symm ⟨bivarExp 1 0, h10⟩) (fun r hr ↦ ?_) 0
    (H.point 0 0 0) (H.newtonCoeff_ne_zero h10) ?_ hinj
  · have hne : (f r).1 ≠ bivarExp 1 0 := fun heq ↦
      hr (f.injective (Subtype.ext (heq.trans hf_eq.symm)))
    rw [H.degree_newtonPoly bivarLex (by rw [bivarExp_eta]; exact (f r).2),
      H.degree_newtonPoly bivarLex (by rw [hf_eq, bivarExp_eta]; exact h10),
      hf_eq, bivarLex_lt_iff, bivarExp_zero]
    exact Or.inl (by simpa [bivarExp_zero] using hlt _ (f r).2 hne)
  · rw [hf_eq, bivarExp_zero, bivarExp_one, H.newtonPoly_def,
      Finset.prod_range_zero, Finset.prod_range_one, one_mul]
/-- **Counterexample witness (`\label{minbasis}`(ii)).** For `Ξ = {![0, 0], ![0, 1], ![1, 2]} ⊂
ℚ²`, no
`V : VerticalIndexing Ξ`, `f : Fin 3 ≃ colLowerSet Ξ`, and `ξ : Fin 3 ≃ Ξ` yields a
`bivarInlex`-monotone degree-reducing Newton basis from `V.newtonPoly`. -/
theorem not_isDegreeReducingNewtonBasis_bivarInlex_newtonPoly_witness
    (V : VerticalIndexing ({![(0 : ℚ), 0], ![0, 1], ![1, 2]} : Finset (Fin 2 → ℚ)))
    (f : Fin 3 ≃ colLowerSet ({![(0 : ℚ), 0], ![0, 1], ![1, 2]} : Finset (Fin 2 → ℚ)))
    (ξ : Fin 3 ≃ ({![(0 : ℚ), 0], ![0, 1], ![1, 2]} : Finset (Fin 2 → ℚ))) :
    ¬ IsDegreeReducingNewtonBasis bivarInlex
        ({![(0 : ℚ), 0], ![0, 1], ![1, 2]} : Finset (Fin 2 → ℚ))
        (fun r ↦ V.newtonPoly ((f r).1 0) ((f r).1 1)) ξ := by
  classical intro h; let σe := Equiv.swap (0 : Fin 2) 1
  let Ξ : Finset (Fin 2 → ℚ) := {![0, 0], ![0, 1], ![1, 2]}
  have hΞ : ∀ p, p ∈ Ξ ↔ p = ![0, 0] ∨ p = ![0, 1] ∨ p = ![1, 2] := fun _ ↦ by
    simp only [Ξ, Finset.mem_insert, Finset.mem_singleton]
  have hΞs : ∀ p, p ∈ Ξ.map (swapPtEmb ℚ) ↔ p = ![0, 0] ∨ p = ![1, 0] ∨ p = ![2, 1] := fun p ↦ by
    rw [Finset.mem_map]; refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩; rcases (hΞ q).1 hq with rfl | rfl | rfl
      exacts [Or.inl (ext_point_fin_two.2 ⟨rfl, rfl⟩),
        Or.inr (Or.inl (ext_point_fin_two.2 ⟨rfl, rfl⟩)),
        Or.inr (Or.inr (ext_point_fin_two.2 ⟨rfl, rfl⟩))]
    · rintro (rfl | rfl | rfl)
      exacts [⟨![0, 0], (hΞ _).2 (Or.inl rfl), ext_point_fin_two.2 ⟨rfl, rfl⟩⟩,
        ⟨![0, 1], (hΞ _).2 (Or.inr (Or.inl rfl)), ext_point_fin_two.2 ⟨rfl, rfl⟩⟩,
        ⟨![1, 2], (hΞ _).2 (Or.inr (Or.inr rfl)), ext_point_fin_two.2 ⟨rfl, rfl⟩⟩]
  obtain ⟨⟨h10, hlt⟩, hinj⟩ := rowLowerSet_three_witness hΞs
  have h01_eq : (bivarExp 0 1).mapDomain σe = bivarExp 1 0 := ext_fin_two.2 (by simp [σe])
  have h01_mem : bivarExp 0 1 ∈ colLowerSet Ξ :=
    mapDomain_swap_mem_rowLowerSet_iff.1 (h01_eq ▸ h10)
  have hf_eq : (f (f.symm ⟨bivarExp 0 1, h01_mem⟩)).1 = bivarExp 0 1 :=
    congrArg Subtype.val (f.apply_symm_apply _)
  refine not_drinb_of_max_linear h (f.symm ⟨bivarExp 0 1, h01_mem⟩) (fun r hr ↦ ?_) 1
    (V.point 0 0 1) (V.newtonCoeff_ne_zero h01_mem) ?_ fun x hx y hy hxy ↦ ?_
  · have hne : (f r).1.mapDomain σe ≠ bivarExp 1 0 := fun heq ↦ hr <| f.injective <|
      Subtype.ext <| (ext_fin_two.2
        ⟨by simpa [σe] using congrFun (congrArg DFunLike.coe heq) 1,
         by simpa [σe] using congrFun (congrArg DFunLike.coe heq) 0⟩ :
        (f r).1 = bivarExp 0 1).trans hf_eq.symm
    have h1_lt := hlt _ (mapDomain_swap_mem_rowLowerSet_iff.2 (f r).2) hne
    rw [V.degree_newtonPoly bivarInlex (by rw [bivarExp_eta]; exact (f r).2),
      V.degree_newtonPoly bivarInlex (by rw [hf_eq, bivarExp_eta]; exact h01_mem),
      hf_eq, bivarInlex_lt_iff]
    exact Or.inl (by simpa [σe] using h1_lt)
  · rw [hf_eq, bivarExp_zero, bivarExp_one, V.newtonPoly_def,
      Finset.prod_range_zero, Finset.prod_range_one, one_mul]
  · exact ext_point_fin_two.2 ((ext_point_fin_two.1 (hinj (swapPtEmb ℚ x)
      (Finset.mem_map_of_mem _ hx) (swapPtEmb ℚ y) (Finset.mem_map_of_mem _ hy) hxy)).symm)
end MinBasis

/-! ### 3. Cartesian lower-set uniqueness (`\label{lowerset}`, `\label{3lower}`, `\label{subcon}`)
-/
section CartesianBases
/-- **Three-lower-set identity (`\label{3lower}`).** If `Ξ` is `A`-Cartesian, then
`A = rowLowerSet Ξ ∧ rowLowerSet Ξ = colLowerSet Ξ`. -/
theorem IsCartesianWith.eq_rowLowerSet_and_colLowerSet {F : Type*} {Ξ : Finset (Fin 2 → F)}
    {A : Finset (Fin 2 →₀ ℕ)} (hA : IsCartesianWith Ξ A) :
    A = rowLowerSet Ξ ∧ rowLowerSet Ξ = colLowerSet Ξ :=
  ⟨hA.rowLowerSet_eq.symm, hA.rowLowerSet_eq.trans hA.colLowerSet_eq.symm⟩
variable {F : Type*} [Field F]
/-- **Unique regular lower-set theorem (`\label{lowerset}`).** For an `A`-Cartesian set `Ξ`, a
lower set `B` makes `(Ξ, bivarMonomialSubmodule F B)` an interpolation space iff `B = A`. -/
theorem IsCartesianWith.isInterpolationSpace_iff_eq {Ξ : Finset (Fin 2 → F)}
    {A B : Finset (Fin 2 →₀ ℕ)} (hA : IsCartesianWith Ξ A)
    (hB : IsLowerSet (B : Set (Fin 2 →₀ ℕ))) :
    IsInterpolationSpace Ξ (bivarMonomialSubmodule F B) ↔ B = A := by
  classical refine ⟨fun hRegB ↦ ?_,
    fun hBA ↦ hBA ▸ (hA.rowLowerSet_eq ▸ isInterpolationSpace_rowLowerSet Ξ)⟩
  have hcard_B : B.card = Ξ.card := by
    rw [← finrank_bivarMonomialSubmodule F B, hRegB.finrank_eq_card]
  have hcard_A : A.card = Ξ.card := by rw [← hA.rowLowerSet_eq, card_rowLowerSet]
  by_contra hne
  obtain ⟨β, hβB, hβA⟩ := Finset.not_subset.1 fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (hcard_A.trans hcard_B.symm).le)
  obtain ⟨hA_low, x, y, _, _, hΞ⟩ := (isCartesianWith_def Ξ A).1 hA
  set f : MvPolynomial (Fin 2) F :=
    (∏ t ∈ Finset.range (β 1), (X 1 - C (y t))) * (∏ s ∈ Finset.range (β 0), (X 0 - C (x s)))
  obtain ⟨hsupp, hcoeff⟩ := support_and_coeff_rect_prod (β 0) (β 1) x y
  rw [bivarExp_eta] at hsupp hcoeff
  have hf_mem : f ∈ bivarMonomialSubmodule F B := mem_bivarMonomialSubmodule_iff.2 <|
    hsupp.trans ((isLowerSet_coe_iff_rectLower_subset.1 hB) β hβB)
  have hf_ne_zero : f ≠ 0 := fun h0 ↦ by have hc : f.coeff β = 1 := hcoeff; simp [h0] at hc
  have hf_van : f ∈ vanishingIdeal F (Ξ : Set (Fin 2 → F)) := by
    rw [mem_vanishingIdeal_iff]; intro p hp; rcases (hΞ p).1 hp with ⟨α, hαA, rfl⟩
    dsimp only [f]; rw [map_mul, map_prod, map_prod]; by_cases h0 : α 0 < β 0
    · rw [Finset.prod_eq_zero (Finset.mem_range.2 h0) (by simp), mul_zero]
    · by_cases h1 : α 1 < β 1
      · rw [Finset.prod_eq_zero (Finset.mem_range.2 h1) (by simp), zero_mul]
      · refine absurd (hA_low ?_ hαA) hβA
        rw [← bivarExp_eta β, ← bivarExp_eta α, bivarExp_le_bivarExp]
        exact ⟨not_lt.1 h0, not_lt.1 h1⟩
  exact hf_ne_zero (hRegB.eq_zero_of_mem_vanishingIdeal hf_mem hf_van)
/-- Existence and uniqueness of the Cartesian lower set `A` with regular interpolation space
`bivarMonomialSubmodule F A` (`\label{lowerset}`). -/
theorem IsCartesian.existsUnique_isCartesianWith_and_isInterpolationSpace
    {Ξ : Finset (Fin 2 → F)} (hΞ : IsCartesian Ξ) : ∃! A : Finset (Fin 2 →₀ ℕ),
      IsCartesianWith Ξ A ∧ IsInterpolationSpace Ξ (bivarMonomialSubmodule F A) := by
  obtain ⟨A, hA⟩ := (isCartesian_def Ξ).1 hΞ
  have hA_low := ((isCartesianWith_def Ξ A).1 hA).1
  exact ⟨A, ⟨hA, (hA.isInterpolationSpace_iff_eq hA_low).2 rfl⟩,
    fun B ⟨hB, hRegB⟩ ↦
      (hA.isInterpolationSpace_iff_eq ((isCartesianWith_def Ξ B).1 hB).1).1 hRegB⟩
/-- Existence and uniqueness of a lower set `B` making `bivarMonomialSubmodule F B` an
interpolation space for a Cartesian set `Ξ` (`\label{lowerset}`). -/
theorem IsCartesian.existsUnique_lowerSet_isInterpolationSpace
    {Ξ : Finset (Fin 2 → F)} (hΞ : IsCartesian Ξ) :
    ∃! B : Finset (Fin 2 →₀ ℕ), IsLowerSet (B : Set (Fin 2 →₀ ℕ)) ∧
      IsInterpolationSpace Ξ (bivarMonomialSubmodule F B) := by
  obtain ⟨A, hA⟩ := (isCartesian_def Ξ).1 hΞ
  have hA_low := ((isCartesianWith_def Ξ A).1 hA).1
  exact ⟨A, ⟨hA_low, (hA.isInterpolationSpace_iff_eq hA_low).2 rfl⟩,
    fun _ ⟨hB_low, hRegB⟩ ↦ (hA.isInterpolationSpace_iff_eq hB_low).1 hRegB⟩
/-- **Escalier containment for Cartesian subsets (`\label{subcon}`).** -/
theorem IsCartesianWith.eq_standardMonomialsFinset_and_subset_of_subset
    (m : MonomialOrder (Fin 2)) {Ξ' Ξ : Finset (Fin 2 → F)} {A' : Finset (Fin 2 →₀ ℕ)}
    (hA' : IsCartesianWith Ξ' A') (hsub : Ξ' ⊆ Ξ) : A' = m.standardMonomialsFinset Ξ' ∧
      m.standardMonomialsFinset Ξ' ⊆ m.standardMonomialsFinset Ξ := by
  have hEsc_low : IsLowerSet ((m.standardMonomialsFinset Ξ' : Finset (Fin 2 →₀ ℕ)) :
      Set (Fin 2 →₀ ℕ)) :=
    (MonomialOrder.coe_standardMonomialsFinset m Ξ').symm ▸ m.isLowerSet_standardMonomials _
  have hReg : IsInterpolationSpace Ξ' (bivarMonomialSubmodule F (m.standardMonomialsFinset Ξ')) :=
    by rw [bivarMonomialSubmodule_def, MonomialOrder.coe_standardMonomialsFinset,
      ← escalierSubmodule_def]; exact isInterpolationSpace_escalierSubmodule m Ξ'
  exact ⟨((hA'.isInterpolationSpace_iff_eq hEsc_low).1 hReg).symm,
    m.standardMonomialsFinset_mono hsub⟩
/-- **Term-order invariance of the Gröbner escalier on Cartesian sets** (Remark after
`\label{subcon}`). -/
theorem IsCartesianWith.eq_standardMonomialsFinset (m : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} {A : Finset (Fin 2 →₀ ℕ)} (hA : IsCartesianWith Ξ A) :
    A = m.standardMonomialsFinset Ξ :=
  (hA.eq_standardMonomialsFinset_and_subset_of_subset m Finset.Subset.rfl).1
/-- For `A`-Cartesian `Ξ`, `bivarMonomialSubmodule F A = escalierSubmodule m Ξ`. -/
theorem IsCartesianWith.bivarMonomialSubmodule_eq_escalierSubmodule (m : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} {A : Finset (Fin 2 →₀ ℕ)} (hA : IsCartesianWith Ξ A) :
    bivarMonomialSubmodule F A = escalierSubmodule m Ξ := by
  rw [hA.eq_standardMonomialsFinset m, bivarMonomialSubmodule_def, escalierSubmodule_def,
    MonomialOrder.coe_standardMonomialsFinset]
end CartesianBases

end Papers.arxiv_1001_1186
