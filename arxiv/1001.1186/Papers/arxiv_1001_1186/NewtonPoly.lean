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

public import Papers.arxiv_1001_1186.LowerSets

/-!
# Bivariate Monomial Subspaces and Horizontal/Vertical Newton Polynomials

Formalizes extra `bivarMonomialSubmodule` API, rectangle support bounds, and the horizontal and
vertical bivariate Newton polynomials $\phi_{ij}^x$ (`\label{phi^x}`) and $\phi_{ij}^y$
(`\label{phi^y}`) from Section 3 (`\label{special}`, lines 452–512) of Wang, Zhang, and Dong,
*"A Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm"* (`arXiv:1001.1186v1`).

## Main declarations

* `Papers.«arxiv-1001.1186».{bivarMonomialSubmodule_eq_span_monomial,
  finrank_bivarMonomialSubmodule,moduleFinite_bivarMonomialSubmodule,bivarMonomialSubmodule_mono,
  support_prod_X_sub_C,support_and_coeff_rect_prod,degree_of_support_subset_rectLower}`.
* `Papers.«arxiv-1001.1186».HorizontalIndexing.{point,pointEquivOfRowLowerSet,newtonDenom,
  newtonCoeff,newtonPoly,aeval_newtonPoly_of_bivarInlex_le,aeval_newtonPoly_self,
  aeval_newtonPoly_of_bivarInlex_lt}`.
* `Papers.«arxiv-1001.1186».VerticalIndexing.{point,pointEquivOfColLowerSet,newtonDenom,
  newtonCoeff,newtonPoly,aeval_newtonPoly_of_bivarLex_le,aeval_newtonPoly_self,
  aeval_newtonPoly_of_bivarLex_lt}`.

## Source correspondence

Corresponds to `WZD2009.tex` (`\label{special}`, lines 452–512).
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial MonomialOrder
open scoped MonomialOrder

private lemma ext_point_fin_two {F : Type*} {p q : Fin 2 → F} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

private lemma eta_point_fin_two {F : Type*} (p : Fin 2 → F) : ![p 0, p 1] = p :=
  ext_point_fin_two.2 ⟨rfl, rfl⟩

/-! ### 1. Extra `bivarMonomialSubmodule` API -/

/-- Monomial-span characterization of `bivarMonomialSubmodule`. -/
theorem bivarMonomialSubmodule_eq_span_monomial (F : Type*) [Field F]
    (A : Finset (Fin 2 →₀ ℕ)) :
    bivarMonomialSubmodule F A =
      Submodule.span F ((fun α ↦ monomial α (1 : F)) '' (A : Set (Fin 2 →₀ ℕ))) := by
  rw [bivarMonomialSubmodule_def]; exact restrictSupport_eq_span (R := F) (A : Set (Fin 2 →₀ ℕ))

/-- Monomial membership criterion for `bivarMonomialSubmodule`. -/
@[grind =] theorem monomial_mem_bivarMonomialSubmodule_iff {F : Type*} [Field F]
    {A : Finset (Fin 2 →₀ ℕ)} {α : Fin 2 →₀ ℕ} :
    monomial α (1 : F) ∈ bivarMonomialSubmodule F A ↔ α ∈ A := by
  rw [bivarMonomialSubmodule_def, monomial_mem_restrictSupport, Finset.mem_coe,
    or_iff_left one_ne_zero]

/-- Dimension of `bivarMonomialSubmodule F A` equals `A.card`. -/
@[simp] theorem finrank_bivarMonomialSubmodule (F : Type*) [Field F]
    (A : Finset (Fin 2 →₀ ℕ)) : Module.finrank F (bivarMonomialSubmodule F A) = A.card := by
  classical rw [bivarMonomialSubmodule_def,
    Module.finrank_eq_card_basis (basisRestrictSupport F (A : Set (Fin 2 →₀ ℕ)))]; simp

/-- Finite dimensionality of `bivarMonomialSubmodule F A`. -/
theorem moduleFinite_bivarMonomialSubmodule (F : Type*) [Field F]
    (A : Finset (Fin 2 →₀ ℕ)) : Module.Finite F (bivarMonomialSubmodule F A) := by
  classical rw [bivarMonomialSubmodule_def]
  exact Module.Finite.of_basis (basisRestrictSupport F (A : Set (Fin 2 →₀ ℕ)))

/-- Monotonicity of `bivarMonomialSubmodule` in the support finset `A`. -/
theorem bivarMonomialSubmodule_mono (F : Type*) [Field F] {A B : Finset (Fin 2 →₀ ℕ)}
    (hAB : A ⊆ B) : bivarMonomialSubmodule F A ≤ bivarMonomialSubmodule F B := by
  rw [bivarMonomialSubmodule_def, bivarMonomialSubmodule_def]
  exact restrictSupport_mono F (Finset.coe_subset.2 hAB)

/-- `bivarMonomialSubmodule F ∅` is the trivial submodule `⊥`. -/
@[simp] theorem bivarMonomialSubmodule_empty (F : Type*) [Field F] :
    bivarMonomialSubmodule F (∅ : Finset (Fin 2 →₀ ℕ)) = ⊥ := by
  ext p; simp [mem_bivarMonomialSubmodule_iff]

/-! ### 2. Coordinate-swap symmetry and rectangle support helpers -/

private def swapPointEmb' (F : Type*) : (Fin 2 → F) ↪ (Fin 2 → F) :=
  (Equiv.piCongrLeft' (fun _ ↦ F) (Equiv.swap (0 : Fin 2) 1)).toEmbedding
@[simp] private lemma swapPointEmb'_apply {F : Type*} (p : Fin 2 → F) :
    swapPointEmb' F p = ![p 1, p 0] :=
  ext_point_fin_two.2 ⟨by simp [swapPointEmb', Equiv.piCongrLeft'],
    by simp [swapPointEmb', Equiv.piCongrLeft']⟩
private noncomputable def swapExpEquiv : (Fin 2 →₀ ℕ) ≃+ (Fin 2 →₀ ℕ) :=
  Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1)
@[simp] private lemma swapExpEquiv_zero (α : Fin 2 →₀ ℕ) : swapExpEquiv α 0 = α 1 := by
  simp [swapExpEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
@[simp] private lemma swapExpEquiv_one (α : Fin 2 →₀ ℕ) : swapExpEquiv α 1 = α 0 := by
  simp [swapExpEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
@[simp] private lemma swapExpEquiv_symm : swapExpEquiv.symm = swapExpEquiv := by
  ext α k; fin_cases k <;> simp [swapExpEquiv, Finsupp.domCongr_symm]
@[simp] private lemma swapExpEquiv_involutive (α : Fin 2 →₀ ℕ) :
    swapExpEquiv (swapExpEquiv α) = α := ext_fin_two.2 ⟨by simp, by simp⟩
@[simp] private lemma swapExpEquiv_bivarExp (i j : ℕ) :
    swapExpEquiv (bivarExp i j) = bivarExp j i := ext_fin_two.2 ⟨by simp, by simp⟩
private lemma bivarInlex_le_iff_swap_bivarLex {α β : Fin 2 →₀ ℕ} :
    α ≼[bivarInlex] β ↔ swapExpEquiv α ≼[bivarLex] swapExpEquiv β := by
  rw [bivarInlex_le_iff, bivarLex_le_iff]; simp

/-- Support bound and leading coefficient of `∏ s ∈ Finset.range n, (X k - C (a s))`. -/
theorem support_prod_X_sub_C {F : Type*} [CommRing F] (k : Fin 2) (n : ℕ) (a : ℕ → F) :
    (∏ s ∈ Finset.range n, (X k - C (a s) : MvPolynomial (Fin 2) F)).support ⊆
      (Finset.Iic n).image (fun d ↦ Finsupp.single k d) ∧
    (∏ s ∈ Finset.range n, (X k - C (a s) : MvPolynomial (Fin 2) F)).coeff
      (Finsupp.single k n) = 1 := by
  classical induction n with
  | zero =>
    refine ⟨fun α hα ↦ ?_, by simp⟩
    simp only [Finset.range_zero, Finset.prod_empty, mem_support_iff, coeff_one] at hα
    split_ifs at hα with h0
    · exact h0 ▸ Finset.mem_image.2 ⟨0, Finset.mem_Iic.2 le_rfl, Finsupp.single_zero k⟩
    · exact absurd rfl hα
  | succ n ih =>
    obtain ⟨hsupp, hcoeff⟩ := ih
    set P : MvPolynomial (Fin 2) F := ∏ s ∈ Finset.range n, (X k - C (a s))
    rw [Finset.prod_range_succ, mul_sub]; refine ⟨fun α hα ↦ ?_, ?_⟩
    · rcases Finset.mem_union.1 (support_sub _ _ _ hα) with h1 | h2
      · rcases Finset.mem_add.1 (support_mul P (X k) h1) with ⟨β, hβ, γ, hγ, rfl⟩
        rcases Finset.mem_image.1 (hsupp hβ) with ⟨d, hd, rfl⟩
        rw [Finset.mem_singleton.1 (support_monomial_subset hγ)]
        exact Finset.mem_image.2
          ⟨d + 1, Finset.mem_Iic.2 (Nat.succ_le_succ (Finset.mem_Iic.1 hd)),
            by simp [Finsupp.single_add]⟩
      · rw [mul_comm, ← smul_eq_C_mul] at h2
        rcases Finset.mem_image.1 (hsupp (support_smul h2)) with ⟨d, hd, rfl⟩
        exact Finset.mem_image.2
          ⟨d, Finset.mem_Iic.2 (Nat.le_succ_of_le (Finset.mem_Iic.1 hd)), rfl⟩
    · have h1 : (P * X k).coeff (Finsupp.single k (n + 1)) = 1 := by
        rw [X, mul_comm, show Finsupp.single k (n + 1) = Finsupp.single k 1 + Finsupp.single k n
          by rw [← Finsupp.single_add, add_comm], coeff_monomial_mul, one_mul, hcoeff]
      have h2 : (P * C (a n)).coeff (Finsupp.single k (n + 1)) = 0 := by
        rw [mul_comm, coeff_C_mul]; by_contra hne
        rcases Finset.mem_image.1 (hsupp (mem_support_iff.2 (right_ne_zero_of_mul hne))) with
          ⟨d, hd, heq⟩
        have := Finset.mem_Iic.1 hd
        have hdn : d = n + 1 := by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f k) heq
        omega
      rw [coeff_sub, h1, h2, sub_zero]

/-- Support bound in `rectLower (bivarExp i j)` and leading `bivarExp i j`-coefficient
for the bivariate tensor product of linear factors. -/
theorem support_and_coeff_rect_prod {F : Type*} [CommRing F] (i j : ℕ) (ax ay : ℕ → F) :
    ((∏ t ∈ Finset.range j, (X 1 - C (ay t) : MvPolynomial (Fin 2) F)) *
        (∏ s ∈ Finset.range i, (X 0 - C (ax s) : MvPolynomial (Fin 2) F))).support ⊆
      rectLower (bivarExp i j) ∧
    ((∏ t ∈ Finset.range j, (X 1 - C (ay t) : MvPolynomial (Fin 2) F)) *
        (∏ s ∈ Finset.range i, (X 0 - C (ax s) : MvPolynomial (Fin 2) F))).coeff
      (bivarExp i j) = 1 := by
  classical obtain ⟨hsupp1, hcoeff1⟩ := support_prod_X_sub_C (F := F) 1 j ay
  obtain ⟨hsupp0, hcoeff0⟩ := support_prod_X_sub_C (F := F) 0 i ax
  set Py := ∏ t ∈ Finset.range j, (X 1 - C (ay t) : MvPolynomial (Fin 2) F)
  set Px := ∏ s ∈ Finset.range i, (X 0 - C (ax s) : MvPolynomial (Fin 2) F)
  refine ⟨fun α hα ↦ ?_, ?_⟩
  · rcases Finset.mem_add.1 (support_mul Py Px hα) with ⟨β, hβ, γ, hγ, rfl⟩
    rcases Finset.mem_image.1 (hsupp1 hβ) with ⟨dy, hdy, rfl⟩
    rcases Finset.mem_image.1 (hsupp0 hγ) with ⟨dx, hdx, rfl⟩
    exact mem_rectLower_iff_coords.2
      ⟨by simpa using Finset.mem_Iic.1 hdx, by simpa using Finset.mem_Iic.1 hdy⟩
  · rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 1 j, Finsupp.single 0 i), hcoeff1,
      hcoeff0, mul_one]
    · rintro ⟨β, γ⟩ hanti hne; rw [Finset.mem_antidiagonal] at hanti
      by_cases hβ : Py.coeff β = 0; · simp [hβ]
      by_cases hγ : Px.coeff γ = 0; · simp [hγ]
      rcases Finset.mem_image.1 (hsupp1 (mem_support_iff.2 hβ)) with ⟨dy, -, rfl⟩
      rcases Finset.mem_image.1 (hsupp0 (mem_support_iff.2 hγ)) with ⟨dx, -, rfl⟩
      have h0 : dx = i := by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hanti
      have h1 : dy = j := by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hanti
      exact absurd (Prod.ext (h1 ▸ rfl) (h0 ▸ rfl)) hne
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.2 (ext_fin_two.2 ⟨by simp, by simp⟩)) hnot

/-- Any polynomial supported in `rectLower α` with nonzero `α`-coefficient has `m`-degree `α`. -/
theorem degree_of_support_subset_rectLower {F : Type*} [CommSemiring F]
    (m : MonomialOrder (Fin 2)) {p : MvPolynomial (Fin 2) F} {α : Fin 2 →₀ ℕ}
    (hsupp : p.support ⊆ rectLower α) (hcoeff : p.coeff α ≠ 0) : m.degree p = α :=
  m.toSyn.injective (le_antisymm
    (m.degree_le_iff.2 fun _ hβ ↦ m.toSyn_monotone (mem_rectLower.1 (hsupp hβ)))
    (m.le_degree (mem_support_iff.2 hcoeff)))

/-! ### 3. Horizontal Newton polynomials (`\label{phi^x}`) -/

namespace HorizontalIndexing

section Bounds
variable {F : Type*} {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ)

/-- Indexing bounds for `bivarExp i j ∈ rowLowerSet Ξ`. -/
theorem bounds_of_mem_rowLowerSet {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) :
    ∃ hj : j < H.rows.length, i < (H.rowPoints ⟨j, hj⟩).length := by
  obtain ⟨hj, hi⟩ := (H.mem_rowLowerSet_iff (α := bivarExp i j)).1 h
  refine ⟨by simpa using hj, ?_⟩; rw [H.length_rowPoints]; simpa using hi

/-- Membership in `rowLowerSet Ξ` from valid `HorizontalIndexing` bounds. -/
theorem mem_rowLowerSet_of_bounds {i j : ℕ} (hj : j < H.rows.length)
    (hi : i < (H.rowPoints ⟨j, hj⟩).length) : bivarExp i j ∈ rowLowerSet Ξ := by
  rw [H.mem_rowLowerSet_iff]; exact ⟨by simpa using hj, by simpa [H.length_rowPoints] using hi⟩

end Bounds

section Point
variable {F : Type*} [Zero F] {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ)

/-- Indexed point $u_{ij}^x = (x_{ij}, y_{0j})$ attached to `H : HorizontalIndexing Ξ`. -/
def point (i j : ℕ) : Fin 2 → F :=
  if hj : j < H.rows.length then
    if hi : i < (H.rowPoints ⟨j, hj⟩).length then ![(H.rowPoints ⟨j, hj⟩)[i], H.rows[j]]
    else 0
  else 0
/-- Definitional formula for `HorizontalIndexing.point`. -/
theorem point_def (i j : ℕ) :
    H.point i j = if hj : j < H.rows.length then
      if hi : i < (H.rowPoints ⟨j, hj⟩).length then ![(H.rowPoints ⟨j, hj⟩)[i], H.rows[j]]
      else 0
    else 0 := by unfold point; rfl

/-- In-bounds evaluation formula for `HorizontalIndexing.point`. -/
theorem point_apply_of_bounds {i j : ℕ} (hj : j < H.rows.length)
    (hi : i < (H.rowPoints ⟨j, hj⟩).length) :
    H.point i j = ![(H.rowPoints ⟨j, hj⟩)[i], H.rows[j]] := by
  simp only [point_def, hj, hi, ↓reduceDIte]

/-- Ordinates along the same horizontal line $l_j^x$ coincide ($y_{ij} = y_{0j}$). -/
theorem point_one_eq_point_zero_one {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) :
    H.point i j 1 = H.point 0 j 1 := by
  obtain ⟨hj, hi⟩ := H.bounds_of_mem_rowLowerSet h
  obtain ⟨_, hi0⟩ := H.bounds_of_mem_rowLowerSet
    (isLowerSet_rowLowerSet Ξ (bivarExp_le_bivarExp.2 ⟨Nat.zero_le i, le_rfl⟩) h)
  simp [H.point_apply_of_bounds hj hi, H.point_apply_of_bounds hj hi0]

/-- Every indexed point `H.point i j` for `(i, j) ∈ S_x(Ξ)` belongs to `Ξ`. -/
theorem point_mem {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) : H.point i j ∈ Ξ := by
  obtain ⟨hj, hi⟩ := H.bounds_of_mem_rowLowerSet h
  rw [H.point_apply_of_bounds hj hi, ← mem_rowSlice, ← H.mem_rowPoints_iff ⟨j, hj⟩]
  exact List.getElem_mem hi

/-- Distinct indices in `rowLowerSet Ξ` map to distinct points of `Ξ` under `H.point`. -/
theorem point_injOn_rowLowerSet {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : bivarExp i₁ j₁ ∈ rowLowerSet Ξ) (h₂ : bivarExp i₂ j₂ ∈ rowLowerSet Ξ)
    (heq : H.point i₁ j₁ = H.point i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  obtain ⟨hj₁, hi₁⟩ := H.bounds_of_mem_rowLowerSet h₁
  obtain ⟨hj₂, hi₂⟩ := H.bounds_of_mem_rowLowerSet h₂
  rw [H.point_apply_of_bounds hj₁ hi₁, H.point_apply_of_bounds hj₂ hi₂, ext_point_fin_two] at heq
  have hj_eq : j₁ = j₂ := (H.rows_nodup.getElem_inj_iff).1 heq.2
  subst hj_eq; exact ⟨((H.rowPoints_nodup ⟨j₁, hj₁⟩).getElem_inj_iff).1 heq.1, rfl⟩

/-- Bijection `rowLowerSet Ξ ≃ Ξ` induced by `H.point` ($u_{ij}^x$). -/
noncomputable def pointEquivOfRowLowerSet : rowLowerSet Ξ ≃ Ξ :=
  Equiv.ofBijective
    (fun α ↦ ⟨H.point (α.1 0) (α.1 1), H.point_mem (by rw [bivarExp_eta]; exact α.2)⟩)
    ⟨fun α β h ↦ Subtype.ext <| ext_fin_two.2 <|
        H.point_injOn_rowLowerSet (by rw [bivarExp_eta]; exact α.2)
          (by rw [bivarExp_eta]; exact β.2) (congr_arg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨j, hj, hy_eq⟩ := List.mem_iff_getElem.1
          ((H.mem_rows_iff (p 1)).2 (mem_yCoords.2 ⟨p, hp, rfl⟩))
        obtain ⟨i, hi, hx_eq⟩ := List.mem_iff_getElem.1 (by
          rw [H.mem_rowPoints_iff, mem_rowSlice, show ![p 0, H.rows[j]] = p from
            hy_eq ▸ eta_point_fin_two p]; exact hp : p 0 ∈ H.rowPoints ⟨j, hj⟩)
        refine ⟨⟨bivarExp i j, H.mem_rowLowerSet_of_bounds hj hi⟩, Subtype.ext ?_⟩
        change H.point (bivarExp i j 0) (bivarExp i j 1) = p
        rw [bivarExp_zero, bivarExp_one, H.point_apply_of_bounds hj hi]
        exact ext_point_fin_two.2 ⟨hx_eq, hy_eq⟩⟩
/-- Point evaluation formula for `HorizontalIndexing.pointEquivOfRowLowerSet`. -/
@[simp, grind =] theorem coe_pointEquivOfRowLowerSet_apply (α : rowLowerSet Ξ) :
    (H.pointEquivOfRowLowerSet α : Fin 2 → F) = H.point (α.1 0) (α.1 1) := by
  unfold pointEquivOfRowLowerSet; rfl
end Point

section Newton
variable {F : Type*} [Field F] {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ)

/-- Denominator $\prod_{t=0}^{j-1}(y_{0j} - y_{0t}) \prod_{s=0}^{i-1}(x_{ij} - x_{sj})$ of
$\varphi_{ij}^x$. -/
def newtonDenom (i j : ℕ) : F :=
  (∏ t ∈ Finset.range j, (H.point 0 j 1 - H.point 0 t 1)) *
    (∏ s ∈ Finset.range i, (H.point i j 0 - H.point s j 0))
/-- Definitional formula for `HorizontalIndexing.newtonDenom`. -/
theorem newtonDenom_def (i j : ℕ) :
    H.newtonDenom i j = (∏ t ∈ Finset.range j, (H.point 0 j 1 - H.point 0 t 1)) *
      (∏ s ∈ Finset.range i, (H.point i j 0 - H.point s j 0)) := by unfold newtonDenom; rfl
/-- Horizontal Newton normalizing scalar $\varphi_{ij}^x = (\mathrm{newtonDenom}\ i\ j)^{-1}$. -/
def newtonCoeff (i j : ℕ) : F := (H.newtonDenom i j)⁻¹
/-- Definitional formula for `HorizontalIndexing.newtonCoeff`. -/
theorem newtonCoeff_def (i j : ℕ) : H.newtonCoeff i j = (H.newtonDenom i j)⁻¹ := by
  unfold newtonCoeff; rfl

/-- Nonvanishing of `H.newtonDenom i j` for every `(i, j) ∈ S_x(Ξ)`. -/
theorem newtonDenom_ne_zero {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) :
    H.newtonDenom i j ≠ 0 := by
  obtain ⟨hj, hi⟩ := H.bounds_of_mem_rowLowerSet h; rw [newtonDenom_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t ht ↦ ?_)
    (Finset.prod_ne_zero_iff.2 fun s hs ↦ ?_)
  · have ht_lt := Finset.mem_range.1 ht; have ht_row := lt_trans ht_lt hj
    rw [H.point_apply_of_bounds hj (Nat.zero_lt_of_lt hi), H.point_apply_of_bounds ht_row
      (by rw [H.length_rowPoints]; exact H.card_slice_pos ⟨t, ht_row⟩)]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_ne_zero]
    exact fun heq ↦ ht_lt.ne ((H.rows_nodup.getElem_inj_iff).1 heq).symm
  · have hs_lt := Finset.mem_range.1 hs
    rw [H.point_apply_of_bounds hj hi, H.point_apply_of_bounds hj (lt_trans hs_lt hi)]
    simp only [Matrix.cons_val_zero, sub_ne_zero]
    exact fun heq ↦ hs_lt.ne (((H.rowPoints_nodup ⟨j, hj⟩).getElem_inj_iff).1 heq).symm

/-- Nonvanishing of `H.newtonCoeff i j` ($\varphi_{ij}^x \neq 0$) for `(i, j) ∈ S_x(Ξ)`. -/
theorem newtonCoeff_ne_zero {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) :
    H.newtonCoeff i j ≠ 0 := inv_ne_zero (H.newtonDenom_ne_zero h)

/-- Horizontal bivariate Newton polynomial
$\phi_{ij}^x = \varphi_{ij}^x \prod_{t=0}^{j-1}(y - y_{0t}) \prod_{s=0}^{i-1}(x - x_{sj})$. -/
noncomputable def newtonPoly (i j : ℕ) : MvPolynomial (Fin 2) F :=
  C (H.newtonCoeff i j) * ((∏ t ∈ Finset.range j, (X 1 - C (H.point 0 t 1))) *
    (∏ s ∈ Finset.range i, (X 0 - C (H.point s j 0))))
/-- Definitional formula for `HorizontalIndexing.newtonPoly`. -/
theorem newtonPoly_def (i j : ℕ) :
    H.newtonPoly i j =
      C (H.newtonCoeff i j) * ((∏ t ∈ Finset.range j, (X 1 - C (H.point 0 t 1))) *
        (∏ s ∈ Finset.range i, (X 0 - C (H.point s j 0)))) := by unfold newtonPoly; rfl

/-- `H.newtonPoly i j` is supported in `rectLower (bivarExp i j)`. -/
theorem support_newtonPoly_subset (i j : ℕ) :
    (H.newtonPoly i j).support ⊆ rectLower (bivarExp i j) := by
  classical rw [newtonPoly_def, ← smul_eq_C_mul]
  exact support_smul.trans
    (support_and_coeff_rect_prod i j (fun s ↦ H.point s j 0) (fun t ↦ H.point 0 t 1)).1

/-- For `(i, j) ∈ S_x(Ξ)`, `H.newtonPoly i j` lies in `bivarMonomialSubmodule F (rowLowerSet Ξ)`.
-/
theorem newtonPoly_mem_bivarMonomialSubmodule {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) :
    H.newtonPoly i j ∈ bivarMonomialSubmodule F (rowLowerSet Ξ) :=
  mem_bivarMonomialSubmodule_iff.2 <| (H.support_newtonPoly_subset i j).trans
    ((isLowerSet_coe_iff_rectLower_subset.1 (isLowerSet_rowLowerSet Ξ)) (bivarExp i j) h)

/-- Coefficient of `x^i y^j` in `H.newtonPoly i j` equals `H.newtonCoeff i j`. -/
@[simp] theorem coeff_newtonPoly_self (i j : ℕ) :
    (H.newtonPoly i j).coeff (bivarExp i j) = H.newtonCoeff i j := by
  rw [newtonPoly_def, coeff_C_mul,
    (support_and_coeff_rect_prod i j (fun s ↦ H.point s j 0) (fun t ↦ H.point 0 t 1)).2, mul_one]

/-- Nonvanishing of `H.newtonPoly i j` for `(i, j) ∈ S_x(Ξ)`. -/
theorem newtonPoly_ne_zero {i j : ℕ} (h : bivarExp i j ∈ rowLowerSet Ξ) :
    H.newtonPoly i j ≠ 0 := fun h0 ↦
  H.newtonCoeff_ne_zero h (by simpa [h0] using (H.coeff_newtonPoly_self i j).symm)

/-- Leading `m`-degree of `H.newtonPoly i j` equals `bivarExp i j` for `(i, j) ∈ S_x(Ξ)`. -/
@[simp] theorem degree_newtonPoly (m : MonomialOrder (Fin 2)) {i j : ℕ}
    (h : bivarExp i j ∈ rowLowerSet Ξ) : m.degree (H.newtonPoly i j) = bivarExp i j :=
  degree_of_support_subset_rectLower m (H.support_newtonPoly_subset i j)
    (by rw [H.coeff_newtonPoly_self]; exact H.newtonCoeff_ne_zero h)

/-- Kronecker-delta triangularity of $\phi_{ij}^x$ on $S_x(\Xi)$ with respect to
$\prec_{\mathrm{inlex}}$ (`\label{phi^x}`). -/
theorem aeval_newtonPoly_of_bivarInlex_le {i j m' n' : ℕ}
    (hij : bivarExp i j ∈ rowLowerSet Ξ) (hmn : bivarExp m' n' ∈ rowLowerSet Ξ)
    (hle : bivarExp m' n' ≼[bivarInlex] bivarExp i j) :
    aeval (H.point m' n') (H.newtonPoly i j) = if (i, j) = (m', n') then 1 else 0 := by
  rw [bivarInlex_le_iff, bivarExp_one, bivarExp_one, bivarExp_zero, bivarExp_zero] at hle
  rw [newtonPoly_def, map_mul, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    map_prod, map_prod]
  rcases hle with hjn | ⟨rfl, him⟩
  · simp only [show (i, j) ≠ (m', n') from fun heq ↦ hjn.ne (Prod.mk.inj heq).2.symm, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hjn)
      (by simp [H.point_one_eq_point_zero_one hmn]), zero_mul, mul_zero]
  · rcases eq_or_lt_of_le him with rfl | him_lt
    · have hy : (∏ t ∈ Finset.range n', aeval (H.point m' n') (X 1 - C (H.point 0 t 1))) =
          ∏ t ∈ Finset.range n', (H.point 0 n' 1 - H.point 0 t 1) :=
        Finset.prod_congr rfl fun _ _ ↦ by simp [H.point_one_eq_point_zero_one hij]
      have hx : (∏ s ∈ Finset.range m', aeval (H.point m' n') (X 0 - C (H.point s n' 0))) =
          ∏ s ∈ Finset.range m', (H.point m' n' 0 - H.point s n' 0) :=
        Finset.prod_congr rfl fun _ _ ↦ by simp
      simp only [↓reduceIte]
      rw [hy, hx, ← newtonDenom_def, newtonCoeff_def, inv_mul_cancel₀ (H.newtonDenom_ne_zero hij)]
    · simp only [show (i, n') ≠ (m', n') from fun heq ↦ him_lt.ne (Prod.mk.inj heq).1.symm,
        ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_range.2 him_lt) (by simp), mul_zero, mul_zero]

/-- Diagonal evaluation $\phi_{ij}^x(u_{ij}^x) = 1$ for `(i, j) ∈ S_x(Ξ)` (`\label{phi^x}`). -/
@[simp] theorem aeval_newtonPoly_self {i j : ℕ} (hij : bivarExp i j ∈ rowLowerSet Ξ) :
    aeval (H.point i j) (H.newtonPoly i j) = 1 := by
  simpa using H.aeval_newtonPoly_of_bivarInlex_le hij hij le_rfl

/-- Strict off-diagonal vanishing $\phi_{ij}^x(u_{mn}^x) = 0$ for
$(m, n) \prec_{\mathrm{inlex}} (i, j)$ (`\label{phi^x}`). -/
theorem aeval_newtonPoly_of_bivarInlex_lt {i j m' n' : ℕ}
    (hij : bivarExp i j ∈ rowLowerSet Ξ) (hmn : bivarExp m' n' ∈ rowLowerSet Ξ)
    (hlt : bivarExp m' n' ≺[bivarInlex] bivarExp i j) :
    aeval (H.point m' n') (H.newtonPoly i j) = 0 := by
  have hne : (i, j) ≠ (m', n') := by
    intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_irrefl _ hlt
  simpa [hne] using H.aeval_newtonPoly_of_bivarInlex_le hij hmn (le_of_lt hlt)

end Newton
end HorizontalIndexing

/-! ### 4. Vertical Newton polynomials (`\label{phi^y}`) -/

namespace VerticalIndexing

section Bounds
variable {F : Type*} {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ)

/-- Indexing bounds for `bivarExp i j ∈ colLowerSet Ξ`. -/
theorem bounds_of_mem_colLowerSet {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) :
    ∃ hi : i < V.cols.length, j < (V.colPoints ⟨i, hi⟩).length := by
  obtain ⟨hi, hj⟩ := (V.mem_colLowerSet_iff (α := bivarExp i j)).1 h
  refine ⟨by simpa using hi, ?_⟩; rw [V.length_colPoints]; simpa using hj

/-- Membership in `colLowerSet Ξ` from valid `VerticalIndexing` bounds. -/
theorem mem_colLowerSet_of_bounds {i j : ℕ} (hi : i < V.cols.length)
    (hj : j < (V.colPoints ⟨i, hi⟩).length) : bivarExp i j ∈ colLowerSet Ξ := by
  rw [V.mem_colLowerSet_iff]; exact ⟨by simpa using hi, by simpa [V.length_colPoints] using hj⟩

private noncomputable def toSwapHorizontal : HorizontalIndexing (Ξ.map (swapPointEmb' F)) where
  rows := V.cols; rows_nodup := V.cols_nodup
  mem_rows_iff y := by
    rw [V.mem_cols_iff, mem_xCoords, mem_yCoords]
    exact ⟨fun ⟨p, hp, h0⟩ ↦ ⟨swapPointEmb' F p, Finset.mem_map_of_mem _ hp, by simpa using h0⟩,
      fun ⟨q, hq, h1⟩ ↦
        let ⟨p, hp, hpq⟩ := Finset.mem_map.1 hq; ⟨p, hp, by simpa [← hpq] using h1⟩⟩
  rowPoints := V.colPoints; rowPoints_nodup := V.colPoints_nodup
  mem_rowPoints_iff j x := by
    rw [V.mem_colPoints_iff, mem_rowSlice, mem_colSlice, Finset.mem_map]
    refine ⟨fun hp ↦ ⟨![V.cols[j.1], x], hp, ext_point_fin_two.2 ⟨rfl, rfl⟩⟩,
      fun ⟨p, hp, heq⟩ ↦ ?_⟩
    exact (ext_point_fin_two.2 ⟨by simpa using (ext_point_fin_two.1 heq).2,
      by simpa using (ext_point_fin_two.1 heq).1⟩ : p = ![V.cols[j.1], x]) ▸ hp
  antitone_card i j hij := by
    have heq : ∀ k : Fin V.cols.length,
        (rowSlice (Ξ.map (swapPointEmb' F)) V.cols[k.1]).card =
          (colSlice Ξ V.cols[k.1]).card := fun k ↦ by
      classical congr 1; ext x; rw [mem_rowSlice, mem_colSlice, Finset.mem_map]
      refine ⟨fun ⟨p, hp, heq'⟩ ↦ ?_,
        fun hp ↦ ⟨![V.cols[k.1], x], hp, ext_point_fin_two.2 ⟨rfl, rfl⟩⟩⟩
      exact (ext_point_fin_two.2 ⟨by simpa using (ext_point_fin_two.1 heq').2,
        by simpa using (ext_point_fin_two.1 heq').1⟩ : p = ![V.cols[k.1], x]) ▸ hp
    simpa [heq] using V.antitone_card hij

private lemma mem_colLowerSet_iff_swap_mem_rowLowerSet (V : VerticalIndexing Ξ)
    {α : Fin 2 →₀ ℕ} :
    α ∈ colLowerSet Ξ ↔ swapExpEquiv α ∈ rowLowerSet (Ξ.map (swapPointEmb' F)) := by
  rw [V.mem_colLowerSet_iff, V.toSwapHorizontal.mem_rowLowerSet_iff]
  simp only [swapExpEquiv_zero, swapExpEquiv_one]
  refine ⟨fun ⟨hi, hj⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hj⟩ ↦ ⟨hi, ?_⟩⟩
  · rw [← V.toSwapHorizontal.length_rowPoints ⟨α 0, hi⟩]
    change α 1 < (V.colPoints ⟨α 0, hi⟩).length; rwa [V.length_colPoints]
  · rw [← V.length_colPoints ⟨α 0, hi⟩]
    change α 1 < (V.toSwapHorizontal.rowPoints ⟨α 0, hi⟩).length
    rwa [V.toSwapHorizontal.length_rowPoints]

end Bounds

section Point
variable {F : Type*} [Zero F] {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ)

/-- Indexed point $u_{ij}^y = (x_{i0}, y_{ij})$ attached to `V : VerticalIndexing Ξ`. -/
def point (i j : ℕ) : Fin 2 → F :=
  if hi : i < V.cols.length then
    if hj : j < (V.colPoints ⟨i, hi⟩).length then ![V.cols[i], (V.colPoints ⟨i, hi⟩)[j]] else 0
  else 0
/-- Definitional formula for `VerticalIndexing.point`. -/
theorem point_def (i j : ℕ) :
    V.point i j = if hi : i < V.cols.length then
      if hj : j < (V.colPoints ⟨i, hi⟩).length then ![V.cols[i], (V.colPoints ⟨i, hi⟩)[j]] else 0
    else 0 := by unfold point; rfl
private lemma point_eq_swap_toSwapHorizontal (i j : ℕ) :
    V.point i j = swapPointEmb' F (V.toSwapHorizontal.point j i) := by
  rw [point_def, HorizontalIndexing.point_def]; unfold toSwapHorizontal
  split_ifs <;> ext k <;> fin_cases k <;> rfl

/-- In-bounds evaluation formula for `VerticalIndexing.point`. -/
theorem point_apply_of_bounds {i j : ℕ} (hi : i < V.cols.length)
    (hj : j < (V.colPoints ⟨i, hi⟩).length) :
    V.point i j = ![V.cols[i], (V.colPoints ⟨i, hi⟩)[j]] := by
  simp only [point_def, hi, hj, ↓reduceDIte]

/-- Abscissae along the same vertical line $l_i^y$ coincide ($x_{ij} = x_{i0}$). -/
theorem point_zero_eq_point_zero_right {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) :
    V.point i j 0 = V.point i 0 0 := by
  simpa [V.point_eq_swap_toSwapHorizontal] using V.toSwapHorizontal.point_one_eq_point_zero_one
    (by simpa using (V.mem_colLowerSet_iff_swap_mem_rowLowerSet (α := bivarExp i j)).1 h)

/-- Every indexed point `V.point i j` for `(i, j) ∈ S_y(Ξ)` belongs to `Ξ`. -/
theorem point_mem {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) : V.point i j ∈ Ξ := by
  obtain ⟨hi, hj⟩ := V.bounds_of_mem_colLowerSet h
  rw [V.point_apply_of_bounds hi hj, ← mem_colSlice, ← V.mem_colPoints_iff ⟨i, hi⟩]
  exact List.getElem_mem hj

/-- Distinct indices in `colLowerSet Ξ` map to distinct points of `Ξ` under `V.point`. -/
theorem point_injOn_colLowerSet {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : bivarExp i₁ j₁ ∈ colLowerSet Ξ) (h₂ : bivarExp i₂ j₂ ∈ colLowerSet Ξ)
    (heq : V.point i₁ j₁ = V.point i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  obtain ⟨hi₁, hj₁⟩ := V.bounds_of_mem_colLowerSet h₁
  obtain ⟨hi₂, hj₂⟩ := V.bounds_of_mem_colLowerSet h₂
  rw [V.point_apply_of_bounds hi₁ hj₁, V.point_apply_of_bounds hi₂ hj₂, ext_point_fin_two] at heq
  have hi_eq : i₁ = i₂ := (V.cols_nodup.getElem_inj_iff).1 heq.1
  subst hi_eq; exact ⟨rfl, ((V.colPoints_nodup ⟨i₁, hi₁⟩).getElem_inj_iff).1 heq.2⟩

/-- Bijection `colLowerSet Ξ ≃ Ξ` induced by `V.point` ($u_{ij}^y$). -/
noncomputable def pointEquivOfColLowerSet : colLowerSet Ξ ≃ Ξ :=
  Equiv.ofBijective
    (fun α ↦ ⟨V.point (α.1 0) (α.1 1), V.point_mem (by rw [bivarExp_eta]; exact α.2)⟩)
    ⟨fun α β h ↦ Subtype.ext <| ext_fin_two.2 <|
        V.point_injOn_colLowerSet (by rw [bivarExp_eta]; exact α.2)
          (by rw [bivarExp_eta]; exact β.2) (congr_arg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, hi, hx_eq⟩ := List.mem_iff_getElem.1
          ((V.mem_cols_iff (p 0)).2 (mem_xCoords.2 ⟨p, hp, rfl⟩))
        obtain ⟨j, hj, hy_eq⟩ := List.mem_iff_getElem.1 (by
          rw [V.mem_colPoints_iff, mem_colSlice, show ![V.cols[i], p 1] = p from
            hx_eq ▸ eta_point_fin_two p]; exact hp : p 1 ∈ V.colPoints ⟨i, hi⟩)
        refine ⟨⟨bivarExp i j, V.mem_colLowerSet_of_bounds hi hj⟩, Subtype.ext ?_⟩
        change V.point (bivarExp i j 0) (bivarExp i j 1) = p
        rw [bivarExp_zero, bivarExp_one, V.point_apply_of_bounds hi hj]
        exact ext_point_fin_two.2 ⟨hx_eq, hy_eq⟩⟩
/-- Point evaluation formula for `VerticalIndexing.pointEquivOfColLowerSet`. -/
@[simp, grind =] theorem coe_pointEquivOfColLowerSet_apply (α : colLowerSet Ξ) :
    (V.pointEquivOfColLowerSet α : Fin 2 → F) = V.point (α.1 0) (α.1 1) := by
  unfold pointEquivOfColLowerSet; rfl
end Point

section Newton
variable {F : Type*} [Field F] {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ)

/-- Denominator $\prod_{s=0}^{i-1}(x_{i0} - x_{s0}) \prod_{t=0}^{j-1}(y_{ij} - y_{it})$ of
$\varphi_{ij}^y$. -/
def newtonDenom (i j : ℕ) : F :=
  (∏ s ∈ Finset.range i, (V.point i 0 0 - V.point s 0 0)) *
    (∏ t ∈ Finset.range j, (V.point i j 1 - V.point i t 1))
/-- Definitional formula for `VerticalIndexing.newtonDenom`. -/
theorem newtonDenom_def (i j : ℕ) :
    V.newtonDenom i j = (∏ s ∈ Finset.range i, (V.point i 0 0 - V.point s 0 0)) *
      (∏ t ∈ Finset.range j, (V.point i j 1 - V.point i t 1)) := by unfold newtonDenom; rfl
/-- Vertical Newton normalizing scalar $\varphi_{ij}^y = (\mathrm{newtonDenom}\ i\ j)^{-1}$. -/
def newtonCoeff (i j : ℕ) : F := (V.newtonDenom i j)⁻¹
/-- Definitional formula for `VerticalIndexing.newtonCoeff`. -/
theorem newtonCoeff_def (i j : ℕ) : V.newtonCoeff i j = (V.newtonDenom i j)⁻¹ := by
  unfold newtonCoeff; rfl
private lemma newtonDenom_eq_toSwapHorizontal (i j : ℕ) :
    V.newtonDenom i j = V.toSwapHorizontal.newtonDenom j i := by
  simp [newtonDenom_def, HorizontalIndexing.newtonDenom_def, V.point_eq_swap_toSwapHorizontal]

/-- Nonvanishing of `V.newtonDenom i j` for every `(i, j) ∈ S_y(Ξ)`. -/
theorem newtonDenom_ne_zero {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) :
    V.newtonDenom i j ≠ 0 := by
  rw [V.newtonDenom_eq_toSwapHorizontal]; exact V.toSwapHorizontal.newtonDenom_ne_zero
    (by simpa using (V.mem_colLowerSet_iff_swap_mem_rowLowerSet (α := bivarExp i j)).1 h)

/-- Nonvanishing of `V.newtonCoeff i j` ($\varphi_{ij}^y \neq 0$) for `(i, j) ∈ S_y(Ξ)`. -/
theorem newtonCoeff_ne_zero {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) :
    V.newtonCoeff i j ≠ 0 := inv_ne_zero (V.newtonDenom_ne_zero h)

/-- Vertical bivariate Newton polynomial
$\phi_{ij}^y = \varphi_{ij}^y \prod_{s=0}^{i-1}(x - x_{s0}) \prod_{t=0}^{j-1}(y - y_{it})$. -/
noncomputable def newtonPoly (i j : ℕ) : MvPolynomial (Fin 2) F :=
  C (V.newtonCoeff i j) * ((∏ s ∈ Finset.range i, (X 0 - C (V.point s 0 0))) *
    (∏ t ∈ Finset.range j, (X 1 - C (V.point i t 1))))
/-- Definitional formula for `VerticalIndexing.newtonPoly`. -/
theorem newtonPoly_def (i j : ℕ) :
    V.newtonPoly i j =
      C (V.newtonCoeff i j) * ((∏ s ∈ Finset.range i, (X 0 - C (V.point s 0 0))) *
        (∏ t ∈ Finset.range j, (X 1 - C (V.point i t 1)))) := by unfold newtonPoly; rfl
private lemma newtonPoly_eq_rename_toSwapHorizontal (i j : ℕ) :
    V.newtonPoly i j = rename (Equiv.swap (0 : Fin 2) 1) (V.toSwapHorizontal.newtonPoly j i) := by
  simp [newtonPoly_def, HorizontalIndexing.newtonPoly_def, newtonCoeff_def,
    HorizontalIndexing.newtonCoeff_def, V.newtonDenom_eq_toSwapHorizontal,
    V.point_eq_swap_toSwapHorizontal]

/-- `V.newtonPoly i j` is supported in `rectLower (bivarExp i j)`. -/
theorem support_newtonPoly_subset (i j : ℕ) :
    (V.newtonPoly i j).support ⊆ rectLower (bivarExp i j) := by
  classical rw [newtonPoly_def, mul_comm (∏ s ∈ Finset.range i, _) (∏ t ∈ Finset.range j, _),
    ← smul_eq_C_mul]
  exact support_smul.trans
    (support_and_coeff_rect_prod i j (fun s ↦ V.point s 0 0) (fun t ↦ V.point i t 1)).1

/-- For `(i, j) ∈ S_y(Ξ)`, `V.newtonPoly i j` lies in `bivarMonomialSubmodule F (colLowerSet Ξ)`.
-/
theorem newtonPoly_mem_bivarMonomialSubmodule {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) :
    V.newtonPoly i j ∈ bivarMonomialSubmodule F (colLowerSet Ξ) :=
  mem_bivarMonomialSubmodule_iff.2 <| (V.support_newtonPoly_subset i j).trans
    ((isLowerSet_coe_iff_rectLower_subset.1 (isLowerSet_colLowerSet Ξ)) (bivarExp i j) h)

/-- Coefficient of `x^i y^j` in `V.newtonPoly i j` equals `V.newtonCoeff i j`. -/
@[simp] theorem coeff_newtonPoly_self (i j : ℕ) :
    (V.newtonPoly i j).coeff (bivarExp i j) = V.newtonCoeff i j := by
  rw [newtonPoly_def, mul_comm (∏ s ∈ Finset.range i, _) (∏ t ∈ Finset.range j, _), coeff_C_mul,
    (support_and_coeff_rect_prod i j (fun s ↦ V.point s 0 0) (fun t ↦ V.point i t 1)).2, mul_one]

/-- Nonvanishing of `V.newtonPoly i j` for `(i, j) ∈ S_y(Ξ)`. -/
theorem newtonPoly_ne_zero {i j : ℕ} (h : bivarExp i j ∈ colLowerSet Ξ) :
    V.newtonPoly i j ≠ 0 := fun h0 ↦
  V.newtonCoeff_ne_zero h (by simpa [h0] using (V.coeff_newtonPoly_self i j).symm)

/-- Leading `m`-degree of `V.newtonPoly i j` equals `bivarExp i j` for `(i, j) ∈ S_y(Ξ)`. -/
@[simp] theorem degree_newtonPoly (m : MonomialOrder (Fin 2)) {i j : ℕ}
    (h : bivarExp i j ∈ colLowerSet Ξ) : m.degree (V.newtonPoly i j) = bivarExp i j :=
  degree_of_support_subset_rectLower m (V.support_newtonPoly_subset i j)
    (by rw [V.coeff_newtonPoly_self]; exact V.newtonCoeff_ne_zero h)

/-- Kronecker-delta triangularity of $\phi_{ij}^y$ on $S_y(\Xi)$ with respect to
$\prec_{\mathrm{lex}}$ (`\label{phi^y}`). -/
theorem aeval_newtonPoly_of_bivarLex_le {i j m' n' : ℕ}
    (hij : bivarExp i j ∈ colLowerSet Ξ) (hmn : bivarExp m' n' ∈ colLowerSet Ξ)
    (hle : bivarExp m' n' ≼[bivarLex] bivarExp i j) :
    aeval (V.point m' n') (V.newtonPoly i j) = if (i, j) = (m', n') then 1 else 0 := by
  have haev : aeval (V.point m' n') (V.newtonPoly i j) =
      aeval (V.toSwapHorizontal.point n' m') (V.toSwapHorizontal.newtonPoly j i) := by
    rw [V.newtonPoly_eq_rename_toSwapHorizontal, aeval_rename, V.point_eq_swap_toSwapHorizontal]
    congr 1; ext k; fin_cases k <;> simp
  rw [haev, V.toSwapHorizontal.aeval_newtonPoly_of_bivarInlex_le
    (by simpa using (V.mem_colLowerSet_iff_swap_mem_rowLowerSet (α := bivarExp i j)).1 hij)
    (by simpa using (V.mem_colLowerSet_iff_swap_mem_rowLowerSet (α := bivarExp m' n')).1 hmn)
    (by simpa using (bivarInlex_le_iff_swap_bivarLex
      (α := bivarExp n' m') (β := bivarExp j i)).2 (by simpa using hle))]
  simp [show ((j, i) = (n', m')) ↔ ((i, j) = (m', n')) by simp [Prod.mk.injEq, and_comm]]

/-- Diagonal evaluation $\phi_{ij}^y(u_{ij}^y) = 1$ for `(i, j) ∈ S_y(Ξ)` (`\label{phi^y}`). -/
@[simp] theorem aeval_newtonPoly_self {i j : ℕ} (hij : bivarExp i j ∈ colLowerSet Ξ) :
    aeval (V.point i j) (V.newtonPoly i j) = 1 := by
  simpa using V.aeval_newtonPoly_of_bivarLex_le hij hij le_rfl

/-- Strict off-diagonal vanishing $\phi_{ij}^y(u_{mn}^y) = 0$ for
$(m, n) \prec_{\mathrm{lex}} (i, j)$ (`\label{phi^y}`). -/
theorem aeval_newtonPoly_of_bivarLex_lt {i j m' n' : ℕ}
    (hij : bivarExp i j ∈ colLowerSet Ξ) (hmn : bivarExp m' n' ∈ colLowerSet Ξ)
    (hlt : bivarExp m' n' ≺[bivarLex] bivarExp i j) :
    aeval (V.point m' n') (V.newtonPoly i j) = 0 := by
  have hne : (i, j) ≠ (m', n') := by
    intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_irrefl _ hlt
  simpa [hne] using V.aeval_newtonPoly_of_bivarLex_le hij hmn (le_of_lt hlt)

end Newton
end VerticalIndexing

end Papers.arxiv_1001_1186
