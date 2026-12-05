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
public import «Papers».arxiv_1005_5506.InnerAutGroup

/-!
# Automorphism Reduction Lemmas and Normality of `Inn(ℒ)`

This module establishes the maximal-ideal characterization from Section 1 and the technical
lemmas, inner reductions, outer decompositions, and normality of `Inn(ℒ)` from Section 3 of
`arXiv:1005.5506v2` (`main.tex`, lines 690–875, 927–1077) under standard Lean axioms:

* `subspaceY`, `idealI_isMaximal`, and `idealI_unique_maximal_iff`: exact condition
  `¬ (μ = 0 ∧ λ = -3)` for `idealI` to be the unique maximal ideal (Formalization note 1
  companion).
* `wittAutOfLieEquiv`: induced automorphism of `WittAlg` from any
  `σ : Aut(TwistedDeformSV lam mu)`.
* `lemma5`: action of an arbitrary automorphism on `{L_n, Y_n, M_n}` (Lemma 3.1).
* `unipotentLinearMap` and `lemma9`: explicit form of unipotent automorphisms fixing
  `L_n, Y_n, M_n` modulo `idealI` at `μ = 0` (Lemma 3.2), proved via `recurrence_fbar_g_mu_zero`
  and `recurrence_f_quad_mu_zero`.
* `exists_inn_mul_fix_L0`: inner-automorphism reduction sending `σ(L_0)` to `ε L_0` (avoiding
  both the missing quadratic term in Eq. (3.28) and the unproved diagonalizability claim on
  line 943 of the source).
* `aut_decomp_of_mu_ne_zero`, `aut_decomp_of_mu_eq_zero` (with explicit subcase lemmas),
  `innSubgroup_normal_of_mu_eq_zero`, and `innSubgroup_normal`.

## Main declarations

* `Papers.arxiv_1005_5506.TwistedDeformSV.subspaceY`
* `Papers.arxiv_1005_5506.TwistedDeformSV.idealI_isMaximal`, `idealI_unique_maximal_iff`
* `Papers.arxiv_1005_5506.TwistedDeformSV.wittAutOfLieEquiv`
* `Papers.arxiv_1005_5506.TwistedDeformSV.lemma5`
* `Papers.arxiv_1005_5506.TwistedDeformSV.unipotentLinearMap`, `lemma9`
* `Papers.arxiv_1005_5506.TwistedDeformSV.exists_inn_mul_fix_L0`
* `Papers.arxiv_1005_5506.TwistedDeformSV.aut_decomp_of_mu_ne_zero`, `aut_decomp_of_mu_eq_zero`
* `Papers.arxiv_1005_5506.TwistedDeformSV.innSubgroup_normal_of_mu_eq_zero`,
  `innSubgroup_normal`

## Source correspondence

* Section 1 (`arXiv:1005.5506v2`, `main.tex`, lines 89–93): $\mathcal{Y}$ and maximal ideals of
  $\mathscr{L}$.
* Section 3 (`arXiv:1005.5506v2`, `main.tex`, lines 690–875, 927–1077): Lemma 3.1 (`lemma5`),
  Lemma 3.2 (`lemma9`), inner reduction, and normality of $\mathrm{Inn}(\mathscr{L})$.

## Formalization notes

* Proof of Theorem 3.4 (Eq. (3.28), line 933) omits the quadratic commutator when eliminating
  $Y_i$ and $M_j$ simultaneously; `exists_inn_mul_fix_L0` applies `expAdI` sequentially to the
  $Y$-part and $M$-part and eliminates $(b_0, c_0)$ directly via the bracket with $Y_1$ and $L_1$
  when $\mu = 0$ and via `expAdI` when $\mu \neq 0$.
* Proof of Theorem 3.4 (Eq. (3.33) and $\bar{\theta}$, lines 1005–1014) scales $\bar{\theta}$
  without $\epsilon$-twist when $\epsilon = -1$; `aut_decomp_of_mu_eq_zero` uses
  `phiAut lam 0 (alpha ^ (eps : ℤ)) 1`.
-/

public section

open scoped Papers.arxiv_1005_5506

namespace Papers.arxiv_1005_5506

namespace TwistedDeformSV

open scoped BigOperators
open Finsupp

/-! ### 0. The `Y`-subspace and shared finite-sum/ideal helpers -/

section Helpers

/-- The subspace `𝒴 = ⨁_{n ∈ ℤ} ℂ Y_n` consisting of elements with vanishing `L` and `M`
components. -/
def subspaceY (lam mu : ℂ) : Submodule ℂ (TwistedDeformSV lam mu) where
  carrier := {x | x.l = 0 ∧ x.m = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun {a b} ha hb ↦ by
    change a.l = 0 ∧ a.m = 0 at ha; change b.l = 0 ∧ b.m = 0 at hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' := fun c {a} ha ↦ by
    change a.l = 0 ∧ a.m = 0 at ha
    exact ⟨by simp [ha.1], by simp [ha.2]⟩

@[simp, grind =]
lemma mem_subspaceY_iff {lam mu : ℂ} {x : TwistedDeformSV lam mu} :
    x ∈ subspaceY lam mu ↔ x.l = 0 ∧ x.m = 0 :=
  Iff.rfl

private lemma lie_idealI_idealM {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealM lam mu) : ⁅u, v⁆ = 0 := by
  rw [← lie_skew u v, lie_idealM_idealI hv hu, neg_zero]

private lemma lie_mem_left_ideal {lam mu : ℂ} {J : LieIdeal ℂ (TwistedDeformSV lam mu)}
    {x : TwistedDeformSV lam mu} (hx : x ∈ J) (v : TwistedDeformSV lam mu) : ⁅x, v⁆ ∈ J := by
  rw [← lie_skew x v]
  exact J.neg_mem (J.lie_mem hx)

private lemma bracket_idealI_y_eq_zero {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealI lam mu) : ⁅u, v⁆.y = 0 :=
  (mem_idealM_iff.mp (lie_idealI_idealI_mem_idealM hu hv)).2

private lemma finset_sum_y {lam mu : ℂ} (t : Finset ℤ) (f : ℤ → TwistedDeformSV lam mu)
    (k : ℤ) : (∑ n ∈ t, f n).y k = ∑ n ∈ t, (f n).y k :=
  Finset.induction_on t (by simp) fun a t ha ih ↦ by simp [Finset.sum_insert ha, ih]

private lemma finset_sum_m {lam mu : ℂ} (t : Finset ℤ) (f : ℤ → TwistedDeformSV lam mu)
    (k : ℤ) : (∑ n ∈ t, f n).m k = ∑ n ∈ t, (f n).m k :=
  Finset.induction_on t (by simp) fun a t ha ih ↦ by simp [Finset.sum_insert ha, ih]

private lemma sum_smul_basisY_y {lam mu : ℂ} (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisY lam mu j).y k = if k ∈ s then c k else 0 := by
  classical
  rw [finset_sum_y]
  simp only [smul_y, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisY_y,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s k c

private lemma sum_smul_basisM_m {lam mu : ℂ} (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ s, c j • basisM lam mu j).m k = if k ∈ s then c k else 0 := by
  classical
  rw [finset_sum_m]
  simp only [smul_m, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, basisM_m,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s k c

private lemma lie_basisL_zero_subspaceY_m {lam mu : ℂ} {x : TwistedDeformSV lam mu}
    (hx : x ∈ subspaceY lam mu) (k : ℤ) : ⁅basisL lam mu 0, x⁆.m k = 0 := by
  rw [mem_subspaceY_iff] at hx
  rw [lie_m_apply, hx.2]; simp

private lemma eq_eps_basisL_zero_add {lam mu : ℂ} (eps : ℤˣ)
    {x : TwistedDeformSV lam mu} (hl : x.l = Finsupp.single 0 (eps : ℂ)) :
    x = (eps : ℂ) • basisL lam mu 0 + (⟨0, x.y, x.m⟩ : TwistedDeformSV lam mu) := by
  ext k <;> simp [hl]

private lemma eq_top_of_idealI_le_and_map_top {lam mu : ℂ}
    {K : LieIdeal ℂ (TwistedDeformSV lam mu)}
    (hI : idealI lam mu ≤ K) (hmap : K.map (projWitt (lam := lam) (mu := mu)) = ⊤) :
    K = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmem : projWitt x ∈ K.map (projWitt (lam := lam) (mu := mu)) :=
    hmap ▸ LieSubmodule.mem_top _
  obtain ⟨⟨u, huK⟩, hu_eq⟩ := LieIdeal.mem_map_of_surjective projWitt_surjective hmem
  have hdiff_ker : x - u ∈ (projWitt (lam := lam) (mu := mu)).ker := by
    rw [LieHom.mem_ker, map_sub, hu_eq, sub_self]
  have hxK := K.add_mem (hI ((ker_projWitt (lam := lam) (mu := mu)) ▸ hdiff_ker)) huK
  rwa [sub_add_cancel] at hxK

private lemma units_eq_of_L0_eq {lam mu : ℂ} {eps' eps : ℤˣ} {alpha' : ℂˣ}
    {y' m' r : TwistedDeformSV lam mu}
    (h : ((eps' : ℂ) * (alpha' : ℂ) ^ (0 : ℤ)) • basisL lam mu ((eps' : ℤ) * 0) + y' + m' =
      (eps : ℂ) • basisL lam mu 0 + r)
    (hy' : y'.l = 0) (hm' : m'.l = 0) (hr : r.l = 0) : eps' = eps := by
  ext
  have h0 := congrArg (fun u : TwistedDeformSV lam mu ↦ u.l 0) h
  have h0' : ((eps' : ℤ) : ℂ) = ((eps : ℤ) : ℂ) := by simpa [hy', hm', hr] using h0
  exact Int.cast_injective h0'

end Helpers

/-! ### 1. Maximal ideal characterization (`Witt.lean` companion) -/

section MaximalIdeal

lemma idealI_ne_top (lam mu : ℂ) : idealI lam mu ≠ ⊤ := fun htop ↦
  basisL_notMem_idealI 0 (htop ▸ LieSubmodule.mem_top _)

/-- `idealI lam mu` is a maximal Lie ideal of `TwistedDeformSV lam mu` for all `(lam, mu)`. -/
lemma idealI_isMaximal (lam mu : ℂ) :
    ∀ K : LieIdeal ℂ (TwistedDeformSV lam mu), idealI lam mu < K → K = ⊤ := by
  intro K hK
  obtain ⟨w, hwK, hwI⟩ := IsConcreteLE.exists_of_lt hK
  have hmap_ne : K.map (projWitt (lam := lam) (mu := mu)) ≠ ⊥ := by
    intro hbot
    apply hwI
    have hmem : projWitt w ∈ (⊥ : LieIdeal ℂ WittAlg) := hbot ▸ LieIdeal.mem_map hwK
    rwa [LieSubmodule.mem_bot, ← LieHom.mem_ker, ker_projWitt] at hmem
  exact eq_top_of_idealI_le_and_map_top hK.le (WittAlg.eq_top_of_ideal_ne_bot _ hmap_ne)

/-- Under `ValidParams lam mu`, `idealI lam mu` is the unique maximal Lie ideal of
`TwistedDeformSV lam mu` if and only if `¬ (mu = 0 ∧ lam = -3)`. -/
lemma idealI_unique_maximal_iff {lam mu : ℂ} (hValid : ValidParams lam mu) :
    (∀ J : LieIdeal ℂ (TwistedDeformSV lam mu),
      J ≠ ⊤ → (∀ K, J < K → K = ⊤) → J = idealI lam mu) ↔ ¬ (mu = 0 ∧ lam = -3) := by
  constructor
  · rintro h ⟨rfl, rfl⟩
    obtain ⟨J, hJ_ne, hJ_max, hJ_I⟩ := idealI_not_unique_maximal_at_negThree_zero.2
    exact hJ_I (h J hJ_ne hJ_max)
  · intro hnot J hJ_ne hJ_max
    by_contra hJI
    have hnot_le : ¬ J ≤ idealI lam mu := fun hle ↦
      idealI_ne_top lam mu (hJ_max _ (lt_of_le_of_ne hle hJI))
    have hmap_ne : J.map (projWitt (lam := lam) (mu := mu)) ≠ ⊥ := by
      intro hbot
      apply hnot_le
      intro u huJ
      have hu0 : projWitt u ∈ (⊥ : LieIdeal ℂ WittAlg) := hbot ▸ LieIdeal.mem_map huJ
      rwa [LieSubmodule.mem_bot, ← LieHom.mem_ker, ker_projWitt] at hu0
    have hmap_top := WittAlg.eq_top_of_ideal_ne_bot _ hmap_ne
    have hex_basis : ∀ n : ℤ, ∃ x ∈ J, x.l = Finsupp.single n 1 := by
      intro n
      have hmem : WittAlg.basis n ∈ J.map (projWitt (lam := lam) (mu := mu)) :=
        hmap_top ▸ LieSubmodule.mem_top _
      obtain ⟨⟨x, hxJ⟩, hxeq⟩ := LieIdeal.mem_map_of_surjective projWitt_surjective hmem
      refine ⟨x, hxJ, ?_⟩
      simpa [projWitt_apply, WittAlg.basis_coeffs] using congrArg WittAlg.coeffs hxeq
    obtain ⟨x₀, hx₀J, hx₀l⟩ := hex_basis 0
    let y₀ : TwistedDeformSV lam mu := ⟨0, x₀.y, 0⟩
    let m₀ : TwistedDeformSV lam mu := ⟨0, 0, x₀.m⟩
    have hy₀I : y₀ ∈ idealI lam mu := mem_idealI_iff.mpr rfl
    have hm₀M : m₀ ∈ idealM lam mu := mem_idealM_iff.mpr ⟨rfl, rfl⟩
    have hx₀_eq : x₀ = basisL lam mu 0 + y₀ + m₀ := by ext k <;> simp [hx₀l, y₀, m₀]
    have hM_ne : ∀ k : ℤ, k ≠ 0 → basisM lam mu k ∈ J := by
      intro k hk
      have hbr := lie_mem_left_ideal hx₀J (basisM lam mu k)
      rw [hx₀_eq, add_lie, add_lie, lie_idealI_idealM hy₀I (basisM_mem_idealM k),
        lie_idealM_idealI hm₀M (basisM_mem_idealI k), add_zero, add_zero, lie_basisL_basisM,
        Int.cast_zero, mul_zero, sub_zero, zero_add] at hbr
      have hsm := J.smul_mem (((k : ℂ) + 2 * mu)⁻¹) hbr
      rwa [smul_smul, inv_mul_cancel₀ (hValid.add_two_mu_ne_zero hk), one_smul] at hsm
    have hy₀_eq : y₀ = ∑ i ∈ x₀.y.support, x₀.y i • basisY lam mu i := by
      conv_lhs => rw [eq_sum_basis y₀]
      simp [y₀]
    have hbracket_y₀ : ∀ k : ℤ, ⁅y₀, basisY lam mu k⁆ =
        ∑ i ∈ x₀.y.support, (x₀.y i * ((k - i : ℤ) : ℂ)) • basisM lam mu (i + k) := fun k ↦ by
      conv_lhs => rw [hy₀_eq, sum_lie]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_lie, lie_basisY_basisY, smul_smul]
    let N : ℤ := 1 + ∑ i ∈ x₀.y.support, (i.natAbs : ℤ)
    have hsum_nn : 0 ≤ ∑ i ∈ x₀.y.support, (i.natAbs : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hN_bound : ∀ i ∈ x₀.y.support, (i.natAbs : ℤ) < N := fun i hi ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg j.natAbs) hi
      omega
    have hY_big : ∀ k : ℤ, k ≠ 0 → (∀ i ∈ x₀.y.support, i + k ≠ 0) →
        basisY lam mu k ∈ J := by
      intro k hk hnozero
      have hbr := lie_mem_left_ideal hx₀J (basisY lam mu k)
      rw [hx₀_eq, add_lie, add_lie, lie_idealM_idealI hm₀M (basisY_mem_idealI k), add_zero,
        lie_basisL_basisY, Int.cast_zero, mul_zero, sub_zero, zero_add] at hbr
      have herr : ⁅y₀, basisY lam mu k⁆ ∈ J := by
        rw [hbracket_y₀ k]
        exact J.sum_mem fun i hi ↦ J.smul_mem _ (hM_ne (i + k) (hnozero i hi))
      have hsub : ((k : ℂ) + mu) • basisY lam mu k ∈ J := by simpa using J.sub_mem hbr herr
      have hsm := J.smul_mem (((k : ℂ) + mu)⁻¹) hsub
      rwa [smul_smul, inv_mul_cancel₀ (hValid.add_mu_ne_zero hk), one_smul] at hsm
    have hYN := hY_big N (by omega) fun i hi ↦ by have hb := hN_bound i hi; omega
    have hYnegN := hY_big (-N) (by omega) fun i hi ↦ by have hb := hN_bound i hi; omega
    have hM0 : basisM lam mu 0 ∈ J := by
      have hbr := J.lie_mem (x := basisY lam mu (-N)) hYN
      rw [lie_basisY_basisY, neg_add_cancel] at hbr
      have hnz : (((N - -N : ℤ) : ℂ)) ≠ 0 := by
        push_cast; rw [show (N : ℂ) - -(N : ℂ) = 2 * N by ring]
        exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (by omega))
      have hsm := J.smul_mem ((((N - -N : ℤ) : ℂ))⁻¹) hbr
      rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
    have hM_all : ∀ k : ℤ, basisM lam mu k ∈ J := fun k ↦
      if hk : k = 0 then hk ▸ hM0 else hM_ne k hk
    have hidealM_le : idealM lam mu ≤ J := fun u hu ↦ by
      rw [mem_idealM_iff] at hu
      have hu_eq := eq_sum_basis u
      rw [hu.1, hu.2] at hu_eq
      simp only [Finsupp.support_zero, Finset.sum_empty, zero_add] at hu_eq
      rw [hu_eq]; exact J.sum_mem fun k _ ↦ J.smul_mem _ (hM_all k)
    have hY_ne : ∀ k : ℤ, k ≠ 0 → basisY lam mu k ∈ J := by
      intro k hk
      have hbr := lie_mem_left_ideal hx₀J (basisY lam mu k)
      rw [hx₀_eq, add_lie, add_lie, lie_idealM_idealI hm₀M (basisY_mem_idealI k), add_zero,
        lie_basisL_basisY, Int.cast_zero, mul_zero, sub_zero, zero_add] at hbr
      have herr := hidealM_le (lie_idealI_idealI_mem_idealM hy₀I (basisY_mem_idealI k))
      have hsub : ((k : ℂ) + mu) • basisY lam mu k ∈ J := by simpa using J.sub_mem hbr herr
      have hsm := J.smul_mem (((k : ℂ) + mu)⁻¹) hsub
      rwa [smul_smul, inv_mul_cancel₀ (hValid.add_mu_ne_zero hk), one_smul] at hsm
    have hY0 : basisY lam mu 0 ∈ J := by
      by_cases hmu : mu = 0
      · subst hmu
        have hlam3 : lam + 3 ≠ 0 := fun hc ↦ hnot ⟨rfl, by linear_combination hc⟩
        obtain ⟨x₁, hx₁J, hx₁l⟩ := hex_basis (-1)
        let r₁ : TwistedDeformSV lam 0 := ⟨0, x₁.y, x₁.m⟩
        have hx₁_eq : x₁ = basisL lam 0 (-1) + r₁ := by ext k <;> simp [hx₁l, r₁]
        have hbr := lie_mem_left_ideal hx₁J (basisY lam 0 1)
        rw [hx₁_eq, add_lie, lie_basisL_basisY] at hbr
        have herr := hidealM_le (lie_idealI_idealI_mem_idealM
          (mem_idealI_iff.mpr rfl : r₁ ∈ idealI lam 0) (basisY_mem_idealI 1))
        have hsub : ((lam + 3) / 2) • basisY lam 0 0 ∈ J := by
          have h := J.sub_mem hbr herr
          rw [add_sub_cancel_right, neg_add_cancel] at h
          have heq : ((1 : ℤ) : ℂ) - (lam + 1) / 2 * ((-1 : ℤ) : ℂ) + 0 = (lam + 3) / 2 := by
            push_cast; ring
          rwa [heq] at h
        have hsm := J.smul_mem (((lam + 3) / 2)⁻¹) hsub
        rwa [smul_smul, inv_mul_cancel₀ (div_ne_zero hlam3 two_ne_zero), one_smul] at hsm
      · have hbr := lie_mem_left_ideal hx₀J (basisY lam mu 0)
        rw [hx₀_eq, add_lie, add_lie, lie_idealM_idealI hm₀M (basisY_mem_idealI 0), add_zero,
          lie_basisL_basisY, Int.cast_zero, mul_zero, sub_zero, zero_add] at hbr
        have herr := hidealM_le (lie_idealI_idealI_mem_idealM hy₀I (basisY_mem_idealI 0))
        have hsub : mu • basisY lam mu 0 ∈ J := by simpa using J.sub_mem hbr herr
        have hsm := J.smul_mem mu⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ hmu, one_smul] at hsm
    have hidealI_le : idealI lam mu ≤ J := fun u hu ↦ by
      rw [mem_idealI_iff] at hu
      have hu_eq := eq_sum_basis u
      rw [hu] at hu_eq
      simp only [Finsupp.support_zero, Finset.sum_empty, zero_add] at hu_eq
      rw [hu_eq]
      exact J.add_mem
        (J.sum_mem fun k _ ↦ J.smul_mem _ (if hk : k = 0 then hk ▸ hY0 else hY_ne k hk))
        (J.sum_mem fun k _ ↦ J.smul_mem _ (hM_all k))
    exact hJ_ne (eq_top_of_idealI_le_and_map_top hidealI_le hmap_top)

end MaximalIdeal

/-! ### 2. Induced Witt automorphism and `Lemma 3.1` (`lemma5`) -/

section Lemma5

private lemma projWitt_toTwistedDeformSV {lam mu : ℂ} (w : WittAlg) :
    projWitt (WittAlg.toTwistedDeformSV lam mu w) = w := by
  conv_lhs => rw [WittAlg.eq_sum_basis w]
  rw [map_sum, map_sum]
  conv_rhs => rw [WittAlg.eq_sum_basis w]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, map_smul, WittAlg.toTwistedDeformSV_basis]
  ext k; simp [WittAlg.basis_coeffs]

private lemma projWitt_comp_self_inv {lam mu : ℂ}
    (τ₁ τ₂ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)
    (hinv : ∀ x, τ₁ (τ₂ x) = x) (w : WittAlg) :
    projWitt (τ₁ (WittAlg.toTwistedDeformSV lam mu
      (projWitt (τ₂ (WittAlg.toTwistedDeformSV lam mu w))))) = w := by
  have hd : τ₂ (WittAlg.toTwistedDeformSV lam mu w) -
      WittAlg.toTwistedDeformSV lam mu (projWitt (τ₂ (WittAlg.toTwistedDeformSV lam mu w))) ∈
      idealI lam mu := by
    rw [← ker_projWitt, LieHom.mem_ker, map_sub, projWitt_toTwistedDeformSV, sub_self]
  have hsd := (lieEquiv_preserves_idealI τ₁).mpr hd
  rw [← ker_projWitt, LieHom.mem_ker, map_sub, map_sub, hinv, projWitt_toTwistedDeformSV] at hsd
  exact (sub_eq_zero.mp hsd).symm

/-- Induced Lie automorphism of `WittAlg` obtained from `σ : Aut(TwistedDeformSV lam mu)` via the
canonical isomorphism `TwistedDeformSV / idealI ≃ WittAlg`. -/
noncomputable def wittAutOfLieEquiv {lam mu : ℂ}
    (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) :
    WittAlg ≃ₗ⁅ℂ⁆ WittAlg :=
  let fwd : WittAlg →ₗ⁅ℂ⁆ WittAlg :=
    (projWitt (lam := lam) (mu := mu)).comp
      (σ.toLieHom.comp (WittAlg.toTwistedDeformSV lam mu))
  let bwd : WittAlg →ₗ⁅ℂ⁆ WittAlg :=
    (projWitt (lam := lam) (mu := mu)).comp
      (σ.symm.toLieHom.comp (WittAlg.toTwistedDeformSV lam mu))
  { toLinearMap := fwd.toLinearMap
    map_lie' := fun {x z} ↦ fwd.map_lie x z
    invFun := bwd
    left_inv := projWitt_comp_self_inv σ.symm σ σ.symm_apply_apply
    right_inv := projWitt_comp_self_inv σ σ.symm σ.apply_symm_apply }

lemma wittAutOfLieEquiv_basis {lam mu : ℂ}
    (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) (n : ℤ) :
    wittAutOfLieEquiv σ (WittAlg.basis n) = ⟨(σ (basisL lam mu n)).l⟩ := by
  change projWitt (σ (WittAlg.toTwistedDeformSV lam mu (WittAlg.basis n))) = _
  rw [WittAlg.toTwistedDeformSV_basis, projWitt_apply]

/-- Basis action of an arbitrary Lie automorphism `σ` of `TwistedDeformSV lam mu` under
`ValidParams lam mu`: `σ(L_n) = ε α^n L_{ε n} + y_n + m_n`, `σ(Y_n) = α^n β Y_{ε n} + m'_n`, and
`σ(M_n) = ε α^n β^2 M_{ε n}`, with `ε ∈ {±1}` and `ε = 1` when `μ ≠ 0`. -/
lemma lemma5 {lam mu : ℂ} (hValid : ValidParams lam mu)
    (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) :
    ∃ (eps : ℤˣ) (alpha beta : ℂˣ)
      (y : ℤ → TwistedDeformSV lam mu) (m m' : ℤ → TwistedDeformSV lam mu),
      (mu ≠ 0 → eps = 1) ∧
      (∀ n : ℤ, (y n).l = 0 ∧ (y n).m = 0) ∧
      (∀ n : ℤ, m n ∈ idealM lam mu) ∧
      (∀ n : ℤ, m' n ∈ idealM lam mu) ∧
      (∀ n : ℤ, σ (basisL lam mu n) =
        ((eps : ℂ) * (alpha : ℂ) ^ n) • basisL lam mu ((eps : ℤ) * n) + y n + m n) ∧
      (∀ n : ℤ, σ (basisY lam mu n) =
        ((alpha : ℂ) ^ n * (beta : ℂ)) • basisY lam mu ((eps : ℤ) * n) + m' n) ∧
      (∀ n : ℤ, σ (basisM lam mu n) =
        ((eps : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2) • basisM lam mu ((eps : ℤ) * n)) := by
  obtain ⟨epsZ, hepsZ, alpha, hWitt⟩ := WittAlg.lieEquiv_classification (wittAutOfLieEquiv σ)
  let eps : ℤˣ := if epsZ = 1 then 1 else -1
  have heps_coe : (eps : ℤ) = epsZ := by rcases hepsZ with rfl | rfl <;> simp [eps]
  have hL_l : ∀ n : ℤ,
      (σ (basisL lam mu n)).l =
        Finsupp.single ((eps : ℤ) * n) ((eps : ℂ) * (alpha : ℂ) ^ n) := fun n ↦ by
    have h := congrArg WittAlg.coeffs (hWitt n)
    rw [wittAutOfLieEquiv_basis, ← heps_coe] at h
    ext k
    change ({ coeffs := (σ (basisL lam mu n)).l } : WittAlg).coeffs k = _
    rw [h]; simp [WittAlg.basis_coeffs]
  have hsigmaY_I : ∀ n : ℤ, σ (basisY lam mu n) ∈ idealI lam mu := fun n ↦
    (lieEquiv_preserves_idealI σ).mpr (basisY_mem_idealI n)
  have hsigmaY_l : ∀ n : ℤ, (σ (basisY lam mu n)).l = 0 := fun n ↦
    mem_idealI_iff.mp (hsigmaY_I n)
  have hsigmaY_y_ne : ∀ n : ℤ, (σ (basisY lam mu n)).y ≠ 0 := by
    intro n h0
    exact basisY_notMem_idealM n
      ((lieEquiv_preserves_idealM σ).mp (mem_idealM_iff.mpr ⟨hsigmaY_l n, h0⟩))
  have hY_eig : ∀ n i : ℤ,
      (σ (basisY lam mu n)).y i * ((eps : ℂ) * ((i : ℂ) + mu) - ((n : ℂ) + mu)) = 0 := by
    intro n i
    have hl := congrArg (fun u : TwistedDeformSV lam mu ↦ u.y i)
      (σ.map_lie (basisL lam mu 0) (basisY lam mu n))
    let rem : TwistedDeformSV lam mu := ⟨0, (σ (basisL lam mu 0)).y, (σ (basisL lam mu 0)).m⟩
    have hremI : rem ∈ idealI lam mu := mem_idealI_iff.mpr rfl
    have hL0_eq : σ (basisL lam mu 0) = (eps : ℂ) • basisL lam mu 0 + rem := by
      ext k <;> simp [hL_l 0, rem]
    rw [lie_basisL_basisY, Int.cast_zero, mul_zero, sub_zero, zero_add, map_smul, hL0_eq,
      add_lie, smul_lie] at hl
    simp only [add_y, smul_y, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      bracket_idealI_y_eq_zero hremI (hsigmaY_I n), add_zero, lie_basisL_zero_y_coeff] at hl
    linear_combination -hl
  have heps_mu : mu ≠ 0 → eps = 1 := by
    intro hmu; by_contra hne
    have heps_neg : (eps : ℤ) = -1 := by
      rcases Int.units_eq_one_or eps with h1 | hm1
      · exact absurd h1 hne
      · simp [hm1]
    have hy0_supp : (σ (basisY lam mu 0)).y.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
      exact hsigmaY_y_ne 0
    obtain ⟨i, hi⟩ := hy0_supp
    have h0 := (mul_eq_zero.mp (hY_eig 0 i)).resolve_left (Finsupp.mem_support_iff.mp hi)
    rw [heps_neg, Int.cast_neg, Int.cast_one, Int.cast_zero, zero_add] at h0
    have h2mu : 2 * mu = ((-i : ℤ) : ℂ) := by push_cast; linear_combination -h0
    rcases hValid with ⟨rfl, _⟩ | hnot
    · exact hmu rfl
    · exact hnot (-i) h2mu
  have hY_off : ∀ n i : ℤ, i ≠ (eps : ℤ) * n → (σ (basisY lam mu n)).y i = 0 := by
    intro n i hne; by_contra hnz
    have h0 := (mul_eq_zero.mp (hY_eig n i)).resolve_left hnz
    by_cases hmu : mu = 0
    · subst hmu
      rw [add_zero, add_zero] at h0
      rcases Int.units_eq_one_or eps with h1 | hm1
      · simp only [h1, Units.val_one, Int.cast_one, one_mul] at h0 hne
        exact hne (Int.cast_injective (sub_eq_zero.mp h0))
      · simp only [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
          one_mul] at h0 hne
        exact hne (Int.cast_injective (α := ℂ) (by push_cast; linear_combination -h0))
    · have h1 := heps_mu hmu
      simp only [h1, Units.val_one, Int.cast_one, one_mul] at h0 hne
      exact hne (Int.cast_injective (by linear_combination h0))
  let b : ℤ → ℂ := fun n ↦ (σ (basisY lam mu n)).y ((eps : ℤ) * n)
  let y : ℤ → TwistedDeformSV lam mu := fun n ↦ ⟨0, (σ (basisL lam mu n)).y, 0⟩
  let mVec : ℤ → TwistedDeformSV lam mu := fun n ↦ ⟨0, 0, (σ (basisL lam mu n)).m⟩
  let m' : ℤ → TwistedDeformSV lam mu := fun n ↦ ⟨0, 0, (σ (basisY lam mu n)).m⟩
  have hy_prop : ∀ n : ℤ, (y n).l = 0 ∧ (y n).m = 0 := fun _ ↦ ⟨rfl, rfl⟩
  have hm_prop : ∀ n : ℤ, mVec n ∈ idealM lam mu := fun _ ↦ mem_idealM_iff.mpr ⟨rfl, rfl⟩
  have hm'_prop : ∀ n : ℤ, m' n ∈ idealM lam mu := fun _ ↦ mem_idealM_iff.mpr ⟨rfl, rfl⟩
  have hL_eq : ∀ n : ℤ, σ (basisL lam mu n) =
      ((eps : ℂ) * (alpha : ℂ) ^ n) • basisL lam mu ((eps : ℤ) * n) + y n + mVec n := fun n ↦ by
    ext k <;> simp [hL_l n, y, mVec]
  have hY_eq : ∀ n : ℤ, σ (basisY lam mu n) =
      b n • basisY lam mu ((eps : ℤ) * n) + m' n := fun n ↦ by
    ext k
    · simp [hsigmaY_l n, m']
    · by_cases hk : k = (eps : ℤ) * n
      · subst hk; simp [b, m']
      · simp [hY_off n k hk, hk, m']
    · simp [m']
  have hb_ne : ∀ n : ℤ, b n ≠ 0 := by
    intro n hb0
    have hmem : σ (basisY lam mu n) ∈ idealM lam mu := by
      rw [hY_eq n, hb0, zero_smul, zero_add]; exact hm'_prop n
    exact basisY_notMem_idealM n ((lieEquiv_preserves_idealM σ).mp hmem)
  have hLY_rec : ∀ n m : ℤ,
      (2 * (m : ℂ) - (lam + 1) * n + 2 * mu) * (b (n + m) - (alpha : ℂ) ^ n * b m) = 0 := by
    intro n m
    have hl := congrArg (fun u : TwistedDeformSV lam mu ↦ u.y ((eps : ℤ) * (n + m)))
      (σ.map_lie (basisL lam mu n) (basisY lam mu m))
    have hyI : y n ∈ idealI lam mu := mem_idealI_iff.mpr (hy_prop n).1
    have hM_right : ⁅mVec n, σ (basisY lam mu m)⁆ = 0 :=
      lie_idealM_idealI (hm_prop n) (hsigmaY_I m)
    have h1 : ⁅y n, basisY lam mu ((eps : ℤ) * m)⁆.y ((eps : ℤ) * (n + m)) = 0 := by
      rw [bracket_idealI_y_eq_zero hyI (basisY_mem_idealI _)]; rfl
    have h2 : ⁅y n, m' m⁆ = 0 := lie_idealI_idealM hyI (hm'_prop m)
    have h4 : ⁅basisL lam mu ((eps : ℤ) * n), m' m⁆.y ((eps : ℤ) * (n + m)) = 0 := by
      rw [(mem_idealM_iff.mp ((idealM lam mu).lie_mem (hm'_prop m))).2]; rfl
    rw [lie_basisL_basisY, map_smul] at hl
    conv_lhs at hl => rw [hY_eq (n + m)]
    conv_rhs at hl => rw [hL_eq n, add_lie, hM_right, add_zero, hY_eq m]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisY, smul_smul,
      show (eps : ℤ) * n + (eps : ℤ) * m = (eps : ℤ) * (n + m) by ring, add_y, smul_y,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h4,
      basisY_y, Finsupp.single_eq_same, mul_one, mul_zero, add_zero,
      show (m' (n + m)).y ((eps : ℤ) * (n + m)) = 0 from rfl] at hl
    have heps_c : (eps : ℂ) * (((eps : ℤ) * m : ℤ) : ℂ) -
        (eps : ℂ) * (((lam + 1) / 2) * (((eps : ℤ) * n : ℤ) : ℂ)) + (eps : ℂ) * mu =
        (m : ℂ) - ((lam + 1) / 2) * (n : ℂ) + mu := by
      by_cases hmu : mu = 0
      · subst hmu
        rcases Int.units_eq_one_or eps with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> simp
      · rw [heps_mu hmu]; push_cast; ring
    have hl' : ((m : ℂ) - ((lam + 1) / 2) * n + mu) * b (n + m) =
        (alpha : ℂ) ^ n * b m * ((m : ℂ) - ((lam + 1) / 2) * n + mu) := by
      rw [hl]; linear_combination (alpha : ℂ) ^ n * b m * heps_c
    linear_combination 2 * hl'
  have hb_pow : ∀ n : ℤ, b n = (alpha : ℂ) ^ n * b 0 := by
    intro n
    have h0 := hLY_rec n 0
    rw [add_zero, Int.cast_zero, mul_zero, zero_sub] at h0
    by_cases hdeg : 2 * mu - (lam + 1) * n = 0
    · by_cases hn0 : n = 0
      · subst hn0; simp
      · have hcrit := hLY_rec (-n) n
        rw [neg_add_cancel] at hcrit
        have hmu_eq : 2 * mu = (lam + 1) * n := by linear_combination hdeg
        have hlam_ne : lam ≠ -2 := by
          intro hlam; subst hlam
          have h2mu : 2 * mu = ((-n : ℤ) : ℂ) := by push_cast; linear_combination hmu_eq
          rcases hValid with ⟨rfl, _⟩ | hnot
          · rw [mul_zero] at h2mu
            have hn' : (-n : ℤ) = 0 := Int.cast_injective (α := ℂ) (by simpa using h2mu.symm)
            exact hn0 (by omega)
          · exact hnot (-n) h2mu
        have hcoef : (2 * (n : ℂ) - (lam + 1) * ((-n : ℤ) : ℂ) + 2 * mu) =
            2 * (lam + 2) * (n : ℂ) := by push_cast; linear_combination hmu_eq
        rw [hcoef] at hcrit
        have hnz : 2 * (lam + 2) * (n : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (fun hc ↦ hlam_ne (by linear_combination hc)))
            (Int.cast_ne_zero.mpr hn0)
        have hmul := congrArg ((alpha : ℂ) ^ n * ·) ((mul_eq_zero.mp hcrit).resolve_left hnz)
        rw [mul_zero, mul_sub, ← mul_assoc, ← zpow_add₀ alpha.ne_zero, add_neg_cancel, zpow_zero,
          one_mul] at hmul
        linear_combination -hmul
    · have hnz : -((lam + 1) * (n : ℂ)) + 2 * mu ≠ 0 := fun hc ↦
        hdeg (by linear_combination hc)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hnz)
  let beta : ℂˣ := Units.mk0 (b 0) (hb_ne 0)
  have hY_final : ∀ n : ℤ, σ (basisY lam mu n) =
      ((alpha : ℂ) ^ n * (beta : ℂ)) • basisY lam mu ((eps : ℤ) * n) + m' n := fun n ↦ by
    rw [hY_eq n, hb_pow n]; rfl
  have hM_final : ∀ n : ℤ, σ (basisM lam mu n) =
      ((eps : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2) • basisM lam mu ((eps : ℤ) * n) := by
    have hpair : ∀ n k : ℤ,
        ((n - 2 * k : ℤ) : ℂ) • (σ (basisM lam mu n) -
          ((eps : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2) •
            basisM lam mu ((eps : ℤ) * n)) = 0 := by
      intro n k
      have hl := σ.map_lie (basisY lam mu k) (basisY lam mu (n - k))
      rw [lie_basisY_basisY, show k + (n - k) = n by ring,
        show (n - k : ℤ) - k = n - 2 * k by ring, map_smul, hY_final k, hY_final (n - k)] at hl
      have hkm1 : ⁅((alpha : ℂ) ^ k * (beta : ℂ)) • basisY lam mu ((eps : ℤ) * k),
          m' (n - k)⁆ = 0 :=
        lie_idealI_idealM ((idealI lam mu).smul_mem _ (basisY_mem_idealI _)) (hm'_prop (n - k))
      have hkm2 : ⁅m' k, ((alpha : ℂ) ^ (n - k) * (beta : ℂ)) •
          basisY lam mu ((eps : ℤ) * (n - k)) + m' (n - k)⁆ = 0 :=
        lie_idealM_idealI (hm'_prop k) ((idealI lam mu).add_mem
          ((idealI lam mu).smul_mem _ (basisY_mem_idealI _))
          (idealM_le_idealI (hm'_prop (n - k))))
      rw [add_lie, lie_add, hkm1, hkm2, add_zero, add_zero, smul_lie, lie_smul,
        lie_basisY_basisY, smul_smul, smul_smul,
        show (eps : ℤ) * k + (eps : ℤ) * (n - k) = (eps : ℤ) * n by ring] at hl
      have ha : (alpha : ℂ) ^ k * (alpha : ℂ) ^ (n - k) = (alpha : ℂ) ^ n := by
        rw [← zpow_add₀ alpha.ne_zero, add_sub_cancel]
      have heps_c : ((alpha : ℂ) ^ k * (beta : ℂ)) * ((alpha : ℂ) ^ (n - k) * (beta : ℂ)) *
          ((((eps : ℤ) * (n - k) - (eps : ℤ) * k : ℤ) : ℂ)) =
          ((n - 2 * k : ℤ) : ℂ) * ((eps : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2) := by
        push_cast
        have h1 : (alpha : ℂ) ^ k * (beta : ℂ) * ((alpha : ℂ) ^ (n - k) * (beta : ℂ)) =
            (alpha : ℂ) ^ n * (beta : ℂ) ^ 2 := by rw [← ha]; ring
        linear_combination (((eps : ℂ) * (n - 2 * k))) * h1
      rw [heps_c, ← smul_smul] at hl
      rw [smul_sub, hl, sub_self]
    intro n
    by_cases hn : n = 0
    · subst hn
      have hsm := congrArg ((((0 - 2 * (1 : ℤ) : ℤ) : ℂ))⁻¹ • ·) (hpair 0 1)
      rw [smul_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hsm
      exact sub_eq_zero.mp hsm
    · have hnz : ((n - 2 * (0 : ℤ) : ℤ) : ℂ) ≠ 0 := by simpa using hn
      have hsm := congrArg ((((n - 2 * (0 : ℤ) : ℤ) : ℂ))⁻¹ • ·) (hpair n 0)
      rw [smul_zero, smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
      exact sub_eq_zero.mp hsm
  exact ⟨eps, alpha, beta, y, mVec, m', heps_mu, hy_prop, hm_prop, hm'_prop,
    hL_eq, hY_final, hM_final⟩

end Lemma5

/-! ### 3. Unipotent linear maps and `Lemma 3.2` (`lemma9`) -/

section Lemma9

/-- Unipotent `ℂ`-linear map on `TwistedDeformSV lam 0` sending
`L_n ↦ L_n + fbar n • Y_n + f n • M_n`, `Y_n ↦ Y_n + g n • M_n`, and `M_n ↦ M_n`. -/
noncomputable def unipotentLinearMap (lam : ℂ) (fbar f g : ℤ → ℂ) :
    TwistedDeformSV lam 0 →ₗ[ℂ] TwistedDeformSV lam 0 :=
  let mapL : (ℤ →₀ ℂ) →ₗ[ℂ] TwistedDeformSV lam 0 :=
    Finsupp.lsum ℂ fun n : ℤ ↦ LinearMap.smulRight (LinearMap.id (R := ℂ))
      (basisL lam 0 n + fbar n • basisY lam 0 n + f n • basisM lam 0 n)
  let mapY : (ℤ →₀ ℂ) →ₗ[ℂ] TwistedDeformSV lam 0 :=
    Finsupp.lsum ℂ fun n : ℤ ↦ LinearMap.smulRight (LinearMap.id (R := ℂ))
      (basisY lam 0 n + g n • basisM lam 0 n)
  let mapM : (ℤ →₀ ℂ) →ₗ[ℂ] TwistedDeformSV lam 0 :=
    Finsupp.lsum ℂ fun n : ℤ ↦ LinearMap.smulRight (LinearMap.id (R := ℂ)) (basisM lam 0 n)
  { toFun := fun x ↦ mapL x.l + mapY x.y + mapM x.m
    map_add' := fun x z ↦ by simp only [add_l, add_y, add_m, map_add]; abel
    map_smul' := fun c x ↦ by
      simp only [smul_l, smul_y, smul_m, map_smul, RingHom.id_apply, smul_add] }

@[simp]
lemma unipotentLinearMap_basisL (lam : ℂ) (fbar f g : ℤ → ℂ) (n : ℤ) :
    unipotentLinearMap lam fbar f g (basisL lam 0 n) =
      basisL lam 0 n + fbar n • basisY lam 0 n + f n • basisM lam 0 n := by
  simp [unipotentLinearMap]

@[simp]
lemma unipotentLinearMap_basisY (lam : ℂ) (fbar f g : ℤ → ℂ) (n : ℤ) :
    unipotentLinearMap lam fbar f g (basisY lam 0 n) =
      basisY lam 0 n + g n • basisM lam 0 n := by
  simp [unipotentLinearMap]

@[simp]
lemma unipotentLinearMap_basisM (lam : ℂ) (fbar f g : ℤ → ℂ) (n : ℤ) :
    unipotentLinearMap lam fbar f g (basisM lam 0 n) = basisM lam 0 n := by
  simp [unipotentLinearMap]

/-- Explicit polynomial forms of `fbar`, `g`, and `f` for any unipotent Lie automorphism `φ` of
`TwistedDeformSV lam 0` (`λ ≠ 0`) acting as `unipotentLinearMap lam fbar f g`. -/
lemma lemma9 {lam : ℂ} (hlam : lam ≠ 0) (fbar f g : ℤ → ℂ)
    (φ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0)
    (hφ : ∀ x : TwistedDeformSV lam 0, φ x = unipotentLinearMap lam fbar f g x) :
    ∃ a abar b c cbar : ℂ,
      (∀ n : ℤ, fbar n = if lam = -1 then 0 else b * (n : ℂ)) ∧
      (∀ n : ℤ, g n =
        if lam = -1 then a * (n : ℂ)
        else if lam = 1 then b * (n : ℂ) + abar
        else 2 * b / (1 + lam) * (n : ℂ)) ∧
      (∀ n : ℤ, f n =
        if lam = -2 then
          c / 6 * ((n : ℂ) ^ 3 - n) - cbar / 3 * ((n : ℂ) ^ 3 - 4 * n) +
            b ^ 2 / 3 * n * (n - 2) * (n - 1)
        else if lam = -1 then
          c / 2 * ((n : ℂ) ^ 2 - n) - cbar * ((n : ℂ) ^ 2 - 2 * n)
        else
          cbar * (n : ℂ) + b ^ 2 / (1 + lam) * n * (n - 1)) := by
  have h1 : ∀ n m : ℤ,
      (2 * (m : ℂ) - (lam + 1) * n) * fbar m - (2 * (n : ℂ) - (lam + 1) * m) * fbar n =
        2 * ((m - n : ℤ) : ℂ) * fbar (n + m) := by
    intro n m
    have h := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.y (n + m))
      (φ.map_lie (basisL lam 0 n) (basisL lam 0 m))
    rw [lie_basisL_basisL, map_smul, hφ, hφ, hφ] at h
    simp only [unipotentLinearMap_basisL, add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL,
      lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY, lie_basisL_basisM,
      lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY, lie_basisM_basisM, smul_add,
      smul_smul, add_y, smul_y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_zero, smul_eq_mul, basisL_y, basisY_y, basisM_y, Finsupp.single_eq_same, mul_one,
      mul_zero, add_zero, zero_add] at h
    linear_combination -2 * h
  have h2 : ∀ n m : ℤ,
      2 * ((m - n : ℤ) : ℂ) * fbar n + 2 * ((m : ℂ) - lam * n) * g m =
        (2 * (m : ℂ) - (1 + lam) * n) * g (n + m) := by
    intro n m
    have h := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.m (n + m))
      (φ.map_lie (basisL lam 0 n) (basisY lam 0 m))
    rw [lie_basisL_basisY, map_smul, hφ, hφ, hφ] at h
    simp only [unipotentLinearMap_basisL, unipotentLinearMap_basisY, add_lie, lie_add, smul_lie,
      lie_smul, lie_basisL_basisY, lie_basisY_basisY, lie_basisL_basisM, lie_basisM_basisY,
      lie_basisY_basisM, lie_basisM_basisM, smul_add, smul_smul, add_m, smul_m, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisY_m, basisM_m,
      Finsupp.single_eq_same, mul_one, mul_zero, add_zero, zero_add, smul_zero] at h
    linear_combination -2 * h
  have h3 : ∀ n m : ℤ,
      ((m : ℂ) - lam * n) * f m - ((n : ℂ) - lam * m) * f n =
        ((m - n : ℤ) : ℂ) * (f (n + m) - fbar n * fbar m) := by
    intro n m
    have h := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.m (n + m))
      (φ.map_lie (basisL lam 0 n) (basisL lam 0 m))
    rw [lie_basisL_basisL, map_smul, hφ, hφ, hφ] at h
    simp only [unipotentLinearMap_basisL, add_lie, lie_add, smul_lie, lie_smul, lie_basisL_basisL,
      lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY, lie_basisL_basisM,
      lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY, lie_basisM_basisM, smul_add,
      smul_smul, add_m, smul_m, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, basisL_m, basisY_m, basisM_m, Finsupp.single_eq_same, mul_one, mul_zero,
      add_zero, zero_add, smul_zero] at h
    linear_combination -h
  obtain ⟨hfbar, hg⟩ := recurrence_fbar_g_mu_zero lam fbar g h1 h2
  have hb_zero : lam = -1 → fbar 1 = 0 := fun hl ↦ by simpa [hl] using hfbar 1
  have hf_rec : ∀ n m : ℤ,
      ((m : ℂ) - lam * n) * f m - ((n : ℂ) - lam * m) * f n =
        ((m - n : ℤ) : ℂ) * (f (n + m) - (fbar 1) ^ 2 * n * m) := by
    intro n m
    rw [h3 n m, hfbar n, hfbar m]
    by_cases hl : lam = -1
    · simp [hl, hb_zero hl]
    · simp only [hl, ↓reduceIte]; ring_nf
  have hf := recurrence_f_quad_mu_zero lam (fbar 1) hlam hb_zero f hf_rec
  refine ⟨g 1, g 0, fbar 1, f 2, f 1, hfbar, hg, fun n ↦ ?_⟩
  rw [hf n, add_comm lam 1]

end Lemma9

/-! ### 4. Inner automorphism reduction `exists_inn_mul_fix_L0` -/

section InnerReduction

private lemma expAdI_elim_Y_nonZero {lam mu : ℂ} (hValid : ValidParams lam mu) (eps : ℤˣ)
    {x : TwistedDeformSV lam mu} (hl : x.l = Finsupp.single 0 (eps : ℂ)) :
    ∃ (θ : innSubgroup lam mu) (x₁ : TwistedDeformSV lam mu),
      x₁ = ((θ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹) x ∧
      x₁.l = Finsupp.single 0 (eps : ℂ) ∧
      (∀ k : ℤ, k ≠ 0 → x₁.y k = 0) ∧
      x₁.y 0 = x.y 0 := by
  let z₁ : TwistedDeformSV lam mu :=
    ∑ i ∈ x.y.support.erase 0, (x.y i / ((eps : ℂ) * ((i : ℂ) + mu))) • basisY lam mu i
  have hz₁ : z₁ ∈ idealI lam mu :=
    (idealI lam mu).sum_mem fun i _ ↦ (idealI lam mu).smul_mem _ (basisY_mem_idealI i)
  let θ₁ : innSubgroup lam mu := ⟨expAdI (-z₁) ((idealI lam mu).neg_mem hz₁),
    expAdI_mem_innSubgroup ((idealI lam mu).neg_mem hz₁)⟩
  have hθ₁_inv : ((θ₁ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹) =
      expAdI z₁ hz₁ := by simp [θ₁]
  let x₁ := expAdI z₁ hz₁ x
  have hx₁_l : x₁.l = Finsupp.single 0 (eps : ℂ) := by
    change (expAdI z₁ hz₁ x).l = _; rw [expAdI_apply]
    ext k
    simp [mem_idealI_iff.mp (lie_mem_left_ideal hz₁ x),
      mem_idealI_iff.mp (lie_mem_left_ideal hz₁ _), hl]
  have hbr_L0 : ⁅z₁, (eps : ℂ) • basisL lam mu 0⁆ =
      ∑ i ∈ x.y.support.erase 0, (-x.y i) • basisY lam mu i := by
    simp only [z₁, sum_lie, smul_lie, lie_smul, lie_basisY_basisL, Int.cast_zero, mul_zero,
      sub_zero, add_zero, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 := hValid.add_mu_ne_zero (Finset.mem_erase.mp hi).1
    have heps_nz : (eps : ℂ) ≠ 0 := by rcases Int.units_eq_one_or eps with rfl | rfl <;> norm_num
    congr 1; field_simp [heps_nz, hi0]
  have hx₁_y : ∀ k : ℤ, x₁.y k = x.y k + if k ∈ x.y.support.erase 0 then -x.y k else 0 := by
    intro k; change (expAdI z₁ hz₁ x).y k = _; rw [expAdI_apply]
    have hzzx_y := bracket_idealI_y_eq_zero hz₁ (lie_mem_left_ideal hz₁ x)
    have hzr_y : ⁅z₁, (⟨0, x.y, x.m⟩ : TwistedDeformSV lam mu)⁆.y = 0 :=
      bracket_idealI_y_eq_zero hz₁ (mem_idealI_iff.mpr rfl)
    have hzx_y : ⁅z₁, x⁆.y = (∑ i ∈ x.y.support.erase 0, (-x.y i) • basisY lam mu i).y := by
      conv_lhs => rw [eq_eps_basisL_zero_add eps hl, lie_add, hbr_L0]
      ext j; simp [hzr_y]
    rw [add_y, add_y, smul_y, hzzx_y, Finsupp.coe_add, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.add_apply, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_zero,
      add_zero, hzx_y, sum_smul_basisY_y]
  refine ⟨θ₁, x₁, by rw [hθ₁_inv], hx₁_l, fun k hk ↦ ?_, by rw [hx₁_y 0]; simp⟩
  rw [hx₁_y k]
  by_cases hmem : k ∈ x.y.support
  · simp [Finset.mem_erase.mpr ⟨hk, hmem⟩]
  · simp [hk, Finsupp.notMem_support_iff.mp hmem]

private lemma expAdI_elim_M_nonZero {lam mu : ℂ} (hValid : ValidParams lam mu) (eps : ℤˣ)
    {x₁ : TwistedDeformSV lam mu} (hl : x₁.l = Finsupp.single 0 (eps : ℂ))
    (hy : ∀ k : ℤ, k ≠ 0 → x₁.y k = 0) :
    ∃ (θ : innSubgroup lam mu) (x₂ : TwistedDeformSV lam mu),
      x₂ = ((θ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹) x₁ ∧
      x₂ = (eps : ℂ) • basisL lam mu 0 + x₁.y 0 • basisY lam mu 0 + x₁.m 0 • basisM lam mu 0 := by
  let z₂ : TwistedDeformSV lam mu :=
    ∑ j ∈ x₁.m.support.erase 0, (x₁.m j / ((eps : ℂ) * ((j : ℂ) + 2 * mu))) • basisM lam mu j
  have hz₂M : z₂ ∈ idealM lam mu :=
    (idealM lam mu).sum_mem fun j _ ↦ (idealM lam mu).smul_mem _ (basisM_mem_idealM j)
  have hz₂I : z₂ ∈ idealI lam mu := idealM_le_idealI hz₂M
  let θ₂ : innSubgroup lam mu := ⟨expAdI (-z₂) ((idealI lam mu).neg_mem hz₂I),
    expAdI_mem_innSubgroup ((idealI lam mu).neg_mem hz₂I)⟩
  have hθ₂_inv : ((θ₂ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹) =
      expAdI z₂ hz₂I := by simp [θ₂]
  let x₂ := expAdI z₂ hz₂I x₁
  let r₁ : TwistedDeformSV lam mu := x₁.y 0 • basisY lam mu 0 + ⟨0, 0, x₁.m⟩
  have hr₁I : r₁ ∈ idealI lam mu :=
    (idealI lam mu).add_mem ((idealI lam mu).smul_mem _ (basisY_mem_idealI 0))
      (idealM_le_idealI (mem_idealM_iff.mpr ⟨rfl, rfl⟩))
  have hx₁_decomp : x₁ = (eps : ℂ) • basisL lam mu 0 + r₁ := by
    ext k
    · simp [hl, r₁]
    · by_cases hk : k = 0 <;> simp [hk, hy k, r₁]
    · simp [r₁]
  let sM : TwistedDeformSV lam mu := ∑ j ∈ x₁.m.support.erase 0, (-x₁.m j) • basisM lam mu j
  have hsM_M : sM ∈ idealM lam mu :=
    (idealM lam mu).sum_mem fun j _ ↦ (idealM lam mu).smul_mem _ (basisM_mem_idealM j)
  have hbr_L0 : ⁅z₂, (eps : ℂ) • basisL lam mu 0⁆ = sM := by
    simp only [z₂, sM, sum_lie, smul_lie, lie_smul, lie_basisM_basisL, Int.cast_zero, mul_zero,
      sub_zero, add_zero, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 := hValid.add_two_mu_ne_zero (Finset.mem_erase.mp hj).1
    have heps_nz : (eps : ℂ) ≠ 0 := by rcases Int.units_eq_one_or eps with rfl | rfl <;> norm_num
    congr 1; field_simp [heps_nz, hj0]
  have hx₂_val : x₂ =
      (eps : ℂ) • basisL lam mu 0 + x₁.y 0 • basisY lam mu 0 + x₁.m 0 • basisM lam mu 0 := by
    change expAdI z₂ hz₂I x₁ = _; rw [expAdI_apply]
    have hzx₁ : ⁅z₂, x₁⁆ = sM := by
      conv_lhs => rw [hx₁_decomp]
      rw [lie_add, lie_idealM_idealI hz₂M hr₁I, add_zero, hbr_L0]
    have hzzx₁ : ⁅z₂, ⁅z₂, x₁⁆⁆ = 0 :=
      lie_idealM_idealI hz₂M (idealM_le_idealI (lie_mem_left_ideal hz₂M x₁))
    rw [hzzx₁, smul_zero, add_zero, hzx₁]
    ext k
    · simp [hl, (mem_idealM_iff.mp hsM_M).1]
    · by_cases hk : k = 0 <;> simp [hk, hy k, (mem_idealM_iff.mp hsM_M).2]
    · simp only [sM, add_m, sum_smul_basisM_m, smul_m, basisL_m, basisY_m, basisM_m,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_zero, zero_add,
        smul_eq_mul]
      by_cases hk : k = 0
      · subst hk; simp
      · by_cases hmem : k ∈ x₁.m.support
        · simp [Finset.mem_erase.mpr ⟨hk, hmem⟩, hk]
        · simp [hk, Finsupp.notMem_support_iff.mp hmem]
  exact ⟨θ₂, x₂, by rw [hθ₂_inv], hx₂_val⟩

/-- Inner reduction: for any `σ : Aut(TwistedDeformSV lam mu)` under `ValidParams lam mu`,
there exist `θ ∈ innSubgroup lam mu` and `ε ∈ {±1}` (with `ε = 1` when `μ ≠ 0`) such that
`(θ⁻¹ * σ)(L_0) = ε L_0`. -/
lemma exists_inn_mul_fix_L0 {lam mu : ℂ} (hValid : ValidParams lam mu)
    (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) :
    ∃ (θ : innSubgroup lam mu) (eps : ℤˣ),
      (mu ≠ 0 → eps = 1) ∧
      ((θ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹ * σ)
        (basisL lam mu 0) = (eps : ℂ) • basisL lam mu 0 := by
  obtain ⟨eps, _, _, y, m, _, heps_mu, hy_prop, hm_prop, _, hL_eq, _, _⟩ := lemma5 hValid σ
  have hL0_l : (σ (basisL lam mu 0)).l = Finsupp.single 0 (eps : ℂ) := by
    ext k; simp [hL_eq 0, (hy_prop 0).1, (mem_idealM_iff.mp (hm_prop 0)).1]
  obtain ⟨θ₁, x₁, hx₁, hx₁_l, hx₁_y, _⟩ := expAdI_elim_Y_nonZero hValid eps hL0_l
  obtain ⟨θ₂, x₂, hx₂, hx₂_val⟩ := expAdI_elim_M_nonZero hValid eps hx₁_l hx₁_y
  let b₀ := x₁.y 0
  let c₀ := x₁.m 0
  have hτ₂_L0 : (((θ₁ * θ₂ : innSubgroup lam mu) :
      TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹ * σ) (basisL lam mu 0) =
      (eps : ℂ) • basisL lam mu 0 + b₀ • basisY lam mu 0 + c₀ • basisM lam mu 0 := by
    change (θ₂ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹
      ((θ₁ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹ (σ (basisL lam mu 0))) = _
    rw [← hx₁, ← hx₂]; exact hx₂_val
  by_cases hmu : mu = 0
  · subst hmu
    let τ₂ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 :=
      ((θ₁ * θ₂ : innSubgroup lam 0) : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0)⁻¹ * σ
    obtain ⟨eps', alpha', beta', y', m₂, m₂', _, hy'_prop, hm₂_prop, hm₂'_prop,
      hL'_eq, hY'_eq, _⟩ := lemma5 hValid τ₂
    have hτ₂_L0' : τ₂ (basisL lam 0 0) =
        (eps : ℂ) • basisL lam 0 0 + (b₀ • basisY lam 0 0 + c₀ • basisM lam 0 0) :=
      hτ₂_L0.trans (add_assoc _ _ _)
    have heps' : eps' = eps := units_eq_of_L0_eq ((hL'_eq 0).symm.trans hτ₂_L0')
      (hy'_prop 0).1 (mem_idealM_iff.mp (hm₂_prop 0)).1 (by simp)
    subst heps'
    have heps_sq : (eps' : ℂ) * (eps' : ℂ) = 1 := by
      rcases Int.units_eq_one_or eps' with rfl | rfl <;> norm_num
    have hb₀ : b₀ = 0 := by
      have hbr := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.m (eps' : ℤ))
        (τ₂.map_lie (basisL lam 0 0) (basisY lam 0 1))
      have hm₂'_I : m₂' 1 ∈ idealI lam 0 := idealM_le_idealI (hm₂'_prop 1)
      have hYM : ⁅basisY lam 0 0, m₂' 1⁆ = 0 :=
        lie_idealI_idealM (basisY_mem_idealI 0) (hm₂'_prop 1)
      have hMY₂ : ⁅basisM lam 0 0, m₂' 1⁆ = 0 :=
        lie_idealM_idealI (basisM_mem_idealM 0) hm₂'_I
      have hL0m : ⁅basisL lam 0 0, m₂' 1⁆.m (eps' : ℤ) = (eps' : ℂ) * (m₂' 1).m (eps' : ℤ) := by
        rw [lie_basisL_zero_m_coeff]; ring
      rw [lie_basisL_basisY, Int.cast_zero, Int.cast_one, mul_zero, sub_zero, add_zero, one_smul,
        show (0 : ℤ) + 1 = 1 by rfl,
        show τ₂ (basisL lam 0 0) = (eps' : ℂ) • basisL lam 0 0 + b₀ • basisY lam 0 0 +
          c₀ • basisM lam 0 0 from hτ₂_L0, hY'_eq 1, zpow_one, mul_one] at hbr
      simp only [add_lie, lie_add, smul_lie, lie_smul, hYM, hMY₂, lie_basisL_basisY,
        lie_basisY_basisY, lie_basisM_basisY, smul_zero, add_zero, smul_smul,
        show (0 : ℤ) + (eps' : ℤ) = (eps' : ℤ) by ring, add_m, smul_m, hL0m,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        basisY_m, basisM_m, mul_zero, zero_add, Finsupp.single_eq_same, mul_one, Int.cast_zero,
        sub_zero] at hbr
      have hbr' : b₀ * ((alpha' : ℂ) * (beta' : ℂ) * (eps' : ℂ)) +
          ((eps' : ℂ) * (eps' : ℂ)) * (m₂' 1).m (eps' : ℤ) = (m₂' 1).m (eps' : ℤ) := by
        linear_combination -hbr
      rw [heps_sq, one_mul] at hbr'
      have hmul : b₀ * ((alpha' : ℂ) * (beta' : ℂ) * (eps' : ℂ)) = 0 := by
        linear_combination hbr'
      have hnz : (alpha' : ℂ) * (beta' : ℂ) * (eps' : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero alpha'.ne_zero beta'.ne_zero)
          (by rcases Int.units_eq_one_or eps' with rfl | rfl <;> norm_num)
      exact (mul_eq_zero.mp hmul).resolve_right hnz
    have hc₀ : c₀ = 0 := by
      have hbr := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.m (eps' : ℤ))
        (τ₂.map_lie (basisL lam 0 0) (basisL lam 0 1))
      have hy'I : y' 1 ∈ idealI lam 0 := mem_idealI_iff.mpr (hy'_prop 1).1
      have hm₂I : m₂ 1 ∈ idealI lam 0 := idealM_le_idealI (hm₂_prop 1)
      have hMy' : ⁅basisM lam 0 0, y' 1⁆ = 0 := lie_idealM_idealI (basisM_mem_idealM 0) hy'I
      have hMm₂ : ⁅basisM lam 0 0, m₂ 1⁆ = 0 := lie_idealM_idealI (basisM_mem_idealM 0) hm₂I
      have hL0y' : ⁅basisL lam 0 0, y' 1⁆.m (eps' : ℤ) = 0 :=
        lie_basisL_zero_subspaceY_m (mem_subspaceY_iff.mpr (hy'_prop 1)) (eps' : ℤ)
      have hL0m : ⁅basisL lam 0 0, m₂ 1⁆.m (eps' : ℤ) = (eps' : ℂ) * (m₂ 1).m (eps' : ℤ) := by
        rw [lie_basisL_zero_m_coeff]; ring
      rw [lie_basisL_basisL, show (1 - 0 : ℤ) = 1 by rfl, show (0 + 1 : ℤ) = 1 by rfl,
        Int.cast_one, one_smul, show τ₂ (basisL lam 0 0) = (eps' : ℂ) • basisL lam 0 0 +
          c₀ • basisM lam 0 0 by rw [hτ₂_L0, hb₀, zero_smul, add_zero],
        hL'_eq 1, zpow_one, mul_one] at hbr
      simp only [add_lie, lie_add, smul_lie, lie_smul, hMy', hMm₂, lie_basisL_basisL,
        lie_basisM_basisL, smul_zero, add_zero, smul_smul,
        show (0 : ℤ) + (eps' : ℤ) = (eps' : ℤ) by ring, add_m, smul_m, hL0y', hL0m,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        basisL_m, basisM_m, (hy'_prop 1).2, mul_zero, zero_add, Finsupp.single_eq_same, mul_one,
        Int.cast_zero, sub_zero] at hbr
      have hbr' : c₀ * (lam * (alpha' : ℂ)) * ((eps' : ℂ) * (eps' : ℂ)) +
          ((eps' : ℂ) * (eps' : ℂ)) * (m₂ 1).m (eps' : ℤ) = (m₂ 1).m (eps' : ℤ) := by
        linear_combination -hbr
      rw [heps_sq, mul_one, one_mul] at hbr'
      have hmul : c₀ * (lam * (alpha' : ℂ)) = 0 := by linear_combination hbr'
      exact (mul_eq_zero.mp hmul).resolve_right
        (mul_ne_zero (hValid.lam_ne_zero_of_mu_eq_zero rfl) alpha'.ne_zero)
    refine ⟨θ₁ * θ₂, eps', fun h ↦ absurd rfl h, ?_⟩
    rw [hτ₂_L0, hb₀, hc₀, zero_smul, zero_smul, add_zero, add_zero]
  · have heps1 : eps = 1 := heps_mu hmu; subst heps1
    let z₃ : TwistedDeformSV lam mu :=
      (b₀ / mu) • basisY lam mu 0 + (c₀ / (2 * mu)) • basisM lam mu 0
    have hz₃ : z₃ ∈ idealI lam mu :=
      (idealI lam mu).add_mem ((idealI lam mu).smul_mem _ (basisY_mem_idealI 0))
        ((idealI lam mu).smul_mem _ (basisM_mem_idealI 0))
    let θ₃ : innSubgroup lam mu := ⟨expAdI (-z₃) ((idealI lam mu).neg_mem hz₃),
      expAdI_mem_innSubgroup ((idealI lam mu).neg_mem hz₃)⟩
    have hθ₃_inv : ((θ₃ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹) =
        expAdI z₃ hz₃ := by simp [θ₃]
    have h2mu : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu
    have hz₃_x₂ : ⁅z₃, x₂⁆ = -(b₀ • basisY lam mu 0 + c₀ • basisM lam mu 0) := by
      rw [hx₂_val]
      have hM : ⁅z₃, b₀ • basisY lam mu 0 + c₀ • basisM lam mu 0⁆ = 0 := by
        simp [z₃, add_lie, lie_add, smul_lie, lie_smul]
      rw [Units.val_one, Int.cast_one, one_smul, add_assoc, lie_add, hM, add_zero]
      simp only [z₃, add_lie, smul_lie, lie_basisY_basisL, lie_basisM_basisL, Int.cast_zero,
        mul_zero, sub_zero, zero_add, smul_smul]
      rw [mul_neg, div_mul_cancel₀ _ hmu, mul_neg, div_mul_cancel₀ _ h2mu, neg_smul, neg_smul,
        neg_add]
    have hzz₃_x₂ : ⁅z₃, -(b₀ • basisY lam mu 0 + c₀ • basisM lam mu 0)⁆ = 0 := by
      simp [z₃, add_lie, lie_add, smul_lie, lie_smul]
    refine ⟨(θ₁ * θ₂) * θ₃, 1, fun _ ↦ rfl, ?_⟩
    change (θ₃ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹
      ((((θ₁ * θ₂ : innSubgroup lam mu) :
        TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹ * σ) (basisL lam mu 0)) = _
    rw [hθ₃_inv, hτ₂_L0, ← hx₂_val, expAdI_apply, hz₃_x₂, hzz₃_x₂, smul_zero, add_zero, hx₂_val]
    simp only [Units.val_one, Int.cast_one, one_smul, b₀, c₀]; abel

end InnerReduction

/-! ### 5. Outer decompositions and normality of `innSubgroup` -/

section DecompositionsAndNormality

/-- Automorphism factorization when `μ ≠ 0`: under `ValidParams lam mu`, every automorphism
factors as `θ * phiAut lam mu α β` for some `θ ∈ innSubgroup lam mu` and `α, β ∈ ℂˣ`. -/
lemma aut_decomp_of_mu_ne_zero {lam mu : ℂ} (hValid : ValidParams lam mu) (hmu : mu ≠ 0)
    (σ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) :
    ∃ (θ : innSubgroup lam mu) (alpha beta : ℂˣ),
      σ = (θ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) *
        phiAut lam mu alpha beta := by
  obtain ⟨θ, eps, heps, hL0⟩ := exists_inn_mul_fix_L0 hValid σ
  have heps1 : eps = 1 := heps hmu; subst heps1
  let τ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu :=
    (θ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)⁻¹ * σ
  have hτL0 : τ (basisL lam mu 0) = basisL lam mu 0 := by simpa [τ] using hL0
  obtain ⟨eps', alpha, beta, y, m, m', heps', hy_prop, hm_prop, hm'_prop,
    hL_eq, hY_eq, hM_eq⟩ := lemma5 hValid τ
  have heps'1 : eps' = 1 := heps' hmu; subst heps'1
  have hnot_int := hValid.not_int_of_mu_ne_zero hmu
  have hadd_mu_all : ∀ k : ℤ, (k : ℂ) + mu ≠ 0 := fun k hk ↦
    hnot_int ⟨-k, by push_cast; linear_combination hk⟩
  have hadd_2mu_all : ∀ k : ℤ, (k : ℂ) + 2 * mu ≠ 0 := fun k hk ↦
    if hk0 : k = 0 then
      hmu (by rw [hk0, Int.cast_zero, zero_add] at hk; linear_combination hk / 2)
    else hValid.add_two_mu_ne_zero hk0 hk
  have hm'_zero : ∀ n : ℤ, m' n = 0 := fun n ↦ by
    have hmM := mem_idealM_iff.mp (hm'_prop n)
    ext k <;> [simp [hmM.1]; simp [hmM.2];
      (have hl := congrArg (fun u : TwistedDeformSV lam mu ↦ u.m k)
        (τ.map_lie (basisL lam mu 0) (basisY lam mu n))
       rw [lie_basisL_basisY, zero_add, Int.cast_zero, mul_zero, sub_zero, map_smul, hτL0,
         hY_eq n] at hl
       simp only [Units.val_one, one_mul, lie_add, lie_smul, lie_basisL_basisY,
         Int.cast_zero, mul_zero, sub_zero, zero_add, smul_m, add_m, Finsupp.coe_add,
         Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisY_m, Finsupp.coe_zero,
         Pi.zero_apply, mul_zero, lie_basisL_zero_m_coeff] at hl
       exact (mul_eq_zero.mp (by push_cast; linear_combination -hl)).resolve_left
         (hadd_mu_all (k - n)))]
  have hy_zero : ∀ n : ℤ, y n = 0 := fun n ↦ by
    have hmM := mem_idealM_iff.mp (hm_prop n)
    ext k <;> [simp [(hy_prop n).1];
      (have hl := congrArg (fun u : TwistedDeformSV lam mu ↦ u.y k)
        (τ.map_lie (basisL lam mu 0) (basisL lam mu n))
       rw [lie_basisL_basisL, sub_zero, zero_add, map_smul, hτL0, hL_eq n] at hl
       simp only [Units.val_one, Int.cast_one, one_mul, lie_add, lie_smul, lie_basisL_basisL,
         sub_zero, zero_add, add_y, smul_y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
         Pi.smul_apply, smul_eq_mul, basisL_y, Finsupp.coe_zero, Pi.zero_apply, mul_zero,
         lie_basisL_zero_y_coeff, hmM.2, add_zero] at hl
       exact (mul_eq_zero.mp (by push_cast; linear_combination -hl)).resolve_left
         (hadd_mu_all (k - n)));
      simp [(hy_prop n).2]]
  have hm_zero : ∀ n : ℤ, m n = 0 := fun n ↦ by
    have hmM := mem_idealM_iff.mp (hm_prop n)
    ext k <;> [simp [hmM.1]; simp [hmM.2];
      (have hl := congrArg (fun u : TwistedDeformSV lam mu ↦ u.m k)
        (τ.map_lie (basisL lam mu 0) (basisL lam mu n))
       rw [lie_basisL_basisL, sub_zero, zero_add, map_smul, hτL0, hL_eq n, hy_zero n,
         add_zero] at hl
       simp only [Units.val_one, Int.cast_one, one_mul, lie_add, lie_smul, lie_basisL_basisL,
         sub_zero, zero_add, add_m, smul_m, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
         Pi.smul_apply, smul_eq_mul, basisL_m, Finsupp.coe_zero, Pi.zero_apply, mul_zero,
         lie_basisL_zero_m_coeff] at hl
       exact (mul_eq_zero.mp (by push_cast; linear_combination -hl)).resolve_left
         (hadd_2mu_all (k - n)))]
  have hτ_eq : τ = phiAut lam mu alpha beta :=
    lieEquiv_ext (fun n ↦ by simp [hL_eq n, hy_zero n, hm_zero n])
      (fun n ↦ by simp [hY_eq n, hm'_zero n]) (fun n ↦ by simp [hM_eq n])
  exact ⟨θ, alpha, beta, inv_mul_eq_iff_eq_mul.mp hτ_eq⟩

private lemma eq_zero_of_sub_eps_mul {eps : ℤˣ} {n k : ℤ} {c : ℂ}
    (hne : k ≠ (eps : ℤ) * n) (h : ((n : ℂ) - (eps : ℂ) * (k : ℂ)) * c = 0) : c = 0 := by
  have hnz : (n : ℂ) - (eps : ℂ) * (k : ℂ) ≠ 0 := by
    intro hc; apply hne
    rcases Int.units_eq_one_or eps with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hc ⊢
      exact (Int.cast_injective (sub_eq_zero.mp hc)).symm
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at hc ⊢
      exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination hc)
  exact (mul_eq_zero.mp h).resolve_left hnz

private lemma aut_of_fix_L0_mu_eq_zero {lam : ℂ} (hlam : lam ≠ 0) (eps : ℤˣ)
    {τ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    (hτL0 : τ (basisL lam 0 0) = (eps : ℂ) • basisL lam 0 0) :
    ∃ (alpha beta : ℂˣ) (fbar f g : ℤ → ℂ)
      (φ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0),
      τ = phiAut lam 0 (alpha ^ (eps : ℤ)) 1 * phiAut lam 0 1 beta * varphiEps lam eps * φ ∧
      (∀ x : TwistedDeformSV lam 0, φ x = unipotentLinearMap lam fbar f g x) := by
  have hValid : ValidParams lam 0 := Or.inl ⟨rfl, hlam⟩
  obtain ⟨eps', alpha, beta, y, m, m', _, hy_prop, hm_prop, hm'_prop,
    hL_eq, hY_eq, hM_eq⟩ := lemma5 hValid τ
  have heps' : eps' = eps :=
    units_eq_of_L0_eq ((hL_eq 0).symm.trans (hτL0.trans (add_zero _).symm))
      (hy_prop 0).1 (mem_idealM_iff.mp (hm_prop 0)).1 rfl
  subst heps'
  have hm'_diag : ∀ n k : ℤ, k ≠ (eps' : ℤ) * n → (m' n).m k = 0 := fun n k hne ↦ by
    have hl := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.m k)
      (τ.map_lie (basisL lam 0 0) (basisY lam 0 n))
    rw [lie_basisL_basisY, zero_add, Int.cast_zero, mul_zero, sub_zero, map_smul, hτL0,
      hY_eq n] at hl
    simp only [smul_lie, lie_add, lie_smul, lie_basisL_basisY, zero_add, Int.cast_zero, mul_zero,
      sub_zero, add_zero, smul_m, add_m, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, basisY_m, Finsupp.coe_zero, Pi.zero_apply, mul_zero,
      lie_basisL_zero_m_coeff] at hl
    exact eq_zero_of_sub_eps_mul hne (by linear_combination hl)
  have hy_diag : ∀ n k : ℤ, k ≠ (eps' : ℤ) * n → (y n).y k = 0 := fun n k hne ↦ by
    have hl := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.y k)
      (τ.map_lie (basisL lam 0 0) (basisL lam 0 n))
    have hmM := mem_idealM_iff.mp (hm_prop n)
    rw [lie_basisL_basisL, sub_zero, zero_add, map_smul, hτL0, hL_eq n] at hl
    simp only [smul_lie, lie_add, lie_smul, lie_basisL_basisL, sub_zero, zero_add, add_y, smul_y,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisL_y,
      Finsupp.coe_zero, Pi.zero_apply, mul_zero, lie_basisL_zero_y_coeff, hmM.2, add_zero] at hl
    exact eq_zero_of_sub_eps_mul hne (by linear_combination hl)
  have hm_diag : ∀ n k : ℤ, k ≠ (eps' : ℤ) * n → (m n).m k = 0 := fun n k hne ↦ by
    have hl := congrArg (fun u : TwistedDeformSV lam 0 ↦ u.m k)
      (τ.map_lie (basisL lam 0 0) (basisL lam 0 n))
    have hy0 := lie_basisL_zero_subspaceY_m (mem_subspaceY_iff.mpr (hy_prop n)) k
    rw [lie_basisL_basisL, sub_zero, zero_add, map_smul, hτL0, hL_eq n] at hl
    simp only [smul_lie, lie_add, lie_smul, lie_basisL_basisL, sub_zero, zero_add, add_m, smul_m,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisL_m,
      Finsupp.coe_zero, Pi.zero_apply, mul_zero, lie_basisL_zero_m_coeff, hy0,
      (hy_prop n).2] at hl
    exact eq_zero_of_sub_eps_mul hne (by linear_combination hl)
  let P : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 :=
    phiAut lam 0 (alpha ^ (eps' : ℤ)) 1 * phiAut lam 0 1 beta * varphiEps lam eps'
  have hP_zpow : ∀ n : ℤ, (((alpha ^ (eps' : ℤ) : ℂˣ) : ℂ) ^ ((eps' : ℤ) * n)) =
      (alpha : ℂ) ^ n := fun n ↦ by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_mul, show (eps' : ℤ) * ((eps' : ℤ) * n) = n by
      rcases Int.units_eq_one_or eps' with rfl | rfl <;> simp]
  have hP_L : ∀ n : ℤ, P (basisL lam 0 n) =
      ((eps' : ℂ) * (alpha : ℂ) ^ n) • basisL lam 0 ((eps' : ℤ) * n) := fun n ↦ by
    simp only [P, lieEquiv_mul_apply, varphiEps_basisL, map_smul, phiAut_basisL, Units.val_one,
      one_zpow, one_smul, smul_smul, hP_zpow n]
  have hP_Y : ∀ n : ℤ, P (basisY lam 0 n) =
      ((alpha : ℂ) ^ n * (beta : ℂ)) • basisY lam 0 ((eps' : ℤ) * n) := fun n ↦ by
    simp only [P, lieEquiv_mul_apply, varphiEps_basisY, phiAut_basisY, Units.val_one, one_zpow,
      one_mul, map_smul, mul_one, smul_smul, hP_zpow n, mul_comm (beta : ℂ)]
  have hP_M : ∀ n : ℤ, P (basisM lam 0 n) =
      ((eps' : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2) •
        basisM lam 0 ((eps' : ℤ) * n) := fun n ↦ by
    simp only [P, lieEquiv_mul_apply, varphiEps_basisM, map_smul, phiAut_basisM, Units.val_one,
      one_zpow, one_mul, one_pow, mul_one, smul_smul, hP_zpow n]
    congr 1; ring
  let fbar : ℤ → ℂ := fun n ↦ (y n).y ((eps' : ℤ) * n) / ((alpha : ℂ) ^ n * (beta : ℂ))
  let f : ℤ → ℂ := fun n ↦
    (m n).m ((eps' : ℤ) * n) / ((eps' : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2)
  let g : ℤ → ℂ := fun n ↦
    (m' n).m ((eps' : ℤ) * n) / ((eps' : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2)
  let φ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 := P⁻¹ * τ
  have hPφ : P * φ = τ := by simp [φ, ← mul_assoc]
  have hnz2 : ∀ n : ℤ, (eps' : ℂ) * (alpha : ℂ) ^ n * (beta : ℂ) ^ 2 ≠ 0 := fun n ↦
    mul_ne_zero (mul_ne_zero
      (by rcases Int.units_eq_one_or eps' with rfl | rfl <;> norm_num)
      (zpow_ne_zero n alpha.ne_zero)) (pow_ne_zero 2 beta.ne_zero)
  have hφ_L : ∀ n : ℤ, φ (basisL lam 0 n) =
      basisL lam 0 n + fbar n • basisY lam 0 n + f n • basisM lam 0 n := fun n ↦ by
    apply P.injective
    change (P * φ) (basisL lam 0 n) =
      P (basisL lam 0 n + fbar n • basisY lam 0 n + f n • basisM lam 0 n)
    have hnz1 : (alpha : ℂ) ^ n * (beta : ℂ) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero n alpha.ne_zero) beta.ne_zero
    rw [hPφ, hL_eq n]
    simp only [map_add, map_smul, hP_L, hP_Y, hP_M, smul_smul, fbar, f,
      div_mul_cancel₀ _ hnz1, div_mul_cancel₀ _ (hnz2 n)]
    congr 1
    · congr 1
      ext k <;> [simp [(hy_prop n).1];
        (by_cases hk : k = (eps' : ℤ) * n <;> simp [hk, hy_diag n k]); simp [(hy_prop n).2]]
    · ext k <;> [simp [(mem_idealM_iff.mp (hm_prop n)).1];
        simp [(mem_idealM_iff.mp (hm_prop n)).2];
        (by_cases hk : k = (eps' : ℤ) * n <;> simp [hk, hm_diag n k])]
  have hφ_Y : ∀ n : ℤ, φ (basisY lam 0 n) = basisY lam 0 n + g n • basisM lam 0 n := fun n ↦ by
    apply P.injective
    change (P * φ) (basisY lam 0 n) = P (basisY lam 0 n + g n • basisM lam 0 n)
    rw [hPφ, hY_eq n]
    simp only [map_add, map_smul, hP_Y, hP_M, smul_smul, g, div_mul_cancel₀ _ (hnz2 n)]
    congr 1; ext k <;> [simp [(mem_idealM_iff.mp (hm'_prop n)).1];
      simp [(mem_idealM_iff.mp (hm'_prop n)).2];
      (by_cases hk : k = (eps' : ℤ) * n <;> simp [hk, hm'_diag n k])]
  have hφ_M : ∀ n : ℤ, φ (basisM lam 0 n) = basisM lam 0 n := fun n ↦ by
    apply P.injective; change (P * φ) (basisM lam 0 n) = P (basisM lam 0 n)
    rw [hPφ, hP_M, hM_eq n]
  have hφ_eq : ∀ x : TwistedDeformSV lam 0, φ x = unipotentLinearMap lam fbar f g x :=
    LinearMap.congr_fun (linearMap_ext
      (f := φ.toLinearEquiv.toLinearMap) (g := unipotentLinearMap lam fbar f g)
      (fun n ↦ by simp [hφ_L n]) (fun n ↦ by simp [hφ_Y n]) (fun n ↦ by simp [hφ_M n]))
  exact ⟨alpha, beta, fbar, f, g, φ, hPφ.symm, hφ_eq⟩

private lemma aut_decomp_mu_zero_aux {lam : ℂ} (hlam : lam ≠ 0)
    (σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) :
    ∃ (θ : innSubgroup lam 0) (beta : ℂˣ) (eps : ℤˣ) (fbar f g : ℤ → ℂ)
      (φ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0),
      σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
        phiAut lam 0 1 beta * varphiEps lam eps * φ ∧
      (∀ x : TwistedDeformSV lam 0, φ x = unipotentLinearMap lam fbar f g x) := by
  have hValid : ValidParams lam 0 := Or.inl ⟨rfl, hlam⟩
  obtain ⟨θ₀, eps, _, hL0⟩ := exists_inn_mul_fix_L0 hValid σ
  let τ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 :=
    (θ₀ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0)⁻¹ * σ
  obtain ⟨alpha, beta, fbar, f, g, φ, hτ, hφ⟩ :=
    aut_of_fix_L0_mu_eq_zero hlam eps (τ := τ) (by simpa [τ] using hL0)
  let θ_alpha : innSubgroup lam 0 :=
    ⟨phiAut lam 0 (alpha ^ (eps : ℤ)) 1, phiAlpha_mem_innSubgroup_zero _⟩
  refine ⟨θ₀ * θ_alpha, beta, eps, fbar, f, g, φ, ?_, hφ⟩
  have hσ : σ = (θ₀ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) * τ :=
    inv_mul_eq_iff_eq_mul.mp rfl
  rw [hσ, hτ]
  simp [θ_alpha, mul_assoc]

private lemma aut_pull_expAdI {lam : ℂ}
    {σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    {θ₀ : innSubgroup lam 0} {beta : ℂˣ} {eps : ℤˣ}
    {φ ω : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    {z : TwistedDeformSV lam 0} (hz : z ∈ idealI lam 0)
    (hσ : σ = (θ₀ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
      phiAut lam 0 1 beta * varphiEps lam eps * φ)
    (hφ : φ = expAdI z hz * ω) :
    ∃ θ : innSubgroup lam 0,
      σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
        phiAut lam 0 1 beta * varphiEps lam eps * ω := by
  let Q : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 :=
    phiAut lam 0 1 beta * varphiEps lam eps
  let θ_end : innSubgroup lam 0 :=
    ⟨expAdI (Q z) ((lieEquiv_preserves_idealI Q).mpr hz), expAdI_mem_innSubgroup _⟩
  have hpull : Q * expAdI z hz = (θ_end : _) * Q := by
    simpa [θ_end, mul_assoc] using congrArg (· * Q) (conj_expAdI Q hz)
  refine ⟨θ₀ * θ_end, ?_⟩
  rw [hσ, hφ]
  calc (θ₀ : _) * phiAut lam 0 1 beta * varphiEps lam eps * (expAdI z hz * ω)
      = (θ₀ : _) * (Q * expAdI z hz) * ω := by simp [Q, mul_assoc]
    _ = ((θ₀ : _) * (θ_end : _)) * phiAut lam 0 1 beta * varphiEps lam eps * ω := by
        rw [hpull]; simp [Q, mul_assoc]

private lemma expAdI_Y0_M0_mem (lam u v : ℂ) :
    u • basisY lam 0 0 + v • basisM lam 0 0 ∈ idealI lam 0 :=
  (idealI lam 0).add_mem ((idealI lam 0).smul_mem _ (basisY_mem_idealI 0))
    ((idealI lam 0).smul_mem _ (basisM_mem_idealI 0))

private lemma expAdI_Y0_M0_basisL (lam u v : ℂ) (n : ℤ) :
    expAdI (u • basisY lam 0 0 + v • basisM lam 0 0) (expAdI_Y0_M0_mem lam u v)
      (basisL lam 0 n) =
      basisL lam 0 n + (u * ((lam + 1) / 2) * (n : ℂ)) • basisY lam 0 n +
        (v * lam * (n : ℂ) + u ^ 2 * ((lam + 1) / 4) * (n : ℂ) ^ 2) • basisM lam 0 n := by
  rw [expAdI_apply]
  have hbr : ⁅u • basisY lam 0 0 + v • basisM lam 0 0, basisL lam 0 n⁆ =
      (u * ((lam + 1) / 2) * (n : ℂ)) • basisY lam 0 n +
        (v * lam * (n : ℂ)) • basisM lam 0 n := by
    simp only [add_lie, smul_lie, lie_basisY_basisL, lie_basisM_basisL, Int.cast_zero,
      add_zero, zero_add, zero_sub, smul_smul]
    congr 1 <;> (congr 1; ring)
  have hbr2 : ⁅u • basisY lam 0 0 + v • basisM lam 0 0,
      ⁅u • basisY lam 0 0 + v • basisM lam 0 0, basisL lam 0 n⁆⁆ =
      (u ^ 2 * ((lam + 1) / 2) * (n : ℂ) ^ 2) • basisM lam 0 n := by
    rw [hbr]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_basisY_basisY, lie_basisY_basisM,
      lie_basisM_basisY, lie_basisM_basisM, sub_zero, zero_add, smul_zero, add_zero, smul_smul]
    congr 1; ring
  rw [hbr2, hbr, smul_smul]
  simp only [add_assoc]
  congr 1; congr 1; rw [← add_smul]; congr 1; ring

private lemma expAdI_Y0_M0_basisY (lam u v : ℂ) (n : ℤ) :
    expAdI (u • basisY lam 0 0 + v • basisM lam 0 0) (expAdI_Y0_M0_mem lam u v)
      (basisY lam 0 n) = basisY lam 0 n + (u * (n : ℂ)) • basisM lam 0 n := by
  rw [expAdI_apply]
  have hbr : ⁅u • basisY lam 0 0 + v • basisM lam 0 0, basisY lam 0 n⁆ =
      (u * (n : ℂ)) • basisM lam 0 n := by
    simp only [add_lie, smul_lie, lie_basisY_basisY, lie_basisM_basisY, sub_zero, zero_add,
      smul_zero, add_zero, smul_smul]
  have hbr2 : ⁅u • basisY lam 0 0 + v • basisM lam 0 0,
      ⁅u • basisY lam 0 0 + v • basisM lam 0 0, basisY lam 0 n⁆⁆ = 0 := by
    rw [hbr, lie_smul, lie_idealI_idealM (expAdI_Y0_M0_mem lam u v) (basisM_mem_idealM n),
      smul_zero]
  rw [hbr2, hbr, smul_zero, add_zero]

private lemma expAdI_Y0_M0_basisM (lam u v : ℂ) (n : ℤ) :
    expAdI (u • basisY lam 0 0 + v • basisM lam 0 0) (expAdI_Y0_M0_mem lam u v)
      (basisM lam 0 n) = basisM lam 0 n := by
  rw [expAdI_apply, lie_idealI_idealM (expAdI_Y0_M0_mem lam u v) (basisM_mem_idealM n),
    lie_zero, smul_zero, add_zero, add_zero]

/-- Automorphism factorization of `Aut(TwistedDeformSV (-2) 0)` via `innSubgroup (-2) 0`,
`phiAut`, `varphiEps`, and `phiB_negTwo`. -/
lemma aut_decomp_negTwo (σ : TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) :
    ∃ (θ : innSubgroup (-2) 0) (beta : ℂˣ) (eps : ℤˣ) (b : ℂ),
      σ = (θ : TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) *
        phiAut (-2) 0 1 beta * varphiEps (-2) eps * phiB_negTwo b := by
  obtain ⟨θ₀, beta, eps, fbar, f, g, φ, hσ, hφ⟩ := aut_decomp_mu_zero_aux (by norm_num) σ
  obtain ⟨a, abar, b, c, cbar, hfbar, hg, hf⟩ := lemma9 (by norm_num) fbar f g φ hφ
  let u := -2 * b
  let v := (c - 8 * cbar - 4 * b ^ 2) / 12
  let alpha₁ := (c - 2 * cbar + 2 * b ^ 2) / 6
  have hz := expAdI_Y0_M0_mem (-2) u v
  have hφ_eq : φ = expAdI (u • basisY (-2) 0 0 + v • basisM (-2) 0 0) hz *
      phiB_negTwo alpha₁ := by
    refine lieEquiv_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [hφ, unipotentLinearMap_basisL, hfbar n, hf n]
      simp only [show (-2 : ℂ) = -1 ↔ False by norm_num, ↓reduceIte, lieEquiv_mul_apply,
        phiB_negTwo_basisL, map_add, map_smul, expAdI_Y0_M0_basisL, expAdI_Y0_M0_basisM,
        add_assoc]
      congr 1; congr 1
      · congr 1; ring
      · rw [← add_smul]; congr 1; dsimp only [u, v, alpha₁]; ring
    · rw [hφ, unipotentLinearMap_basisY, hg n]
      simp only [show (-2 : ℂ) = -1 ↔ False by norm_num, show (-2 : ℂ) = 1 ↔ False by norm_num,
        ↓reduceIte, lieEquiv_mul_apply, phiB_negTwo_basisY, expAdI_Y0_M0_basisY]
      congr 1; congr 1; dsimp only [u]; ring
    · rw [hφ, unipotentLinearMap_basisM, lieEquiv_mul_apply, phiB_negTwo_basisM,
        expAdI_Y0_M0_basisM]
  obtain ⟨θ, hθ⟩ := aut_pull_expAdI hz hσ hφ_eq
  exact ⟨θ, beta, eps, alpha₁, hθ⟩

/-- Automorphism factorization of `Aut(TwistedDeformSV (-1) 0)` via `innSubgroup (-1) 0`,
`phiAut`, `varphiEps`, and `phiB_negOne` (absorbing `psiE_negOne` into `innSubgroup (-1) 0`). -/
lemma aut_decomp_negOne (σ : TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) :
    ∃ (θ : innSubgroup (-1) 0) (beta : ℂˣ) (eps : ℤˣ) (b : ℂ),
      σ = (θ : TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) *
        phiAut (-1) 0 1 beta * varphiEps (-1) eps * phiB_negOne b := by
  obtain ⟨θ₀, beta, eps, fbar, f, g, φ, hσ, hφ⟩ := aut_decomp_mu_zero_aux (by norm_num) σ
  obtain ⟨a, abar, b, c, cbar, hfbar, hg, hf⟩ := lemma9 (by norm_num) fbar f g φ hφ
  let v := (c - 4 * cbar) / 2
  let alpha₂ := (c - 2 * cbar) / 2
  have hzM := expAdI_Y0_M0_mem (-1) 0 v
  let zY : TwistedDeformSV (-1) 0 := a • basisY (-1) 0 0
  have hzY : zY ∈ idealI (-1) 0 := (idealI (-1) 0).smul_mem _ (basisY_mem_idealI 0)
  have hφ_eq : φ = expAdI (0 • basisY (-1) 0 0 + v • basisM (-1) 0 0) hzM *
      (expAdI zY hzY * phiB_negOne alpha₂) := by
    rw [show expAdI zY hzY = psiE_negOne a from (psiE_negOne_eq_expAdI a).symm]
    refine lieEquiv_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [hφ, unipotentLinearMap_basisL, hfbar n, hf n]
      simp only [↓reduceIte, show (-1 : ℂ) = -2 ↔ False by norm_num, lieEquiv_mul_apply,
        phiB_negOne_basisL, psiE_negOne_basisL, psiE_negOne_basisM, map_add, map_smul,
        expAdI_Y0_M0_basisL, expAdI_Y0_M0_basisM]
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_smul, add_zero]
      rw [add_assoc, ← add_smul]
      congr 1; congr 1; dsimp only [v, alpha₂]; ring
    · rw [hφ, unipotentLinearMap_basisY, hg n]
      simp only [↓reduceIte, lieEquiv_mul_apply, phiB_negOne_basisY, psiE_negOne_basisY,
        map_add, map_smul, expAdI_Y0_M0_basisY, expAdI_Y0_M0_basisM]
      simp only [zero_mul, zero_smul, add_zero]
    · simp only [hφ, unipotentLinearMap_basisM, lieEquiv_mul_apply, phiB_negOne_basisM,
        psiE_negOne_basisM, expAdI_Y0_M0_basisM]
  obtain ⟨θ₁, hθ₁⟩ := aut_pull_expAdI hzM hσ hφ_eq
  obtain ⟨θ₂, hθ₂⟩ := aut_pull_expAdI hzY hθ₁ rfl
  exact ⟨θ₂, beta, eps, alpha₂, hθ₂⟩

/-- Automorphism factorization of `Aut(TwistedDeformSV 1 0)` via `innSubgroup 1 0`, `phiAut`,
`varphiEps`, and `psiE_one`. -/
lemma aut_decomp_one (σ : TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) :
    ∃ (θ : innSubgroup 1 0) (beta : ℂˣ) (eps : ℤˣ) (e : ℂ),
      σ = (θ : TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) *
        phiAut 1 0 1 beta * varphiEps 1 eps * psiE_one e := by
  obtain ⟨θ₀, beta, eps, fbar, f, g, φ, hσ, hφ⟩ := aut_decomp_mu_zero_aux (by norm_num) σ
  obtain ⟨a, abar, b, c, cbar, hfbar, hg, hf⟩ := lemma9 (by norm_num) fbar f g φ hφ
  let v := -((b ^ 2 - 2 * cbar) / 2)
  have hz := expAdI_Y0_M0_mem 1 b v
  have hφ_eq : φ = expAdI (b • basisY 1 0 0 + v • basisM 1 0 0) hz * psiE_one abar := by
    refine lieEquiv_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [hφ, unipotentLinearMap_basisL, hfbar n, hf n]
      simp only [show (1 : ℂ) = -1 ↔ False by norm_num, show (1 : ℂ) = -2 ↔ False by norm_num,
        ↓reduceIte, lieEquiv_mul_apply, psiE_one_basisL, expAdI_Y0_M0_basisL]
      congr 1
      · congr 1; congr 1; ring
      · congr 1; dsimp only [v]; ring
    · rw [hφ, unipotentLinearMap_basisY, hg n]
      simp only [show (1 : ℂ) = -1 ↔ False by norm_num, ↓reduceIte, lieEquiv_mul_apply,
        psiE_one_basisY, map_add, map_smul, expAdI_Y0_M0_basisY, expAdI_Y0_M0_basisM]
      rw [add_assoc, ← add_smul]
    · rw [hφ, unipotentLinearMap_basisM, lieEquiv_mul_apply, psiE_one_basisM, expAdI_Y0_M0_basisM]
  obtain ⟨θ, hθ⟩ := aut_pull_expAdI hz hσ hφ_eq
  exact ⟨θ, beta, eps, abar, hθ⟩

/-- Decomposition of `Aut(TwistedDeformSV lam 0)` for generic `λ ∉ {-2, -1, 0, 1}`. -/
lemma aut_decomp_generic {lam : ℂ} (hlam : lam ≠ 0) (hm2 : lam ≠ -2) (hm1 : lam ≠ -1)
    (hp1 : lam ≠ 1) (σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) :
    ∃ (θ : innSubgroup lam 0) (beta : ℂˣ) (eps : ℤˣ),
      σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
        phiAut lam 0 1 beta * varphiEps lam eps := by
  obtain ⟨θ₀, beta, eps, fbar, f, g, φ, hσ, hφ⟩ := aut_decomp_mu_zero_aux hlam σ
  obtain ⟨a, abar, b, c, cbar, hfbar, hg, hf⟩ := lemma9 hlam fbar f g φ hφ
  have h1lam : 1 + lam ≠ 0 := fun hc ↦ hm1 (by linear_combination hc)
  have hl1 : lam + 1 ≠ 0 := fun hc ↦ hm1 (by linear_combination hc)
  let u := 2 * b / (lam + 1)
  let v := (cbar * (lam + 1) - b ^ 2) / (lam * (lam + 1))
  have hz := expAdI_Y0_M0_mem lam u v
  have hφ_eq : φ = expAdI (u • basisY lam 0 0 + v • basisM lam 0 0) hz * 1 := by
    rw [lieEquiv_mul_one]
    refine lieEquiv_ext (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [hφ, unipotentLinearMap_basisL, hfbar n, hf n]
      simp only [hm1, hm2, ↓reduceIte, expAdI_Y0_M0_basisL]
      congr 1
      · congr 1; congr 1; dsimp only [u]; field_simp [hl1]
      · congr 1; dsimp only [u, v]; field_simp [hlam, h1lam, hl1]; ring
    · rw [hφ, unipotentLinearMap_basisY, hg n]
      simp only [hm1, hp1, ↓reduceIte, expAdI_Y0_M0_basisY]
      congr 1; congr 1; dsimp only [u]; field_simp [h1lam, hl1]; ring
    · rw [hφ, unipotentLinearMap_basisM, expAdI_Y0_M0_basisM]
  obtain ⟨θ, hθ⟩ := aut_pull_expAdI hz hσ hφ_eq
  exact ⟨θ, beta, eps, by simpa only [lieEquiv_mul_one] using hθ⟩

/-- Unified automorphism factorization at `μ = 0` (`λ ≠ 0`): every automorphism decomposes as
`θ * phiAut lam 0 1 β * varphiEps lam ε * ω` with `θ ∈ innSubgroup lam 0` and `ω` in
`{phiB_negTwo c, phiB_negOne c, psiE_one c, 1}` according to `λ` (with `psiE_negOne` absorbed
into `innSubgroup (-1) 0`). -/
lemma aut_decomp_of_mu_eq_zero {lam : ℂ} (hlam : lam ≠ 0)
    (σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) :
    ∃ (θ : innSubgroup lam 0) (beta : ℂˣ) (eps : ℤˣ) (c : ℂ),
      (∃ (h : lam = -2),
        σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
          phiAut lam 0 1 beta * varphiEps lam eps * (h.symm ▸ phiB_negTwo c)) ∨
      (∃ (h : lam = -1),
        σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
          phiAut lam 0 1 beta * varphiEps lam eps * (h.symm ▸ phiB_negOne c)) ∨
      (∃ (h : lam = 1),
        σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
          phiAut lam 0 1 beta * varphiEps lam eps * (h.symm ▸ psiE_one c)) ∨
      (lam ≠ -2 ∧ lam ≠ -1 ∧ lam ≠ 1 ∧
        σ = (θ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
          phiAut lam 0 1 beta * varphiEps lam eps) := by
  by_cases hm2 : lam = -2
  · subst hm2; obtain ⟨θ, beta, eps, b, hσ⟩ := aut_decomp_negTwo σ
    exact ⟨θ, beta, eps, b, Or.inl ⟨rfl, hσ⟩⟩
  · by_cases hm1 : lam = -1
    · subst hm1; obtain ⟨θ, beta, eps, b, hσ⟩ := aut_decomp_negOne σ
      exact ⟨θ, beta, eps, b, Or.inr (Or.inl ⟨rfl, hσ⟩)⟩
    · by_cases hp1 : lam = 1
      · subst hp1; obtain ⟨θ, beta, eps, e, hσ⟩ := aut_decomp_one σ
        exact ⟨θ, beta, eps, e, Or.inr (Or.inr (Or.inl ⟨rfl, hσ⟩))⟩
      · obtain ⟨θ, beta, eps, hσ⟩ := aut_decomp_generic hlam hm2 hm1 hp1 σ
        exact ⟨θ, beta, eps, 0, Or.inr (Or.inr (Or.inr ⟨hm2, hm1, hp1, hσ⟩))⟩

private lemma conj_mem_innSubgroup_zero_of_conj_phiAlpha {lam : ℂ}
    (τ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0)
    (hτ : ∀ alpha : ℂˣ, τ * phiAut lam 0 alpha 1 * τ⁻¹ ∈ innSubgroup lam 0)
    {σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0} (hσ : σ ∈ innSubgroup lam 0) :
    τ * σ * τ⁻¹ ∈ innSubgroup lam 0 := by
  rw [mem_innSubgroup_iff_of_mu_eq_zero] at hσ
  obtain ⟨alpha, z, hz, rfl⟩ := hσ
  have h1 : τ * (phiAut lam 0 alpha 1 * expAdI z hz) * τ⁻¹ =
      (τ * phiAut lam 0 alpha 1 * τ⁻¹) * (τ * expAdI z hz * τ⁻¹) := by simp [mul_assoc]
  rw [h1, conj_expAdI τ hz]
  exact (innSubgroup lam 0).mul_mem (hτ alpha) (expAdI_mem_innSubgroup _)

private lemma conj_mem_innSubgroup_zero_mul {lam : ℂ}
    {A B : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    (hA : ∀ σ ∈ innSubgroup lam 0, A * σ * A⁻¹ ∈ innSubgroup lam 0)
    (hB : ∀ σ ∈ innSubgroup lam 0, B * σ * B⁻¹ ∈ innSubgroup lam 0)
    {σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0} (hσ : σ ∈ innSubgroup lam 0) :
    (A * B) * σ * (A * B)⁻¹ ∈ innSubgroup lam 0 := by
  rw [mul_inv_rev]; simpa [mul_assoc] using hA _ (hB σ hσ)

private lemma conj_inn_of_phiAut_conj {lam : ℂ}
    (ω : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0)
    (hω : ∀ alpha : ℂˣ, phiAut lam 0 alpha 1 * ω * (phiAut lam 0 alpha 1)⁻¹ = ω)
    {σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0} (hσ : σ ∈ innSubgroup lam 0) :
    ω * σ * ω⁻¹ ∈ innSubgroup lam 0 := by
  refine conj_mem_innSubgroup_zero_of_conj_phiAlpha ω (fun alpha ↦ ?_) hσ
  rw [← mul_inv_eq_iff_eq_mul.mp (hω alpha), mul_assoc, mul_inv_cancel, mul_one]
  exact phiAlpha_mem_innSubgroup_zero alpha

/-- Normality of `innSubgroup lam 0` when `λ ≠ 0`. -/
lemma innSubgroup_normal_of_mu_eq_zero {lam : ℂ} (hlam : lam ≠ 0) :
    (innSubgroup lam 0).Normal := by
  constructor
  intro σ hσ τ
  have hphiBeta : ∀ (beta : ℂˣ) (u : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0),
      u ∈ innSubgroup lam 0 →
      phiAut lam 0 1 beta * u * (phiAut lam 0 1 beta)⁻¹ ∈ innSubgroup lam 0 := fun beta _ hu ↦ by
    refine conj_mem_innSubgroup_zero_of_conj_phiAlpha (phiAut lam 0 1 beta) (fun alpha ↦ ?_) hu
    rw [phiAut_inv, inv_one, phiAut_mul, phiAut_mul, one_mul, mul_one,
      show beta * 1 * beta⁻¹ = 1 by group]
    exact phiAlpha_mem_innSubgroup_zero alpha
  have hvarphiEps : ∀ (eps : ℤˣ) (u : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0),
      u ∈ innSubgroup lam 0 →
      varphiEps lam eps * u * (varphiEps lam eps)⁻¹ ∈ innSubgroup lam 0 := fun eps _ hu ↦ by
    refine conj_mem_innSubgroup_zero_of_conj_phiAlpha (varphiEps lam eps) (fun alpha ↦ ?_) hu
    rw [varphiEps_conj_phiAlpha]; exact phiAlpha_mem_innSubgroup_zero _
  obtain ⟨θ, beta, eps, c, hcases⟩ := aut_decomp_of_mu_eq_zero hlam τ
  have hθ : ∀ u ∈ innSubgroup lam 0, (θ : _) * u * (θ : _)⁻¹ ∈ innSubgroup lam 0 := fun u hu ↦
    (innSubgroup lam 0).mul_mem (Subgroup.mul_mem _ θ.2 hu) (Subgroup.inv_mem _ θ.2)
  let B : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0 :=
    (θ : _) * phiAut lam 0 1 beta * varphiEps lam eps
  have hbase : ∀ u ∈ innSubgroup lam 0, B * u * B⁻¹ ∈ innSubgroup lam 0 := fun u hu ↦
    conj_mem_innSubgroup_zero_mul (fun v hv ↦ conj_mem_innSubgroup_zero_mul hθ (hphiBeta beta) hv)
      (hvarphiEps eps) hu
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact conj_mem_innSubgroup_zero_mul hbase (fun u hu ↦ conj_inn_of_phiAut_conj (phiB_negTwo c)
      (fun alpha ↦ by simpa using phiAut_conj_phiB_negTwo alpha 1 c) hu) hσ
  · exact conj_mem_innSubgroup_zero_mul hbase (fun u hu ↦ conj_inn_of_phiAut_conj (phiB_negOne c)
      (fun alpha ↦ by simpa using phiAut_conj_phiB_negOne alpha 1 c) hu) hσ
  · exact conj_mem_innSubgroup_zero_mul hbase (fun u hu ↦ conj_inn_of_phiAut_conj (psiE_one c)
      (fun alpha ↦ by simpa using phiAut_conj_psiE_one alpha 1 c) hu) hσ
  · exact hbase σ hσ

/-- `innSubgroup lam mu` is a normal subgroup of `Aut(TwistedDeformSV lam mu)` under
`ValidParams lam mu`. -/
theorem innSubgroup_normal {lam mu : ℂ} (hValid : ValidParams lam mu) :
    (innSubgroup lam mu).Normal := by
  by_cases hmu : mu = 0
  · subst hmu; exact innSubgroup_normal_of_mu_eq_zero (hValid.lam_ne_zero_of_mu_eq_zero rfl)
  · exact innSubgroup_normal_of_mu_ne_zero hmu

end DecompositionsAndNormality

end TwistedDeformSV

end Papers.arxiv_1005_5506
