module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_1006_3331.Stabilizers

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Generation and Presentations for Euclidean Picard Modular Groups

This module proves that the explicit Heisenberg stabilizer generators
$R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}$ and their canonical $\mathrm{U}(2, 1)$ matrix lifts lie
in $\mathrm{U}(2, 1; \mathcal{O}_d)$ and $(\Gamma_d)_\infty$ for $d \in \{2, 7, 11\}$, establishes
that they generate the full cusp stabilizers $(\Gamma_d)_\infty$ together with unique normal-form
decompositions in `IsomHeisenberg`, and constructs explicit group isomorphisms between the source
finitely presented groups and `picardStabInf d`.

## Main declarations

- **Cusp-stabilizer exact sequence (Proposition 3.1)**:
  `Papers.arxiv_1006_3331.picardStabInf_le_isomHeis`,
  `Papers.arxiv_1006_3331.ker_picardPiStar_iff`,
  `Papers.arxiv_1006_3331.kerPicardPiStarEquiv`,
  `Papers.arxiv_1006_3331.picardStabInf_exact_seq_mod_four_eq_two`,
  `Papers.arxiv_1006_3331.picardStabInf_exact_seq_mod_four_eq_three`.
- **Generator integrality and cusp-stabilizer membership**:
  `Papers.arxiv_1006_3331.r1Heis2Mat_mem_U21O` through
  `Papers.arxiv_1006_3331.tHeis11Mat_mem_U21O`, and
  `Papers.arxiv_1006_3331.r1Heis2_mem_picardStabInf` through
  `Papers.arxiv_1006_3331.tHeis11_mem_picardStabInf`.
- **Fundamental prism covering and cusp-stabilizer generation**:
  `Papers.arxiv_1006_3331.exists_picardStabInf_smul_mem_prismSigma2`,
  `Papers.arxiv_1006_3331.exists_picardStabInf_smul_mem_prismSigma7`,
  `Papers.arxiv_1006_3331.exists_picardStabInf_smul_mem_prismSigma11`,
  `Papers.arxiv_1006_3331.picardStabInf_two_eq_closure`,
  `Papers.arxiv_1006_3331.picardStabInf_seven_eq_closure`,
  `Papers.arxiv_1006_3331.picardStabInf_eleven_eq_closure`,
  `Papers.arxiv_1006_3331.normalForm_isomHeis2_inj`,
  `Papers.arxiv_1006_3331.normalForm_isomHeis7_inj`,
  `Papers.arxiv_1006_3331.normalForm_isomHeis11_inj`.
- **Finitely presented cusp-stabilizer isomorphisms**:
  `Papers.arxiv_1006_3331.StabGen`, `Papers.arxiv_1006_3331.stabRels2`,
  `Papers.arxiv_1006_3331.stabRels7`, `Papers.arxiv_1006_3331.stabRels11`,
  `Papers.arxiv_1006_3331.presentedStab2MulEquiv`,
  `Papers.arxiv_1006_3331.presentedStab7MulEquiv`,
  `Papers.arxiv_1006_3331.presentedStab11MulEquiv`.

## Source correspondence

- Section 3.1, Proposition 3.1 (`arXiv:1006.3331v1`,
  `generators-version.tex`, lines 289–331): short exact sequence
  $0 \to 2\sqrt{d}\mathbb{Z} \to (\Gamma_d)_\infty \to \Delta \to 1$.
- Section 3.2, Propositions 3.2, 3.3, and 3.4 (`arXiv:1006.3331v1`,
  `generators-version.tex`, lines 416–558): explicit matrix
  generators and finite presentations of $(\Gamma_2)_\infty$, $(\Gamma_7)_\infty$, and
  $(\Gamma_{11})_\infty$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate Matrix commutatorElement

/-! ### 0. Cusp-Stabilizer Exact Sequence (Proposition 3.1) -/

section StabilizerExactSequence

/-- Every element of the cusp stabilizer $(\Gamma_d)_\infty$ is a Heisenberg isometry
(contains no nontrivial dilations). -/
theorem picardStabInf_le_isomHeis (d : ℕ) : picardStabInf d ≤ IsomHeisenberg :=
  picardStabInf_le_isomHeisenberg d

/-- The kernel of $\Pi_* : (\Gamma_d)_\infty \to \mathrm{Isom}(\mathcal{O}_d)$ consists precisely
of vertical translations by integer multiples of $2\sqrt{d}$. -/
theorem ker_picardPiStar_iff {d : ℕ} (G : picardStabInf d) :
    G ∈ (picardPiStar d).ker ↔
      ∃ k : ℤ, (G : PU21) = PU21.mk (heisenbergTrans ⟨0, (k : ℝ) * (2 * Real.sqrt d)⟩) :=
  mem_ker_picardPiStar_iff G

/-- Group isomorphism $2\sqrt{d}\mathbb{Z} \cong \ker(\Pi_*|_{(\Gamma_d)_\infty})$ for $d > 0$. -/
noncomputable abbrev kerPicardPiStarEquiv {d : ℕ} (hd : 0 < d) :
    Multiplicative ℤ ≃* (picardPiStar d).ker :=
  kerPicardPiStarMulEquiv hd

/-- **Proposition 3.1** ($d \equiv 2 \pmod 4$): the cusp stabilizer $(\Gamma_d)_\infty$ fits into
the short exact sequence
$0 \to 2\sqrt{d}\mathbb{Z} \to (\Gamma_d)_\infty \xrightarrow{\Pi_*} \Delta \to 1$, where
$\Delta = \Pi_*((\Gamma_d)_\infty) \le \mathrm{Isom}(\mathcal{O}_d)$ has index $2$. -/
theorem picardStabInf_exact_seq_mod_four_eq_two {d : ℕ} (hd2 : d % 4 = 2) :
    (∀ G : picardStabInf d, G ∈ (picardPiStar d).ker ↔
      ∃ k : ℤ, (G : PU21) = PU21.mk (heisenbergTrans ⟨0, (k : ℝ) * (2 * Real.sqrt d)⟩)) ∧
    Function.Surjective (picardPiStar d).rangeRestrict ∧
    ((picardPiStar d).range).relIndex (IsomQuadInt d) = 2 :=
  ⟨mem_ker_picardPiStar_iff, (picardPiStar d).rangeRestrict_surjective,
    relIndex_range_picardPiStar_of_mod_four_eq_two hd2⟩

/-- **Proposition 3.1** ($d \equiv 3 \pmod 4$): the cusp stabilizer $(\Gamma_d)_\infty$ fits into
the short exact sequence
$0 \to 2\sqrt{d}\mathbb{Z} \to (\Gamma_d)_\infty \xrightarrow{\Pi_*} \mathrm{Isom}(\mathcal{O}_d)
\to 1$. -/
theorem picardStabInf_exact_seq_mod_four_eq_three {d : ℕ} (hd3 : d % 4 = 3) :
    (∀ G : picardStabInf d, G ∈ (picardPiStar d).ker ↔
      ∃ k : ℤ, (G : PU21) = PU21.mk (heisenbergTrans ⟨0, (k : ℝ) * (2 * Real.sqrt d)⟩)) ∧
    Function.Surjective (picardPiStar d).rangeRestrict ∧
    (picardPiStar d).range = IsomQuadInt d :=
  ⟨mem_ker_picardPiStar_iff, (picardPiStar d).rangeRestrict_surjective,
    range_picardPiStar_of_mod_four_eq_three hd3⟩

end StabilizerExactSequence

/-! ### 1. Generator Membership in `U21O d` and `picardStabInf d` -/

section GeneratorMembership

private lemma i_mul_sqrt_two_eq_quadGen :
    Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) = quadGen 2 := by
  rw [quadGen_of_mod_four_ne_three (by decide)]; norm_num

private lemma omega7_eq_quadGen : omega7 = quadGen 7 := by
  rw [omega7_def, quadGen_of_mod_four_eq_three (by decide)]; norm_num

private lemma omega11_eq_quadGen : omega11 = quadGen 11 := by
  rw [omega11_def, quadGen_of_mod_four_eq_three (by decide)]; norm_num

private lemma omega7_mem_quadIntSubring : omega7 ∈ quadIntSubring 7 :=
  omega7_eq_quadGen ▸ quadGen_mem_quadIntSubring 7

private lemma omega11_mem_quadIntSubring : omega11 ∈ quadIntSubring 11 :=
  omega11_eq_quadGen ▸ quadGen_mem_quadIntSubring 11

private lemma i_mul_sqrt_mem_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    Complex.I * ((Real.sqrt d : ℝ) : ℂ) ∈ quadIntSubring d :=
  ⟨-1, 2, by rw [quadGen_of_mod_four_eq_three hd]; push_cast; ring⟩

private lemma rot_mat_mem_U21O {d : ℕ} {M : U21} {c01 c02 c12 : ℂ}
    (hmat : U21.mat M = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => c01 | 0, 2 => c02 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => c12
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1)
    (h01 : c01 ∈ quadIntSubring d) (h02 : c02 ∈ quadIntSubring d)
    (h12 : c12 ∈ quadIntSubring d) : M ∈ U21O d := fun i j ↦ by
  rw [hmat]; fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply]
  exacts [one_mem _, h01, h02, zero_mem _, neg_mem (one_mem _), h12,
    zero_mem _, zero_mem _, one_mem _]

private lemma vert_mat_mem_U21O {d : ℕ} {M : U21} {c02 : ℂ}
    (hmat : U21.mat M = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => c02 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1)
    (h02 : c02 ∈ quadIntSubring d) : M ∈ U21O d := fun i j ↦ by
  rw [hmat]; fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply]
  exacts [one_mem _, zero_mem _, h02, zero_mem _, one_mem _, zero_mem _,
    zero_mem _, zero_mem _, one_mem _]

/-- `r1Heis2Mat` has entries in $\mathcal{O}_2$. -/
theorem r1Heis2Mat_mem_U21O : r1Heis2Mat ∈ U21O 2 :=
  rot_mat_mem_U21O r1Heis2Mat_mat (zero_mem _) (zero_mem _) (zero_mem _)
/-- `r2Heis2Mat` has entries in $\mathcal{O}_2$. -/
theorem r2Heis2Mat_mem_U21O : r2Heis2Mat ∈ U21O 2 :=
  rot_mat_mem_U21O r2Heis2Mat_mat (ofNat_mem _ 2) (neg_mem (ofNat_mem _ 2)) (ofNat_mem _ 2)
/-- `r3Heis2Mat` has entries in $\mathcal{O}_2$. -/
theorem r3Heis2Mat_mem_U21O : r3Heis2Mat ∈ U21O 2 :=
  have hg := i_mul_sqrt_two_eq_quadGen ▸ quadGen_mem_quadIntSubring 2
  rot_mat_mem_U21O r3Heis2Mat_mat (by simpa [neg_mul] using neg_mem hg) (neg_mem (one_mem _)) hg
/-- `tHeis2Mat` has entries in $\mathcal{O}_2$. -/
theorem tHeis2Mat_mem_U21O : tHeis2Mat ∈ U21O 2 :=
  vert_mat_mem_U21O tHeis2Mat_mat (i_mul_sqrt_two_eq_quadGen ▸ quadGen_mem_quadIntSubring 2)
/-- `r1Heis7Mat` has entries in $\mathcal{O}_7$. -/
theorem r1Heis7Mat_mem_U21O : r1Heis7Mat ∈ U21O 7 :=
  rot_mat_mem_U21O r1Heis7Mat_mat (zero_mem _) (zero_mem _) (zero_mem _)
/-- `r2Heis7Mat` has entries in $\mathcal{O}_7$. -/
theorem r2Heis7Mat_mem_U21O : r2Heis7Mat ∈ U21O 7 :=
  rot_mat_mem_U21O r2Heis7Mat_mat (one_mem _)
    (neg_mem (star_mem_quadIntSubring omega7_mem_quadIntSubring)) (one_mem _)
/-- `r3Heis7Mat` has entries in $\mathcal{O}_7$. -/
theorem r3Heis7Mat_mem_U21O : r3Heis7Mat ∈ U21O 7 :=
  rot_mat_mem_U21O r3Heis7Mat_mat (star_mem_quadIntSubring omega7_mem_quadIntSubring)
    (neg_mem (one_mem _)) omega7_mem_quadIntSubring
/-- `tHeis7Mat` has entries in $\mathcal{O}_7$. -/
theorem tHeis7Mat_mem_U21O : tHeis7Mat ∈ U21O 7 :=
  vert_mat_mem_U21O tHeis7Mat_mat
    (by simpa using i_mul_sqrt_mem_of_mod_four_eq_three (d := 7) (by decide))
/-- `r1Heis11Mat` has entries in $\mathcal{O}_{11}$. -/
theorem r1Heis11Mat_mem_U21O : r1Heis11Mat ∈ U21O 11 :=
  rot_mat_mem_U21O r1Heis11Mat_mat (zero_mem _) (zero_mem _) (zero_mem _)
/-- `r2Heis11Mat` has entries in $\mathcal{O}_{11}$. -/
theorem r2Heis11Mat_mem_U21O : r2Heis11Mat ∈ U21O 11 :=
  rot_mat_mem_U21O r2Heis11Mat_mat (one_mem _)
    (neg_mem (star_mem_quadIntSubring omega11_mem_quadIntSubring)) (one_mem _)
/-- `r3Heis11Mat` has entries in $\mathcal{O}_{11}$. -/
theorem r3Heis11Mat_mem_U21O : r3Heis11Mat ∈ U21O 11 :=
  have hsw := star_mem_quadIntSubring omega11_mem_quadIntSubring
  rot_mat_mem_U21O r3Heis11Mat_mat hsw (sub_mem (neg_mem (one_mem _)) hsw)
    omega11_mem_quadIntSubring
/-- `tHeis11Mat` has entries in $\mathcal{O}_{11}$. -/
theorem tHeis11Mat_mem_U21O : tHeis11Mat ∈ U21O 11 :=
  vert_mat_mem_U21O tHeis11Mat_mat
    (by simpa using i_mul_sqrt_mem_of_mod_four_eq_three (d := 11) (by decide))

private lemma mem_picardStabInf_of_mat {d : ℕ} {S : IsomHeisenberg} {M : U21} {u : Circle}
    {h : Heisenberg} (hcoe : (S : PU21) = PU21.mk M) (hM : M = isomHeisMat u h)
    (hO : M ∈ U21O d) : (S : PU21) ∈ picardStabInf d := by
  rw [hcoe, hM, mem_picardStabInf_isomHeisMat_iff, ← hM]; exact hO

/-- `r1Heis2` belongs to `picardStabInf 2`. -/
theorem r1Heis2_mem_picardStabInf : (r1Heis2 : PU21) ∈ picardStabInf 2 :=
  mem_picardStabInf_of_mat r1Heis2_coe r1Heis2Mat_def r1Heis2Mat_mem_U21O
/-- `r2Heis2` belongs to `picardStabInf 2`. -/
theorem r2Heis2_mem_picardStabInf : (r2Heis2 : PU21) ∈ picardStabInf 2 :=
  mem_picardStabInf_of_mat r2Heis2_coe r2Heis2Mat_def r2Heis2Mat_mem_U21O
/-- `r3Heis2` belongs to `picardStabInf 2`. -/
theorem r3Heis2_mem_picardStabInf : (r3Heis2 : PU21) ∈ picardStabInf 2 :=
  mem_picardStabInf_of_mat r3Heis2_coe r3Heis2Mat_def r3Heis2Mat_mem_U21O
/-- `tHeis2` belongs to `picardStabInf 2`. -/
theorem tHeis2_mem_picardStabInf : (tHeis2 : PU21) ∈ picardStabInf 2 :=
  mem_picardStabInf_of_mat tHeis2_coe tHeis2Mat_def tHeis2Mat_mem_U21O
/-- `r1Heis7` belongs to `picardStabInf 7`. -/
theorem r1Heis7_mem_picardStabInf : (r1Heis7 : PU21) ∈ picardStabInf 7 :=
  mem_picardStabInf_of_mat r1Heis7_coe r1Heis7Mat_def r1Heis7Mat_mem_U21O
/-- `r2Heis7` belongs to `picardStabInf 7`. -/
theorem r2Heis7_mem_picardStabInf : (r2Heis7 : PU21) ∈ picardStabInf 7 :=
  mem_picardStabInf_of_mat r2Heis7_coe r2Heis7Mat_def r2Heis7Mat_mem_U21O
/-- `r3Heis7` belongs to `picardStabInf 7`. -/
theorem r3Heis7_mem_picardStabInf : (r3Heis7 : PU21) ∈ picardStabInf 7 :=
  mem_picardStabInf_of_mat r3Heis7_coe r3Heis7Mat_def r3Heis7Mat_mem_U21O
/-- `tHeis7` belongs to `picardStabInf 7`. -/
theorem tHeis7_mem_picardStabInf : (tHeis7 : PU21) ∈ picardStabInf 7 :=
  mem_picardStabInf_of_mat tHeis7_coe tHeis7Mat_def tHeis7Mat_mem_U21O
/-- `r1Heis11` belongs to `picardStabInf 11`. -/
theorem r1Heis11_mem_picardStabInf : (r1Heis11 : PU21) ∈ picardStabInf 11 :=
  mem_picardStabInf_of_mat r1Heis11_coe r1Heis11Mat_def r1Heis11Mat_mem_U21O
/-- `r2Heis11` belongs to `picardStabInf 11`. -/
theorem r2Heis11_mem_picardStabInf : (r2Heis11 : PU21) ∈ picardStabInf 11 :=
  mem_picardStabInf_of_mat r2Heis11_coe r2Heis11Mat_def r2Heis11Mat_mem_U21O
/-- `r3Heis11` belongs to `picardStabInf 11`. -/
theorem r3Heis11_mem_picardStabInf : (r3Heis11 : PU21) ∈ picardStabInf 11 :=
  mem_picardStabInf_of_mat r3Heis11_coe r3Heis11Mat_def r3Heis11Mat_mem_U21O
/-- `tHeis11` belongs to `picardStabInf 11`. -/
theorem tHeis11_mem_picardStabInf : (tHeis11 : PU21) ∈ picardStabInf 11 :=
  mem_picardStabInf_of_mat tHeis11_coe tHeis11Mat_def tHeis11Mat_mem_U21O

private lemma closure_quad_le_comap_picardStabInf {d : ℕ} {R1 R2 R3 T : IsomHeisenberg}
    (h1 : (R1 : PU21) ∈ picardStabInf d) (h2 : (R2 : PU21) ∈ picardStabInf d)
    (h3 : (R3 : PU21) ∈ picardStabInf d) (hT : (T : PU21) ∈ picardStabInf d) :
    Subgroup.closure {R1, R2, R3, T} ≤ (picardStabInf d).comap IsomHeisenberg.subtype := by
  rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl | rfl) <;> assumption

/-- Every Heisenberg point is mapped into `prismSigma2` by an element of `picardStabInf 2`. -/
theorem exists_picardStabInf_smul_mem_prismSigma2 (p : Heisenberg) :
    ∃ S : IsomHeisenberg, (S : PU21) ∈ picardStabInf 2 ∧ S • p ∈ prismSigma2 := by
  obtain ⟨S, hS, hp⟩ := exists_smul_mem_prismSigma2 p; rw [stabGenSubgroup2_def] at hS
  exact ⟨S, closure_quad_le_comap_picardStabInf r1Heis2_mem_picardStabInf
    r2Heis2_mem_picardStabInf r3Heis2_mem_picardStabInf tHeis2_mem_picardStabInf hS, hp⟩

/-- Every Heisenberg point is mapped into `prismSigma7` by an element of `picardStabInf 7`. -/
theorem exists_picardStabInf_smul_mem_prismSigma7 (p : Heisenberg) :
    ∃ S : IsomHeisenberg, (S : PU21) ∈ picardStabInf 7 ∧ S • p ∈ prismSigma7 := by
  obtain ⟨S, hS, hp⟩ := exists_smul_mem_prismSigma7 p; rw [stabGenSubgroup7_def] at hS
  exact ⟨S, closure_quad_le_comap_picardStabInf r1Heis7_mem_picardStabInf
    r2Heis7_mem_picardStabInf r3Heis7_mem_picardStabInf tHeis7_mem_picardStabInf hS, hp⟩

/-- Every Heisenberg point is mapped into `prismSigma11` by an element of `picardStabInf 11`. -/
theorem exists_picardStabInf_smul_mem_prismSigma11 (p : Heisenberg) :
    ∃ S : IsomHeisenberg, (S : PU21) ∈ picardStabInf 11 ∧ S • p ∈ prismSigma11 := by
  obtain ⟨S, hS, hp⟩ := exists_smul_mem_prismSigma11 p; rw [stabGenSubgroup11_def] at hS
  exact ⟨S, closure_quad_le_comap_picardStabInf r1Heis11_mem_picardStabInf
    r2Heis11_mem_picardStabInf r3Heis11_mem_picardStabInf tHeis11_mem_picardStabInf hS, hp⟩

end GeneratorMembership

/-! ### 2. Normal-Form Factorization, Injectivity, and Stabilizer Generation -/

section StabilizerGeneration

private lemma isomC_eq_of_entries {A B : IsomC}
    (h00 : A.1.val 0 0 = B.1.val 0 0) (h01 : A.1.val 0 1 = B.1.val 0 1) : A = B := by
  have hA := mem_IsomC_iff.mp A.2; have hB := mem_IsomC_iff.mp B.2
  apply Subtype.ext; apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  exacts [h00, h01, hA.1.trans hB.1.symm, hA.2.1.trans hB.2.1.symm]

private lemma vert_zpow_coe (L : ℝ) (k : ℤ) :
    (((IsomHeisenberg.mk 1 ⟨0, L⟩) ^ k : IsomHeisenberg) : PU21) =
      PU21.mk (heisenbergTrans ⟨0, (k : ℝ) * L⟩) := by
  let ψ : Multiplicative ℤ →* IsomHeisenberg :=
    { toFun := fun m ↦ IsomHeisenberg.mk 1 ⟨0, ((m.toAdd : ℤ) : ℝ) * L⟩
      map_one' := Subtype.ext <| by
        change PU21.mk (isomHeisMat 1 ⟨0, ((0 : ℤ) : ℝ) * L⟩) = 1; rw [Int.cast_zero, zero_mul]
        change PU21.mk (isomHeisMat 1 1) = 1
        rw [isomHeisMat_def, map_one, map_one, mul_one, map_one]
      map_mul' := fun a b ↦ by
        rw [IsomHeisenberg_mul]; congr 1; · exact (mul_one 1).symm
        · apply Heisenberg.ext (by simp); change ((a.toAdd + b.toAdd : ℤ) : ℝ) * L = _
          simp only [Int.cast_add, Heisenberg.t_mul, star_zero, mul_zero, Complex.zero_im, add_zero]
          ring }
  have h1 : ψ (Multiplicative.ofAdd (1 : ℤ)) = IsomHeisenberg.mk 1 ⟨0, L⟩ := by simp [ψ]
  have hk : ψ (Multiplicative.ofAdd k) = IsomHeisenberg.mk 1 ⟨0, (k : ℝ) * L⟩ := rfl
  have hz : (IsomHeisenberg.mk 1 ⟨0, L⟩) ^ k = IsomHeisenberg.mk 1 ⟨0, (k : ℝ) * L⟩ := by
    rw [← h1, ← hk, ← ψ.map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
  rw [hz, IsomHeisenberg.mk_coe, isomHeisMat_def, map_one, mul_one]

private lemma exists_bool_rot_entry {A : IsomC} {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≠ 3)
    (hAQ : A ∈ IsomQuadInt d) :
    ∃ ε : Bool, ((negCircle ^ (if ε then (1 : ℤ) else 0) : Circle) : ℂ) = A.1.val 0 0 := by
  rcases eq_one_or_neg_one_of_mem_quadIntSubring_of_norm_eq_one hd2 hd3 hAQ.1 A.2.2.2 with h1 | hm1
  exacts [⟨false, by simp [h1]⟩, ⟨true, by simp [hm1]⟩]

private lemma exists_normalForm_of_planar_lift {d : ℕ}
    {R1 R2 R3 : IsomHeisenberg} (T : IsomHeisenberg) {r1 r2 r3 : IsomC}
    (hR1 : (R1 : PU21) ∈ picardStabInf d) (hR2 : (R2 : PU21) ∈ picardStabInf d)
    (hR3 : (R3 : PU21) ∈ picardStabInf d)
    (hpi1 : piStar R1 = r1) (hpi2 : piStar R2 = r2) (hpi3 : piStar R3 = r3)
    (hT : T = IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt d⟩)
    (G : picardStabInf d) {m n : ℤ} {ε : Bool}
    (hplan : (r2 * r1) ^ m * (r3 * r1) ^ n * r1 ^ (if ε then (1 : ℤ) else 0) = picardPiStar d G) :
    ∃ k : ℤ, picardStabInfToIsomHeis d G =
      T ^ k * (R2 * R1) ^ m * (R3 * R1) ^ n * (if ε then R1 else 1) := by
  let W : IsomHeisenberg := (R2 * R1) ^ m * (R3 * R1) ^ n * (if ε then R1 else 1)
  have hle : Subgroup.closure {R1, R2, R3} ≤ (picardStabInf d).comap IsomHeisenberg.subtype := by
    rw [Subgroup.closure_le]; rintro y (rfl | rfl | rfl) <;> assumption
  have hW_mem : (W : PU21) ∈ picardStabInf d := by
    refine hle (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_)
    · exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) m
    · exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) n
    · split_ifs; exacts [Subgroup.subset_closure (by simp), Subgroup.one_mem _]
  let W' : picardStabInf d := ⟨(W : PU21), hW_mem⟩
  have hW_inc : picardStabInfToIsomHeis d W' = W := Subtype.ext rfl
  have hpi_ite : piStar (if ε then R1 else 1) = r1 ^ (if ε then (1 : ℤ) else 0) := by
    cases ε <;> simp [hpi1]
  have hpiW : picardPiStar d W' = picardPiStar d G := by
    rw [picardPiStar_apply, hW_inc]
    simpa only [W, map_mul, map_zpow, hpi1, hpi2, hpi3, hpi_ite] using hplan
  have hker : G * W'⁻¹ ∈ (picardPiStar d).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpiW, mul_inv_cancel]
  obtain ⟨k, hk⟩ := (mem_ker_picardPiStar_iff (G * W'⁻¹)).mp hker
  have hTk : (T ^ k : IsomHeisenberg) = picardStabInfToIsomHeis d (G * W'⁻¹) :=
    Subtype.ext (by rw [hT, vert_zpow_coe, coe_picardStabInfToIsomHeis, hk])
  refine ⟨k, ?_⟩
  have hGW : picardStabInfToIsomHeis d G = T ^ k * W := by
    rw [hTk, map_mul, map_inv, hW_inc, inv_mul_cancel_right]
  simpa only [W, mul_assoc] using hGW

private lemma exists_normalForm_stab2 (G : picardStabInf 2) :
    ∃ (k m n : ℤ) (ε : Bool), picardStabInfToIsomHeis 2 G =
      tHeis2 ^ k * (r2Heis2 * r1Heis2) ^ m * (r3Heis2 * r1Heis2) ^ n *
        (if ε then r1Heis2 else 1) := by
  obtain ⟨hAQ, _, n, ⟨m, rfl⟩, h01⟩ :=
    (mem_range_picardPiStar_iff_of_mod_four_eq_two (by decide)).mp ⟨G, rfl⟩
  obtain ⟨ε, h00⟩ := exists_bool_rot_entry (by decide) (by decide) hAQ
  have hplan : (r2Planar2 * r1Planar2) ^ m * (r3Planar2 * r1Planar2) ^ n *
      r1Planar2 ^ (if ε then (1 : ℤ) else 0) = picardPiStar 2 G := by
    rw [planar2_isom_factorization]; refine isomC_eq_of_entries (by simpa using h00) ?_
    rw [IsomC.mk_apply_zero_one, h01, ← i_mul_sqrt_two_eq_quadGen]; push_cast; ring
  obtain ⟨k, hk⟩ := exists_normalForm_of_planar_lift tHeis2
    r1Heis2_mem_picardStabInf r2Heis2_mem_picardStabInf r3Heis2_mem_picardStabInf
    piStar_R1_2 piStar_R2_2 piStar_R3_2 (by rw [tHeis2_def]; norm_num) G hplan
  exact ⟨k, m, n, ε, hk⟩

private lemma exists_normalForm_stab7 (G : picardStabInf 7) :
    ∃ (k m n : ℤ) (ε : Bool), picardStabInfToIsomHeis 7 G =
      tHeis7 ^ k * (r2Heis7 * r1Heis7) ^ m * (r3Heis7 * r1Heis7) ^ n *
        (if ε then r1Heis7 else 1) := by
  have hAQ : picardPiStar 7 G ∈ IsomQuadInt 7 := picardPiStar_range_le_isomQuadInt 7 ⟨G, rfl⟩
  obtain ⟨m, n, h01⟩ := hAQ.2; obtain ⟨ε, h00⟩ := exists_bool_rot_entry (by decide) (by decide) hAQ
  have hplan : (r2Planar7 * r1Planar7) ^ m * (r3Planar7 * r1Planar7) ^ n *
      r1Planar7 ^ (if ε then (1 : ℤ) else 0) = picardPiStar 7 G := by
    rw [planar7_isom_factorization]; refine isomC_eq_of_entries (by simpa using h00) ?_
    rw [IsomC.mk_apply_zero_one, h01, ← omega7_eq_quadGen]
  obtain ⟨k, hk⟩ := exists_normalForm_of_planar_lift tHeis7
    r1Heis7_mem_picardStabInf r2Heis7_mem_picardStabInf r3Heis7_mem_picardStabInf
    piStar_R1_7 piStar_R2_7 piStar_R3_7 (by rw [tHeis7_def]; norm_num) G hplan
  exact ⟨k, m, n, ε, hk⟩

private lemma exists_normalForm_stab11 (G : picardStabInf 11) :
    ∃ (k m n : ℤ) (ε : Bool), picardStabInfToIsomHeis 11 G =
      tHeis11 ^ k * (r2Heis11 * r1Heis11) ^ m * (r3Heis11 * r1Heis11) ^ n *
        (if ε then r1Heis11 else 1) := by
  have hAQ : picardPiStar 11 G ∈ IsomQuadInt 11 := picardPiStar_range_le_isomQuadInt 11 ⟨G, rfl⟩
  obtain ⟨m, n, h01⟩ := hAQ.2; obtain ⟨ε, h00⟩ := exists_bool_rot_entry (by decide) (by decide) hAQ
  have hplan : (r2Planar11 * r1Planar11) ^ m * (r3Planar11 * r1Planar11) ^ n *
      r1Planar11 ^ (if ε then (1 : ℤ) else 0) = picardPiStar 11 G := by
    rw [planar11_isom_factorization]; refine isomC_eq_of_entries (by simpa using h00) ?_
    rw [IsomC.mk_apply_zero_one, h01, ← omega11_eq_quadGen]
  obtain ⟨k, hk⟩ := exists_normalForm_of_planar_lift tHeis11
    r1Heis11_mem_picardStabInf r2Heis11_mem_picardStabInf r3Heis11_mem_picardStabInf
    piStar_R1_11 piStar_R2_11 piStar_R3_11 (by rw [tHeis11_def]; norm_num) G hplan
  exact ⟨k, m, n, ε, hk⟩

private lemma picardStabInf_eq_closure_of_normalForm {d : ℕ} {R1 R2 R3 T : IsomHeisenberg}
    (h1 : (R1 : PU21) ∈ picardStabInf d) (h2 : (R2 : PU21) ∈ picardStabInf d)
    (h3 : (R3 : PU21) ∈ picardStabInf d) (hT : (T : PU21) ∈ picardStabInf d)
    (hnf : ∀ G : picardStabInf d, ∃ (k m n : ℤ) (ε : Bool),
      picardStabInfToIsomHeis d G =
        T ^ k * (R2 * R1) ^ m * (R3 * R1) ^ n * (if ε then R1 else 1)) :
    picardStabInf d = Subgroup.closure {(R1 : PU21), (R2 : PU21), (R3 : PU21), (T : PU21)} := by
  refine le_antisymm ?_ (by rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl | rfl) <;>
    assumption)
  intro g hg; obtain ⟨k, m, n, ε, hG⟩ := hnf ⟨g, hg⟩
  have hg_eq : g = ((T ^ k * (R2 * R1) ^ m * (R3 * R1) ^ n *
      (if ε then R1 else 1) : IsomHeisenberg) : PU21) := by
    simpa using congrArg (fun x : IsomHeisenberg ↦ (x : PU21)) hG
  rw [hg_eq]; push_cast
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) ?_
  · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k
  · exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) m
  · exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) n
  · cases ε
    · simp
    · simpa using Subgroup.subset_closure (by simp)

/-- The cusp stabilizer $(\Gamma_2)_\infty$ is generated by
$R_1^{(2)}, R_2^{(2)}, R_3^{(2)}, T^{(2)}$. -/
theorem picardStabInf_two_eq_closure :
    picardStabInf 2 =
      Subgroup.closure {(r1Heis2 : PU21), (r2Heis2 : PU21), (r3Heis2 : PU21), (tHeis2 : PU21)} :=
  picardStabInf_eq_closure_of_normalForm r1Heis2_mem_picardStabInf r2Heis2_mem_picardStabInf
    r3Heis2_mem_picardStabInf tHeis2_mem_picardStabInf exists_normalForm_stab2

/-- The cusp stabilizer $(\Gamma_7)_\infty$ is generated by
$R_1^{(7)}, R_2^{(7)}, R_3^{(7)}, T^{(7)}$. -/
theorem picardStabInf_seven_eq_closure :
    picardStabInf 7 =
      Subgroup.closure {(r1Heis7 : PU21), (r2Heis7 : PU21), (r3Heis7 : PU21), (tHeis7 : PU21)} :=
  picardStabInf_eq_closure_of_normalForm r1Heis7_mem_picardStabInf r2Heis7_mem_picardStabInf
    r3Heis7_mem_picardStabInf tHeis7_mem_picardStabInf exists_normalForm_stab7

/-- The cusp stabilizer $(\Gamma_{11})_\infty$ is generated by
$R_1^{(11)}, R_2^{(11)}, R_3^{(11)}, T^{(11)}$. -/
theorem picardStabInf_eleven_eq_closure :
    picardStabInf 11 = Subgroup.closure
      {(r1Heis11 : PU21), (r2Heis11 : PU21), (r3Heis11 : PU21), (tHeis11 : PU21)} :=
  picardStabInf_eq_closure_of_normalForm r1Heis11_mem_picardStabInf r2Heis11_mem_picardStabInf
    r3Heis11_mem_picardStabInf tHeis11_mem_picardStabInf exists_normalForm_stab11

private lemma normalForm_isomHeis_inj_aux {R1 R2 R3 T : IsomHeisenberg} {r1 r2 r3 : IsomC}
    {a b : ℂ} {L : ℝ}
    (hpi1 : piStar R1 = r1) (hpi2 : piStar R2 = r2) (hpi3 : piStar R3 = r3) (hpiT : piStar T = 1)
    (hT : T = IsomHeisenberg.mk 1 ⟨0, L⟩) (hL : L ≠ 0)
    (haim : a.im = 0) (hare : a.re ≠ 0) (hbim : b.im ≠ 0)
    (hfact : ∀ m n j : ℤ,
      (r2 * r1) ^ m * (r3 * r1) ^ n * r1 ^ j = IsomC.mk (negCircle ^ j) ((m : ℂ) * a + (n : ℂ) * b))
    {k₁ k₂ m₁ m₂ n₁ n₂ : ℤ} {ε₁ ε₂ : Bool}
    (h : T ^ k₁ * (R2 * R1) ^ m₁ * (R3 * R1) ^ n₁ * (if ε₁ then R1 else 1) =
        T ^ k₂ * (R2 * R1) ^ m₂ * (R3 * R1) ^ n₂ * (if ε₂ then R1 else 1)) :
    k₁ = k₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ ε₁ = ε₂ := by
  have hpi_ite : ∀ ε : Bool, piStar (if ε then R1 else 1) = r1 ^ (if ε then (1 : ℤ) else 0) :=
    fun ε ↦ by cases ε <;> simp [hpi1]
  have hpi_eq : IsomC.mk (negCircle ^ (if ε₁ then (1 : ℤ) else 0)) ((m₁ : ℂ) * a + (n₁ : ℂ) * b) =
      IsomC.mk (negCircle ^ (if ε₂ then (1 : ℤ) else 0)) ((m₂ : ℂ) * a + (n₂ : ℂ) * b) := by
    simpa only [map_mul, map_zpow, hpiT, one_zpow, one_mul, hpi1, hpi2, hpi3, hpi_ite, hfact]
      using congrArg piStar h
  have h00 := congrArg (fun M : IsomC ↦ M.1.val 0 0) hpi_eq
  rw [IsomC.mk_apply_zero_zero, IsomC.mk_apply_zero_zero] at h00
  have hε : ε₁ = ε₂ := by cases ε₁ <;> cases ε₂ <;> simp at h00 ⊢ <;> norm_num at h00
  have h01 := congrArg (fun M : IsomC ↦ M.1.val 0 1) hpi_eq
  rw [IsomC.mk_apply_zero_one, IsomC.mk_apply_zero_one] at h01
  have him := congrArg Complex.im h01
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, haim,
    mul_zero, zero_mul, add_zero, zero_add] at him
  have hn : n₁ = n₂ := Int.cast_injective (mul_right_cancel₀ hbim him)
  subst hn hε
  have hre := congrArg Complex.re (add_right_cancel h01)
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero] at hre
  have hm : m₁ = m₂ := Int.cast_injective (mul_right_cancel₀ hare hre)
  subst hm
  have hTk : T ^ k₁ = T ^ k₂ := by
    have hassoc : ∀ k : ℤ, T ^ k * (R2 * R1) ^ m₁ * (R3 * R1) ^ n₁ * (if ε₁ then R1 else 1) =
        T ^ k * ((R2 * R1) ^ m₁ * (R3 * R1) ^ n₁ * (if ε₁ then R1 else 1)) := fun _ ↦ by
      simp only [mul_assoc]
    rw [hassoc, hassoc] at h; exact mul_right_cancel h
  have hPU : PU21.mk (isomHeisMat 1 ⟨0, (k₁ : ℝ) * L⟩) =
      PU21.mk (isomHeisMat 1 ⟨0, (k₂ : ℝ) * L⟩) := by
    have hc := congrArg (fun x : IsomHeisenberg ↦ (x : PU21)) hTk
    rwa [hT, vert_zpow_coe, vert_zpow_coe, ← mul_one (heisenbergTrans ⟨0, (k₁ : ℝ) * L⟩),
      ← mul_one (heisenbergTrans ⟨0, (k₂ : ℝ) * L⟩), ← map_one heisenbergRot, ← isomHeisMat_def,
      ← isomHeisMat_def] at hc
  exact ⟨Int.cast_injective (mul_right_cancel₀ hL
    (congrArg Heisenberg.t (mk_isomHeisMat_inj hPU).2)), rfl, rfl, rfl⟩

/-- Uniqueness of normal-form parameters in `IsomHeisenberg` for $d = 2$. -/
theorem normalForm_isomHeis2_inj {k₁ k₂ m₁ m₂ n₁ n₂ : ℤ} {ε₁ ε₂ : Bool}
    (h : tHeis2 ^ k₁ * (r2Heis2 * r1Heis2) ^ m₁ * (r3Heis2 * r1Heis2) ^ n₁ *
          (if ε₁ then r1Heis2 else 1) =
        tHeis2 ^ k₂ * (r2Heis2 * r1Heis2) ^ m₂ * (r3Heis2 * r1Heis2) ^ n₂ *
          (if ε₂ then r1Heis2 else 1)) : k₁ = k₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ ε₁ = ε₂ :=
  normalForm_isomHeis_inj_aux piStar_R1_2 piStar_R2_2 piStar_R3_2 piStar_T_2 tHeis2_def
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    (a := 2) (b := Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
    (by simp) (by norm_num) (by simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'])
    (fun m n j ↦ by rw [planar2_isom_factorization, mul_comm (m : ℂ) 2]) h

/-- Uniqueness of normal-form parameters in `IsomHeisenberg` for $d = 7$. -/
theorem normalForm_isomHeis7_inj {k₁ k₂ m₁ m₂ n₁ n₂ : ℤ} {ε₁ ε₂ : Bool}
    (h : tHeis7 ^ k₁ * (r2Heis7 * r1Heis7) ^ m₁ * (r3Heis7 * r1Heis7) ^ n₁ *
          (if ε₁ then r1Heis7 else 1) =
        tHeis7 ^ k₂ * (r2Heis7 * r1Heis7) ^ m₂ * (r3Heis7 * r1Heis7) ^ n₂ *
          (if ε₂ then r1Heis7 else 1)) : k₁ = k₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ ε₁ = ε₂ :=
  normalForm_isomHeis_inj_aux piStar_R1_7 piStar_R2_7 piStar_R3_7 piStar_T_7 tHeis7_def
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') (a := 1) (b := omega7)
    (by simp) (by norm_num)
    (by rw [omega7_im]; exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero)
    (fun m n j ↦ by simpa using planar7_isom_factorization m n j) h

/-- Uniqueness of normal-form parameters in `IsomHeisenberg` for $d = 11$. -/
theorem normalForm_isomHeis11_inj {k₁ k₂ m₁ m₂ n₁ n₂ : ℤ} {ε₁ ε₂ : Bool}
    (h : tHeis11 ^ k₁ * (r2Heis11 * r1Heis11) ^ m₁ * (r3Heis11 * r1Heis11) ^ n₁ *
          (if ε₁ then r1Heis11 else 1) =
        tHeis11 ^ k₂ * (r2Heis11 * r1Heis11) ^ m₂ * (r3Heis11 * r1Heis11) ^ n₂ *
          (if ε₂ then r1Heis11 else 1)) : k₁ = k₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ ε₁ = ε₂ :=
  normalForm_isomHeis_inj_aux piStar_R1_11 piStar_R2_11 piStar_R3_11 piStar_T_11 tHeis11_def
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') (a := 1) (b := omega11)
    (by simp) (by norm_num)
    (by rw [omega11_im]; exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero)
    (fun m n j ↦ by simpa using planar11_isom_factorization m n j) h

end StabilizerGeneration

/-! ### 3. Explicit Group Presentations of `picardStabInf d` (`d = 2, 7, 11`) -/

section GroupPresentations

/-- Four-element generator alphabet $\{r_1, r_2, r_3, t\}$ for the cusp-stabilizer presentations
of $(\Gamma_d)_\infty$. -/
inductive StabGen : Type
  | r1 | r2 | r3 | t
  deriving DecidableEq, Repr

/-- Defining relation set in `FreeGroup StabGen` for the presentation of $(\Gamma_2)_\infty$. -/
def stabRels2 : Set (FreeGroup StabGen) :=
  {(FreeGroup.of StabGen.r1) ^ 2, (FreeGroup.of StabGen.r2) ^ 2, (FreeGroup.of StabGen.r3) ^ 2,
   ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r1⁆,
   ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r2⁆,
   ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r3⁆,
   ((FreeGroup.of StabGen.t) ^ 2 * FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 *
     FreeGroup.of StabGen.r2) ^ 2}

/-- Defining relation set in `FreeGroup StabGen` for the presentation of $(\Gamma_7)_\infty$. -/
def stabRels7 : Set (FreeGroup StabGen) :=
  {(FreeGroup.of StabGen.r1) ^ 2, (FreeGroup.of StabGen.r3) ^ 2,
   ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r1⁆,
   ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r3⁆,
   FreeGroup.of StabGen.t * ((FreeGroup.of StabGen.r2) ^ 2)⁻¹,
   (FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 * FreeGroup.of StabGen.r2) ^ 2}

/-- Defining relation set in `FreeGroup StabGen` for the presentation of $(\Gamma_{11})_\infty$. -/
def stabRels11 : Set (FreeGroup StabGen) :=
  {(FreeGroup.of StabGen.r1) ^ 2, ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r1⁆,
   FreeGroup.of StabGen.t * ((FreeGroup.of StabGen.r2) ^ 2)⁻¹,
   FreeGroup.of StabGen.t * ((FreeGroup.of StabGen.r3) ^ 2)⁻¹,
   FreeGroup.of StabGen.t *
     ((FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 * FreeGroup.of StabGen.r2) ^ 2)⁻¹}

theorem stabRels2_def : stabRels2 =
    {(FreeGroup.of StabGen.r1) ^ 2, (FreeGroup.of StabGen.r2) ^ 2, (FreeGroup.of StabGen.r3) ^ 2,
     ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r1⁆,
     ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r2⁆,
     ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r3⁆,
     ((FreeGroup.of StabGen.t) ^ 2 * FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 *
       FreeGroup.of StabGen.r2) ^ 2} := rfl

theorem stabRels7_def : stabRels7 =
    {(FreeGroup.of StabGen.r1) ^ 2, (FreeGroup.of StabGen.r3) ^ 2,
     ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r1⁆,
     ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r3⁆,
     FreeGroup.of StabGen.t * ((FreeGroup.of StabGen.r2) ^ 2)⁻¹,
     (FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 * FreeGroup.of StabGen.r2) ^ 2} := rfl

theorem stabRels11_def : stabRels11 =
    {(FreeGroup.of StabGen.r1) ^ 2, ⁅FreeGroup.of StabGen.t, FreeGroup.of StabGen.r1⁆,
     FreeGroup.of StabGen.t * ((FreeGroup.of StabGen.r2) ^ 2)⁻¹,
     FreeGroup.of StabGen.t * ((FreeGroup.of StabGen.r3) ^ 2)⁻¹,
     FreeGroup.of StabGen.t *
       ((FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 * FreeGroup.of StabGen.r2) ^ 2)⁻¹} :=
  rfl

private lemma conj_zpow_eq {G : Type*} [Group G] (g a : G) (m : ℤ) :
    g * a ^ m * g⁻¹ = (g * a * g⁻¹) ^ m :=
  (⟨⟨fun u ↦ g * u * g⁻¹, by group⟩, fun _ _ ↦ by group⟩ : G →* G).map_zpow a m

private lemma r1_conj_pair {G : Type*} [Group G] {r₁ r t : G} {c : ℤ}
    (hr₁ : r₁ * r₁ = 1) (hr : r ^ 2 = t ^ c) (ht₁ : Commute t r₁) :
    r₁ * (r * r₁) * r₁ = t ^ c * (r * r₁)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  calc (r₁ * (r * r₁) * r₁) * (r * r₁) = r₁ * r * (r₁ * r₁) * r * r₁ := by group
    _ = (r₁ * t ^ c) * r₁ := by rw [hr₁, mul_one, mul_assoc r₁ r r, ← sq, hr]
    _ = t ^ c := by rw [(ht₁.zpow_left c).symm.eq, mul_assoc, hr₁, mul_one]

private lemma r1_mul_zpow_pair {G : Type*} [Group G] {r₁ u t : G} {c : ℤ}
    (hr₁ : r₁ * r₁ = 1) (htu : Commute t u) (hconj : r₁ * u * r₁ = t ^ c * u⁻¹) (m : ℤ) :
    r₁ * u ^ m = t ^ (c * m) * u ^ (-m) * r₁ := by
  have hr₁_inv : r₁⁻¹ = r₁ := inv_eq_of_mul_eq_one_right hr₁
  have hcm : r₁ * u ^ m * r₁ = t ^ (c * m) * u ^ (-m) := by
    calc r₁ * u ^ m * r₁ = (r₁ * u * r₁⁻¹) ^ m := by rw [← conj_zpow_eq, hr₁_inv]
      _ = (t ^ c) ^ m * (u⁻¹) ^ m := by rw [hr₁_inv, hconj, ((htu.zpow_left c).inv_right).mul_zpow]
      _ = t ^ (c * m) * u ^ (-m) := by rw [← zpow_mul, ← zpow_neg_one u, ← zpow_mul, neg_one_mul]
  rw [← hcm, mul_assoc, hr₁, mul_one]

private lemma abstract_normalForm_closure {G : Type*} [Group G] {r₁ r₂ r₃ t : G} {α β γ : ℤ}
    (hr₁_sq : r₁ ^ 2 = 1) (hr₂_sq : r₂ ^ 2 = t ^ α) (hr₃_sq : r₃ ^ 2 = t ^ β)
    (ht₁ : Commute t r₁) (ht₂ : Commute t r₂) (ht₃ : Commute t r₃)
    (hrel : (r₁ * r₃ * r₂) ^ 2 = t ^ γ) :
    ∀ g ∈ Subgroup.closure {r₁, r₂, r₃, t}, ∃ (k m n : ℤ) (ε : Bool),
      g = t ^ k * (r₂ * r₁) ^ m * (r₃ * r₁) ^ n * (if ε then r₁ else 1) := by
  have hr₁ : r₁ * r₁ = 1 := by simpa [sq] using hr₁_sq
  have hr₁_inv : r₁⁻¹ = r₁ := inv_eq_of_mul_eq_one_right hr₁
  let x : G := r₂ * r₁; let y : G := r₃ * r₁
  have hx_r₁ : x * r₁ = r₂ := by dsimp [x]; rw [mul_assoc, hr₁, mul_one]
  have hy_r₁ : y * r₁ = r₃ := by dsimp [y]; rw [mul_assoc, hr₁, mul_one]
  have htx : Commute t x := ht₂.mul_right ht₁; have hty : Commute t y := ht₃.mul_right ht₁
  have hconj_x : r₁ * x * r₁ = t ^ α * x⁻¹ := r1_conj_pair hr₁ hr₂_sq ht₁
  have hconj_y : r₁ * y * r₁ = t ^ β * y⁻¹ := r1_conj_pair hr₁ hr₃_sq ht₁
  have hr₁_xpow := r1_mul_zpow_pair hr₁ htx hconj_x
  have hr₁_ypow := r1_mul_zpow_pair hr₁ hty hconj_y
  have h132 : r₁ * r₃ * r₂ = t ^ β * y⁻¹ * x * r₁ := by
    rw [← hy_r₁, ← hx_r₁, show r₁ * (y * r₁) * (x * r₁) = (r₁ * y * r₁) * x * r₁ by group, hconj_y]
  have hr₁_yinv : r₁ * y⁻¹ * r₁ = t ^ (-β) * y := by
    have h := hr₁_ypow (-1); rw [zpow_neg_one, mul_neg_one, neg_neg, zpow_one] at h
    rw [show r₁ * y⁻¹ * r₁ = (r₁ * y⁻¹) * r₁ from rfl, h, mul_assoc, hr₁, mul_one]
  have hrel_xy : t ^ γ = t ^ (α + β) * (y⁻¹ * x * y * x⁻¹) := by
    have hc1 := ((hty.inv_right.mul_right htx).mul_right ht₁).zpow_left β
    have hc2 := (hty.inv_right.mul_right htx).zpow_left (-β)
    have hc3 := ((hty.inv_right.mul_right htx).mul_right hty).zpow_left α
    calc t ^ γ = t ^ β * ((y⁻¹ * x * r₁) * t ^ β) * (y⁻¹ * x * r₁) := by
          rw [← hrel, sq, h132]; group
      _ = t ^ β * t ^ β * (y⁻¹ * x) * (r₁ * y⁻¹ * x * r₁) := by rw [hc1.symm.eq]; group
      _ = t ^ β * t ^ β * (y⁻¹ * x) * ((r₁ * y⁻¹ * r₁) * (r₁ * x * r₁)) := by
        congr 1; calc r₁ * y⁻¹ * x * r₁ = r₁ * y⁻¹ * (r₁ * r₁) * x * r₁ := by rw [hr₁, mul_one]
          _ = (r₁ * y⁻¹ * r₁) * (r₁ * x * r₁) := by group
      _ = t ^ β * t ^ β * ((y⁻¹ * x) * t ^ (-β)) * y * (t ^ α * x⁻¹) := by
        rw [hr₁_yinv, hconj_x]; group
      _ = t ^ β * t ^ β * t ^ (-β) * ((y⁻¹ * x * y) * t ^ α) * x⁻¹ := by rw [hc2.symm.eq]; group
      _ = (t ^ β * t ^ β * t ^ (-β) * t ^ α) * (y⁻¹ * x * y * x⁻¹) := by rw [hc3.symm.eq]; group
      _ = t ^ (α + β) * (y⁻¹ * x * y * x⁻¹) := by
        congr 1; simp only [← zpow_add]; congr 1; ring
  let δ : ℤ := α + β - γ
  have hyx : y * x = t ^ δ * x * y := by
    have hstep : t ^ (α + β) * 1 = t ^ (α + β) * (y⁻¹ * (t ^ δ * x * y) * x⁻¹) := by
      rw [mul_one]
      calc t ^ (α + β) = t ^ δ * t ^ γ := by rw [← zpow_add]; congr 1; dsimp [δ]; ring
        _ = (t ^ δ * t ^ (α + β)) * (y⁻¹ * x * y * x⁻¹) := by rw [hrel_xy]; group
        _ = (t ^ (α + β) * t ^ δ) * (y⁻¹ * x * y * x⁻¹) := by rw [← zpow_add, ← zpow_add, add_comm]
        _ = t ^ (α + β) * ((t ^ δ * y⁻¹) * x * y * x⁻¹) := by group
        _ = t ^ (α + β) * (y⁻¹ * (t ^ δ * x * y) * x⁻¹) := by
          rw [(hty.inv_right.zpow_left δ).eq]; group
    calc y * x = y * 1 * x := by group
      _ = t ^ δ * x * y := by rw [mul_left_cancel hstep]; group
  have hy_xpow : ∀ m : ℤ, y * x ^ m = t ^ (δ * m) * x ^ m * y := fun m ↦ by
    have hm : y * x ^ m * y⁻¹ = t ^ (δ * m) * x ^ m := by
      rw [conj_zpow_eq y x m, show y * x * y⁻¹ = t ^ δ * x by rw [hyx]; group,
        ((htx.zpow_left δ).mul_zpow m), ← zpow_mul]
    rw [← hm]; group
  have hyinv_xpow : ∀ m : ℤ, y⁻¹ * x ^ m = t ^ (-δ * m) * x ^ m * y⁻¹ := fun m ↦ by
    have hc : y⁻¹ * x * (y⁻¹)⁻¹ = t ^ (-δ) * x := by
      calc y⁻¹ * x * (y⁻¹)⁻¹ = y⁻¹ * ((t ^ (-δ) * t ^ δ) * x * y) := by
            rw [← zpow_add, neg_add_cancel, zpow_zero]; group
        _ = y⁻¹ * (t ^ (-δ) * (t ^ δ * x * y)) := by group
        _ = y⁻¹ * (t ^ (-δ) * (y * x)) := by rw [← hyx]
        _ = y⁻¹ * ((t ^ (-δ) * y) * x) := by group
        _ = y⁻¹ * ((y * t ^ (-δ)) * x) := by rw [(hty.zpow_left (-δ)).eq]
        _ = t ^ (-δ) * x := by group
    have hm : y⁻¹ * x ^ m * (y⁻¹)⁻¹ = t ^ (-δ * m) * x ^ m := by
      rw [conj_zpow_eq y⁻¹ x m, hc, ((htx.zpow_left (-δ)).mul_zpow m), ← zpow_mul]
    rw [← hm]; group
  let NF : Set G := { g | ∃ (k m n : ℤ) (ε : Bool),
    g = t ^ k * x ^ m * y ^ n * (if ε then r₁ else 1) }
  let M : Subgroup G :=
    { carrier := { g | ∀ w ∈ NF, g * w ∈ NF ∧ g⁻¹ * w ∈ NF }
      one_mem' := fun w hw ↦ ⟨by simpa using hw, by simpa using hw⟩
      mul_mem' := fun {a b} ha hb w hw ↦
        ⟨by rw [mul_assoc]; exact (ha _ (hb w hw).1).1,
         by rw [mul_inv_rev, mul_assoc]; exact (hb _ (ha w hw).2).2⟩
      inv_mem' := fun {a} ha w hw ↦ ⟨(ha w hw).2, by simpa using (ha w hw).1⟩ }
  have htM : t ∈ M := fun _ ⟨k, m, n, ε, hw⟩ ↦ by
    subst hw; exact ⟨⟨k + 1, m, n, ε, by group⟩, ⟨k - 1, m, n, ε, by group⟩⟩
  have hxM : x ∈ M := fun _ ⟨k, m, n, ε, hw⟩ ↦ by
    subst hw; refine ⟨⟨k, m + 1, n, ε, ?_⟩, ⟨k, m - 1, n, ε, ?_⟩⟩
    · rw [show x * (t ^ k * x ^ m * y ^ n * (if ε then r₁ else 1)) =
        (x * t ^ k) * (x ^ m * y ^ n * (if ε then r₁ else 1)) by group, (htx.zpow_left k).symm.eq]
      group
    · rw [show x⁻¹ * (t ^ k * x ^ m * y ^ n * (if ε then r₁ else 1)) =
        (x⁻¹ * t ^ k) * (x ^ m * y ^ n * (if ε then r₁ else 1)) by group,
        (htx.inv_right.zpow_left k).symm.eq]; group
  have hyM : y ∈ M := fun _ ⟨k, m, n, ε, hw⟩ ↦ by
    subst hw; refine ⟨⟨k + δ * m, m, n + 1, ε, ?_⟩, ⟨k + (-δ * m), m, n - 1, ε, ?_⟩⟩
    · calc y * (t ^ k * x ^ m * y ^ n * (if ε then r₁ else 1))
          = (y * t ^ k) * x ^ m * y ^ n * (if ε then r₁ else 1) := by group
        _ = t ^ k * (y * x ^ m) * y ^ n * (if ε then r₁ else 1) := by
          rw [(hty.zpow_left k).symm.eq]; group
        _ = t ^ (k + δ * m) * x ^ m * y ^ (n + 1) * (if ε then r₁ else 1) := by rw [hy_xpow]; group
    · calc y⁻¹ * (t ^ k * x ^ m * y ^ n * (if ε then r₁ else 1))
          = (y⁻¹ * t ^ k) * x ^ m * y ^ n * (if ε then r₁ else 1) := by group
        _ = t ^ k * (y⁻¹ * x ^ m) * y ^ n * (if ε then r₁ else 1) := by
          rw [(hty.inv_right.zpow_left k).symm.eq]; group
        _ = t ^ (k + (-δ * m)) * x ^ m * y ^ (n - 1) * (if ε then r₁ else 1) := by
          rw [hyinv_xpow]; group
  have hr₁_nf : ∀ w ∈ NF, r₁ * w ∈ NF := fun _ ⟨k, m, n, ε, hw⟩ ↦ by
    subst hw; refine ⟨k + α * m + β * n, -m, -n, !ε, ?_⟩
    have hc2 := ((htx.zpow_right (-m)).zpow_left (β * n)).symm.eq
    have hite : r₁ * (if ε then r₁ else 1) = (if !ε then r₁ else 1) := by cases ε <;> simp [hr₁]
    calc r₁ * (t ^ k * x ^ m * y ^ n * (if ε then r₁ else 1))
        = (r₁ * t ^ k) * x ^ m * y ^ n * (if ε then r₁ else 1) := by group
      _ = t ^ k * (r₁ * x ^ m) * y ^ n * (if ε then r₁ else 1) := by
        rw [(ht₁.zpow_left k).symm.eq]; group
      _ = (t ^ k * t ^ (α * m)) * x ^ (-m) * (r₁ * y ^ n) * (if ε then r₁ else 1) := by
        rw [hr₁_xpow]; group
      _ = t ^ (k + α * m) * (x ^ (-m) * t ^ (β * n)) * y ^ (-n) *
            (r₁ * (if ε then r₁ else 1)) := by rw [← zpow_add, hr₁_ypow]; group
      _ = t ^ (k + α * m + β * n) * x ^ (-m) * y ^ (-n) * (if !ε then r₁ else 1) := by
        rw [hc2, hite, ← mul_assoc (t ^ (k + α * m)), ← zpow_add]
  have hr₁M : r₁ ∈ M := fun w hw ↦ ⟨hr₁_nf w hw, by rw [hr₁_inv]; exact hr₁_nf w hw⟩
  have hr₂M : r₂ ∈ M := hx_r₁ ▸ M.mul_mem hxM hr₁M
  have hr₃M : r₃ ∈ M := hy_r₁ ▸ M.mul_mem hyM hr₁M
  have hle : Subgroup.closure {r₁, r₂, r₃, t} ≤ M := by
    rw [Subgroup.closure_le]; rintro g (rfl | rfl | rfl | rfl) <;> assumption
  exact fun g hg ↦ mul_one g ▸ (hle hg 1 ⟨0, 0, 0, false, by simp⟩).1

private lemma presentedGroup_mem_closure_quad (rels : Set (FreeGroup StabGen))
    (g : PresentedGroup rels) : g ∈ Subgroup.closure
      {PresentedGroup.of .r1, PresentedGroup.of .r2, PresentedGroup.of .r3, .of .t} :=
  PresentedGroup.generated_by rels _
    (fun j ↦ by cases j <;> exact Subgroup.subset_closure (by simp)) g

private lemma mk_of_eq (rels : Set (FreeGroup StabGen)) (g : StabGen) :
    PresentedGroup.mk rels (FreeGroup.of g) = PresentedGroup.of g := rfl

private lemma sq_eq_one_of_mem {rels : Set (FreeGroup StabGen)} {g : StabGen}
    (h : (FreeGroup.of g) ^ 2 ∈ rels) : (PresentedGroup.of (rels := rels) g) ^ 2 = 1 := by
  simpa only [map_pow, mk_of_eq] using PresentedGroup.one_of_mem h

private lemma commute_of_mem {rels : Set (FreeGroup StabGen)} {a b : StabGen}
    (h : ⁅FreeGroup.of a, FreeGroup.of b⁆ ∈ rels) :
    Commute (PresentedGroup.of (rels := rels) a) (PresentedGroup.of b) :=
  commutatorElement_eq_one_iff_commute.mp <| by
    simpa only [map_commutatorElement, mk_of_eq] using PresentedGroup.one_of_mem h

private lemma eq_sq_of_mem {rels : Set (FreeGroup StabGen)} {a : StabGen} {w : FreeGroup StabGen}
    (h : FreeGroup.of a * (w ^ 2)⁻¹ ∈ rels) :
    PresentedGroup.of (rels := rels) a = (PresentedGroup.mk rels w) ^ 2 :=
  mul_inv_eq_one.mp <| by
    simpa only [map_mul, map_inv, map_pow, mk_of_eq] using PresentedGroup.one_of_mem h

private lemma lift_picard_eq_one_of_heis {d : ℕ} {R1 R2 R3 T : IsomHeisenberg}
    (h1 : (R1 : PU21) ∈ picardStabInf d) (h2 : (R2 : PU21) ∈ picardStabInf d)
    (h3 : (R3 : PU21) ∈ picardStabInf d) (hT : (T : PU21) ∈ picardStabInf d) {r : FreeGroup StabGen}
    (hr : FreeGroup.lift (fun g : StabGen ↦ match g with
      | .r1 => R1 | .r2 => R2 | .r3 => R3 | .t => T) r = 1) :
    FreeGroup.lift (fun g : StabGen ↦ match g with
      | .r1 => (⟨(R1 : PU21), h1⟩ : picardStabInf d) | .r2 => ⟨(R2 : PU21), h2⟩
      | .r3 => ⟨(R3 : PU21), h3⟩ | .t => ⟨(T : PU21), hT⟩) r = 1 := by
  let f : StabGen → picardStabInf d := fun g ↦ match g with
    | .r1 => ⟨(R1 : PU21), h1⟩ | .r2 => ⟨(R2 : PU21), h2⟩
    | .r3 => ⟨(R3 : PU21), h3⟩ | .t => ⟨(T : PU21), hT⟩
  let fH : StabGen → IsomHeisenberg := fun g ↦ match g with
    | .r1 => R1 | .r2 => R2 | .r3 => R3 | .t => T
  have hcomp : (picardStabInfToIsomHeis d).comp (FreeGroup.lift f) = FreeGroup.lift fH := by
    ext g; cases g <;> simp [f, fH]
  have hval : picardStabInfToIsomHeis d (FreeGroup.lift f r) = 1 := by
    simpa [← MonoidHom.comp_apply, hcomp] using hr
  exact Subtype.ext (congrArg (fun y : IsomHeisenberg ↦ (y : PU21)) hval)

private lemma bijective_toGroup_of_normalForm {rels : Set (FreeGroup StabGen)} {d : ℕ}
    {R1 R2 R3 T : IsomHeisenberg}
    (hR1 : (R1 : PU21) ∈ picardStabInf d) (hR2 : (R2 : PU21) ∈ picardStabInf d)
    (hR3 : (R3 : PU21) ∈ picardStabInf d) (hT : (T : PU21) ∈ picardStabInf d)
    (hrels : ∀ r ∈ rels, FreeGroup.lift (fun g : StabGen ↦ match g with
      | .r1 => (⟨(R1 : PU21), hR1⟩ : picardStabInf d) | .r2 => ⟨(R2 : PU21), hR2⟩
      | .r3 => ⟨(R3 : PU21), hR3⟩ | .t => ⟨(T : PU21), hT⟩) r = 1) {α β γ : ℤ}
    (hr₁_sq : (PresentedGroup.of (rels := rels) .r1) ^ 2 = 1)
    (hr₂_sq : (PresentedGroup.of (rels := rels) .r2) ^ 2 = (PresentedGroup.of .t) ^ α)
    (hr₃_sq : (PresentedGroup.of (rels := rels) .r3) ^ 2 = (PresentedGroup.of .t) ^ β)
    (ht₁ : Commute (PresentedGroup.of (rels := rels) .t) (PresentedGroup.of .r1))
    (ht₂ : Commute (PresentedGroup.of (rels := rels) .t) (PresentedGroup.of .r2))
    (ht₃ : Commute (PresentedGroup.of (rels := rels) .t) (PresentedGroup.of .r3))
    (hrel : (PresentedGroup.of (rels := rels) .r1 * .of .r3 * .of .r2) ^ 2 =
      (PresentedGroup.of .t) ^ γ)
    (hnf_surj : ∀ G : picardStabInf d, ∃ (k m n : ℤ) (ε : Bool),
      picardStabInfToIsomHeis d G =
        T ^ k * (R2 * R1) ^ m * (R3 * R1) ^ n * (if ε then R1 else 1))
    (hnf_inj : ∀ {k₁ k₂ m₁ m₂ n₁ n₂ : ℤ} {ε₁ ε₂ : Bool},
      T ^ k₁ * (R2 * R1) ^ m₁ * (R3 * R1) ^ n₁ * (if ε₁ then R1 else 1) =
        T ^ k₂ * (R2 * R1) ^ m₂ * (R3 * R1) ^ n₂ * (if ε₂ then R1 else 1) →
      k₁ = k₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ ε₁ = ε₂) :
    Function.Bijective (PresentedGroup.toGroup hrels) := by
  let hom : PresentedGroup rels →* picardStabInf d := PresentedGroup.toGroup hrels
  have hinc_r1 : picardStabInfToIsomHeis d (hom (.of .r1)) = R1 := Subtype.ext (by simp [hom])
  have hinc_r2 : picardStabInfToIsomHeis d (hom (.of .r2)) = R2 := Subtype.ext (by simp [hom])
  have hinc_r3 : picardStabInfToIsomHeis d (hom (.of .r3)) = R3 := Subtype.ext (by simp [hom])
  have hinc_t : picardStabInfToIsomHeis d (hom (.of .t)) = T := Subtype.ext (by simp [hom])
  have hinc_nf : ∀ (k m n : ℤ) (ε : Bool),
      picardStabInfToIsomHeis d (hom ((PresentedGroup.of .t) ^ k *
        (PresentedGroup.of .r2 * .of .r1) ^ m * (PresentedGroup.of .r3 * .of .r1) ^ n *
        (if ε then PresentedGroup.of .r1 else 1))) =
      T ^ k * (R2 * R1) ^ m * (R3 * R1) ^ n * (if ε then R1 else 1) := fun k m n ε ↦ by
    cases ε <;> simp [map_mul, map_zpow, hinc_r1, hinc_r2, hinc_r3, hinc_t]
  refine ⟨fun g₁ g₂ heq ↦ ?_, fun G ↦ ?_⟩
  · obtain ⟨k₁, m₁, n₁, ε₁, rfl⟩ := abstract_normalForm_closure hr₁_sq hr₂_sq hr₃_sq
      ht₁ ht₂ ht₃ hrel g₁ (presentedGroup_mem_closure_quad rels g₁)
    obtain ⟨k₂, m₂, n₂, ε₂, rfl⟩ := abstract_normalForm_closure hr₁_sq hr₂_sq hr₃_sq
      ht₁ ht₂ ht₃ hrel g₂ (presentedGroup_mem_closure_quad rels g₂)
    have hHeis := congrArg (picardStabInfToIsomHeis d) heq
    rw [hinc_nf, hinc_nf] at hHeis; obtain ⟨rfl, rfl, rfl, rfl⟩ := hnf_inj hHeis; rfl
  · obtain ⟨k, m, n, ε, hG⟩ := hnf_surj G
    refine ⟨(PresentedGroup.of .t) ^ k * (PresentedGroup.of .r2 * .of .r1) ^ m *
      (PresentedGroup.of .r3 * .of .r1) ^ n * (if ε then .of .r1 else 1), Subtype.ext ?_⟩
    simpa only [coe_picardStabInfToIsomHeis] using
      congrArg (fun x : IsomHeisenberg ↦ (x : PU21)) ((hinc_nf k m n ε).trans hG.symm)

private lemma lift_stabRels2_eq_one :
    ∀ r ∈ stabRels2, FreeGroup.lift (fun g : StabGen ↦ match g with
      | .r1 => (⟨(r1Heis2 : PU21), r1Heis2_mem_picardStabInf⟩ : picardStabInf 2)
      | .r2 => ⟨(r2Heis2 : PU21), r2Heis2_mem_picardStabInf⟩
      | .r3 => ⟨(r3Heis2 : PU21), r3Heis2_mem_picardStabInf⟩
      | .t => ⟨(tHeis2 : PU21), tHeis2_mem_picardStabInf⟩) r = 1 := by
  intro r hr; rw [stabRels2_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  refine lift_picard_eq_one_of_heis _ _ _ _ ?_
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [commute_T_2_R1_2.commutator_eq, commute_T_2_R2_2.commutator_eq,
      commute_T_2_R3_2.commutator_eq, tHeis2_sq_mul_R1_2_mul_R3_2_mul_R2_2_sq]

private lemma lift_stabRels7_eq_one :
    ∀ r ∈ stabRels7, FreeGroup.lift (fun g : StabGen ↦ match g with
      | .r1 => (⟨(r1Heis7 : PU21), r1Heis7_mem_picardStabInf⟩ : picardStabInf 7)
      | .r2 => ⟨(r2Heis7 : PU21), r2Heis7_mem_picardStabInf⟩
      | .r3 => ⟨(r3Heis7 : PU21), r3Heis7_mem_picardStabInf⟩
      | .t => ⟨(tHeis7 : PU21), tHeis7_mem_picardStabInf⟩) r = 1 := by
  intro r hr; rw [stabRels7_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  refine lift_picard_eq_one_of_heis _ _ _ _ ?_
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [commute_T_7_R1_7.commutator_eq, commute_T_7_R3_7.commutator_eq,
      r2Heis7_sq_eq_T_7, r1Heis7_mul_R3_7_mul_R2_7_sq]

private lemma lift_stabRels11_eq_one :
    ∀ r ∈ stabRels11, FreeGroup.lift (fun g : StabGen ↦ match g with
      | .r1 => (⟨(r1Heis11 : PU21), r1Heis11_mem_picardStabInf⟩ : picardStabInf 11)
      | .r2 => ⟨(r2Heis11 : PU21), r2Heis11_mem_picardStabInf⟩
      | .r3 => ⟨(r3Heis11 : PU21), r3Heis11_mem_picardStabInf⟩
      | .t => ⟨(tHeis11 : PU21), tHeis11_mem_picardStabInf⟩) r = 1 := by
  intro r hr; rw [stabRels11_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  refine lift_picard_eq_one_of_heis _ _ _ _ ?_
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp [commute_T_11_R1_11.commutator_eq, r2Heis11_sq_eq_T_11, r3Heis11_sq_eq_T_11,
      r1Heis11_mul_R3_11_mul_R2_11_sq_eq_T_11]

private lemma bijective_toGroup_stabRels2 :
    Function.Bijective (PresentedGroup.toGroup lift_stabRels2_eq_one) := by
  have ht1 : Commute (PresentedGroup.of (rels := stabRels2) .t) (.of .r1) :=
    commute_of_mem (by rw [stabRels2_def]; simp)
  have ht2 : Commute (PresentedGroup.of (rels := stabRels2) .t) (.of .r2) :=
    commute_of_mem (by rw [stabRels2_def]; simp)
  have ht3 : Commute (PresentedGroup.of (rels := stabRels2) .t) (.of .r3) :=
    commute_of_mem (by rw [stabRels2_def]; simp)
  have hrel : (PresentedGroup.of (rels := stabRels2) .r1 * .of .r3 * .of .r2) ^ 2 =
      (PresentedGroup.of .t) ^ (-4 : ℤ) := by
    have mrel : ((FreeGroup.of StabGen.t) ^ 2 * FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 *
        FreeGroup.of StabGen.r2) ^ 2 ∈ stabRels2 := by rw [stabRels2_def]; simp
    have hsq : ((PresentedGroup.of (rels := stabRels2) .t) ^ 2 * .of .r1 * .of .r3 *
        .of .r2) ^ 2 = 1 := by
      simpa only [map_pow, map_mul, mk_of_eq] using PresentedGroup.one_of_mem mrel
    have hc := ((ht1.mul_right ht3).mul_right ht2).pow_left 2
    have hpow : ((PresentedGroup.of (rels := stabRels2) .t) ^ 2) ^ 2 *
        (PresentedGroup.of .r1 * .of .r3 * .of .r2) ^ 2 = 1 := by
      rw [← hc.mul_pow, ← mul_assoc, ← mul_assoc, hsq]
    rw [show ((PresentedGroup.of (rels := stabRels2) .t) ^ 2) ^ 2 =
      (PresentedGroup.of .t) ^ (4 : ℤ) by group] at hpow
    exact (eq_inv_of_mul_eq_one_right hpow).trans (zpow_neg _ 4).symm
  exact bijective_toGroup_of_normalForm r1Heis2_mem_picardStabInf r2Heis2_mem_picardStabInf
    r3Heis2_mem_picardStabInf tHeis2_mem_picardStabInf lift_stabRels2_eq_one
    (sq_eq_one_of_mem (by rw [stabRels2_def]; simp))
    (α := 0) (by simpa using sq_eq_one_of_mem (rels := stabRels2) (by rw [stabRels2_def]; simp))
    (β := 0) (by simpa using sq_eq_one_of_mem (rels := stabRels2) (by rw [stabRels2_def]; simp))
    ht1 ht2 ht3 hrel exists_normalForm_stab2 normalForm_isomHeis2_inj

private lemma bijective_toGroup_stabRels7 :
    Function.Bijective (PresentedGroup.toGroup lift_stabRels7_eq_one) := by
  have hr2_eq : PresentedGroup.of (rels := stabRels7) .t = (PresentedGroup.of .r2) ^ 2 :=
    (eq_sq_of_mem (w := FreeGroup.of .r2) (by rw [stabRels7_def]; simp)).trans (by rw [mk_of_eq])
  have mrel : (FreeGroup.of StabGen.r1 * FreeGroup.of StabGen.r3 *
      FreeGroup.of StabGen.r2) ^ 2 ∈ stabRels7 := by rw [stabRels7_def]; simp
  exact bijective_toGroup_of_normalForm r1Heis7_mem_picardStabInf r2Heis7_mem_picardStabInf
    r3Heis7_mem_picardStabInf tHeis7_mem_picardStabInf lift_stabRels7_eq_one
    (sq_eq_one_of_mem (by rw [stabRels7_def]; simp)) (α := 1) (by rw [zpow_one, hr2_eq])
    (β := 0) (by simpa using sq_eq_one_of_mem (rels := stabRels7) (by rw [stabRels7_def]; simp))
    (commute_of_mem (by rw [stabRels7_def]; simp))
    (by rw [hr2_eq]; exact (Commute.refl _).pow_left 2)
    (commute_of_mem (by rw [stabRels7_def]; simp))
    (γ := 0) (by simpa only [map_pow, map_mul, mk_of_eq, zpow_zero] using
      PresentedGroup.one_of_mem mrel)
    exists_normalForm_stab7 normalForm_isomHeis7_inj

private lemma bijective_toGroup_stabRels11 :
    Function.Bijective (PresentedGroup.toGroup lift_stabRels11_eq_one) := by
  have hr2_eq : PresentedGroup.of (rels := stabRels11) .t = (PresentedGroup.of .r2) ^ 2 :=
    (eq_sq_of_mem (w := FreeGroup.of .r2) (by rw [stabRels11_def]; simp)).trans (by rw [mk_of_eq])
  have hr3_eq : PresentedGroup.of (rels := stabRels11) .t = (PresentedGroup.of .r3) ^ 2 :=
    (eq_sq_of_mem (w := FreeGroup.of .r3) (by rw [stabRels11_def]; simp)).trans (by rw [mk_of_eq])
  have hrel_eq : PresentedGroup.of (rels := stabRels11) .t =
      (PresentedGroup.of .r1 * PresentedGroup.of .r3 * PresentedGroup.of .r2) ^ 2 :=
    (eq_sq_of_mem (w := FreeGroup.of .r1 * FreeGroup.of .r3 * FreeGroup.of .r2)
      (by rw [stabRels11_def]; simp)).trans (by simp only [map_mul, mk_of_eq])
  exact bijective_toGroup_of_normalForm r1Heis11_mem_picardStabInf r2Heis11_mem_picardStabInf
    r3Heis11_mem_picardStabInf tHeis11_mem_picardStabInf lift_stabRels11_eq_one
    (sq_eq_one_of_mem (by rw [stabRels11_def]; simp))
    (α := 1) (by rw [zpow_one, hr2_eq]) (β := 1) (by rw [zpow_one, hr3_eq])
    (commute_of_mem (by rw [stabRels11_def]; simp))
    (by rw [hr2_eq]; exact (Commute.refl _).pow_left 2)
    (by rw [hr3_eq]; exact (Commute.refl _).pow_left 2) (γ := 1) (by rw [zpow_one, hrel_eq])
    exists_normalForm_stab11 normalForm_isomHeis11_inj

/-- Group isomorphism between `PresentedGroup stabRels2` and `picardStabInf 2`. -/
noncomputable def presentedStab2MulEquiv : PresentedGroup stabRels2 ≃* picardStabInf 2 :=
  MulEquiv.ofBijective
    (PresentedGroup.toGroup (f := fun g ↦ match g with
        | .r1 => ⟨(r1Heis2 : PU21), r1Heis2_mem_picardStabInf⟩
        | .r2 => ⟨(r2Heis2 : PU21), r2Heis2_mem_picardStabInf⟩
        | .r3 => ⟨(r3Heis2 : PU21), r3Heis2_mem_picardStabInf⟩
        | .t => ⟨(tHeis2 : PU21), tHeis2_mem_picardStabInf⟩)
      (by exact lift_stabRels2_eq_one))
    (by exact bijective_toGroup_stabRels2)

/-- Group isomorphism between `PresentedGroup stabRels7` and `picardStabInf 7`. -/
noncomputable def presentedStab7MulEquiv : PresentedGroup stabRels7 ≃* picardStabInf 7 :=
  MulEquiv.ofBijective
    (PresentedGroup.toGroup (f := fun g ↦ match g with
        | .r1 => ⟨(r1Heis7 : PU21), r1Heis7_mem_picardStabInf⟩
        | .r2 => ⟨(r2Heis7 : PU21), r2Heis7_mem_picardStabInf⟩
        | .r3 => ⟨(r3Heis7 : PU21), r3Heis7_mem_picardStabInf⟩
        | .t => ⟨(tHeis7 : PU21), tHeis7_mem_picardStabInf⟩)
      (by exact lift_stabRels7_eq_one))
    (by exact bijective_toGroup_stabRels7)

/-- Group isomorphism between `PresentedGroup stabRels11` and `picardStabInf 11`. -/
noncomputable def presentedStab11MulEquiv : PresentedGroup stabRels11 ≃* picardStabInf 11 :=
  MulEquiv.ofBijective
    (PresentedGroup.toGroup (f := fun g ↦ match g with
        | .r1 => ⟨(r1Heis11 : PU21), r1Heis11_mem_picardStabInf⟩
        | .r2 => ⟨(r2Heis11 : PU21), r2Heis11_mem_picardStabInf⟩
        | .r3 => ⟨(r3Heis11 : PU21), r3Heis11_mem_picardStabInf⟩
        | .t => ⟨(tHeis11 : PU21), tHeis11_mem_picardStabInf⟩)
      (by exact lift_stabRels11_eq_one))
    (by exact bijective_toGroup_stabRels11)

@[simp, grind =] theorem presentedStab2MulEquiv_of_r1 :
    presentedStab2MulEquiv (PresentedGroup.of .r1) =
      ⟨(r1Heis2 : PU21), r1Heis2_mem_picardStabInf⟩ := by simp [presentedStab2MulEquiv]
@[simp, grind =] theorem presentedStab2MulEquiv_of_r2 :
    presentedStab2MulEquiv (PresentedGroup.of .r2) =
      ⟨(r2Heis2 : PU21), r2Heis2_mem_picardStabInf⟩ := by simp [presentedStab2MulEquiv]
@[simp, grind =] theorem presentedStab2MulEquiv_of_r3 :
    presentedStab2MulEquiv (PresentedGroup.of .r3) =
      ⟨(r3Heis2 : PU21), r3Heis2_mem_picardStabInf⟩ := by simp [presentedStab2MulEquiv]
@[simp, grind =] theorem presentedStab2MulEquiv_of_t :
    presentedStab2MulEquiv (PresentedGroup.of .t) =
      ⟨(tHeis2 : PU21), tHeis2_mem_picardStabInf⟩ := by simp [presentedStab2MulEquiv]
@[simp, grind =] theorem presentedStab7MulEquiv_of_r1 :
    presentedStab7MulEquiv (PresentedGroup.of .r1) =
      ⟨(r1Heis7 : PU21), r1Heis7_mem_picardStabInf⟩ := by simp [presentedStab7MulEquiv]
@[simp, grind =] theorem presentedStab7MulEquiv_of_r2 :
    presentedStab7MulEquiv (PresentedGroup.of .r2) =
      ⟨(r2Heis7 : PU21), r2Heis7_mem_picardStabInf⟩ := by simp [presentedStab7MulEquiv]
@[simp, grind =] theorem presentedStab7MulEquiv_of_r3 :
    presentedStab7MulEquiv (PresentedGroup.of .r3) =
      ⟨(r3Heis7 : PU21), r3Heis7_mem_picardStabInf⟩ := by simp [presentedStab7MulEquiv]
@[simp, grind =] theorem presentedStab7MulEquiv_of_t :
    presentedStab7MulEquiv (PresentedGroup.of .t) =
      ⟨(tHeis7 : PU21), tHeis7_mem_picardStabInf⟩ := by simp [presentedStab7MulEquiv]
@[simp, grind =] theorem presentedStab11MulEquiv_of_r1 :
    presentedStab11MulEquiv (PresentedGroup.of .r1) =
      ⟨(r1Heis11 : PU21), r1Heis11_mem_picardStabInf⟩ := by simp [presentedStab11MulEquiv]
@[simp, grind =] theorem presentedStab11MulEquiv_of_r2 :
    presentedStab11MulEquiv (PresentedGroup.of .r2) =
      ⟨(r2Heis11 : PU21), r2Heis11_mem_picardStabInf⟩ := by simp [presentedStab11MulEquiv]
@[simp, grind =] theorem presentedStab11MulEquiv_of_r3 :
    presentedStab11MulEquiv (PresentedGroup.of .r3) =
      ⟨(r3Heis11 : PU21), r3Heis11_mem_picardStabInf⟩ := by simp [presentedStab11MulEquiv]
@[simp, grind =] theorem presentedStab11MulEquiv_of_t :
    presentedStab11MulEquiv (PresentedGroup.of .t) =
      ⟨(tHeis11 : PU21), tHeis11_mem_picardStabInf⟩ := by simp [presentedStab11MulEquiv]

end GroupPresentations

end Papers.arxiv_1006_3331
