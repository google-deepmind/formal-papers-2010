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

public import Papers.arxiv_1007_2772.KantorDouble
public import Papers.arxiv_1007_2772.VectorJordan

/-!
# The King--McCrimmon Theorem for Kantor Doubles and Vector-Type Brackets

This module completes the King--McCrimmon characterization of Jordan brackets from V. N. Zhelyabin,
*New Examples of Simple Jordan Superalgebras over an Arbitrary Field of Characteristic Zero*
(`arXiv:1007.2772`), proving that the Kantor double `J(Γ, { , }) = Γ ⊕ Γx` is a Jordan
superalgebra whenever `{ , }` satisfies equations (5)--(7), establishing the full
equivalence `isJordanSuperalgebra_kantorDouble_iff`, and specializing to the vector-type Jordan
superalgebra `J(Γ, D)` via `{a, b} = D(a) * b - a * D(b)`.

## Main declarations

- `Papers.«arxiv-1007.2772».isJordanSuperalgebra_kantorDouble_iff`: the King--McCrimmon
  equivalence
  `IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket) ↔ IsJordanBracket 𝒢 bracket`.
- `Papers.«arxiv-1007.2772».vectorBracket`, `Papers.«arxiv-1007.2772».vectorBracket_apply`:
  the Jordan bracket `{a, b} = D(a) * b - a * D(b)` attached to an `R`-derivation `D`.
- `Papers.«arxiv-1007.2772».vectorJordanEquivKantorDouble`: graded algebra isomorphism
  `J(Γ, D) ≃ J(Γ, { , })`.
- `Papers.«arxiv-1007.2772».isJordanBracket_vectorBracket`: proof that
  `{a, b} = D(a) * b - a * D(b)` is a Jordan bracket on `Γ`.

## Source correspondence

- `main.tex`, lines 400--476: the King--McCrimmon theorem
  characterizing when `J(Γ, { , })` is a Jordan superalgebra via equations (5)--(7).
- `main.tex`, lines 478--485: identification of `J(Γ, D)` with
  `J(Γ, { , })` for `{a, b} = D(a) b - a D(b)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1007_2772

open Superalgebra

section KingMcCrimmonSufficiency

private lemma units_smul_mul_kd_left {J : Type*} [NonUnitalNonAssocRing J] (u : ℤˣ) (x y : J) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_kd_right {J : Type*} [NonUnitalNonAssocRing J] (u : ℤˣ) (x y : J) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_bracket_left {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) (u : ℤˣ) (a b : Γ) :
    bracket (u • a) b = u • bracket a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_bracket_right {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) (u : ℤˣ) (a b : Γ) :
    bracket a (u • b) = u • bracket a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem_submod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hx, S.neg_mem]

private lemma fst_units_smul_kd {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (u : ℤˣ) (x : KantorDouble 𝒢 bracket) :
    KantorDouble.fst 𝒢 bracket (u • x) = u • KantorDouble.fst 𝒢 bracket x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma snd_units_smul_kd {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (u : ℤˣ) (x : KantorDouble 𝒢 bracket) :
    KantorDouble.snd 𝒢 bracket (u • x) = u • KantorDouble.snd 𝒢 bracket x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (u : ℤˣ) (a : Γ) :
    u • KantorDouble.base 𝒢 bracket a = KantorDouble.base 𝒢 bracket (u • a) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [KantorDouble.base_neg]

private lemma units_smul_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (u : ℤˣ) (a : Γ) :
    u • KantorDouble.shift 𝒢 bracket a = KantorDouble.shift 𝒢 bracket (u • a) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [KantorDouble.shift_neg]

private lemma bracket_mul_left_of_jb {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {i j k : ZMod 2} {a b c : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    bracket (a * b) c =
      koszulSign j k • (bracket a c * b) + a * bracket b c +
        koszulSign (i + j) k • (bracket c 1 * (a * b)) := by
  have hab : a * b ∈ 𝒢 (i + j) := SetLike.GradedMul.mul_mem ha hb
  rw [IsJordanBracket.bracket_superSkew hab hc, IsJordanBracket.bracket_leibniz hc ha b,
    IsJordanBracket.bracket_superSkew hc ha, IsJordanBracket.bracket_superSkew hc hb]
  simp only [neg_mul, mul_neg, units_smul_mul_kd_left, units_smul_mul_kd_right]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        neg_neg, Units.neg_smul, one_smul]
      abel

private lemma kd_mul_mem_grading {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [hJB : IsJordanBracket 𝒢 bracket]
    {i j : ZMod 2} {u v : KantorDouble 𝒢 bracket}
    (hu : u ∈ kantorDoubleGrading R 𝒢 bracket i)
    (hv : v ∈ kantorDoubleGrading R 𝒢 bracket j) :
    u * v ∈ kantorDoubleGrading R 𝒢 bracket (i + j) := by
  rw [mem_kantorDoubleGrading_iff] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · rw [KantorDouble.fst_mul, paritySign_of_mem 𝒢 hv.2, units_smul_bracket_right]
    have h1 : u.1 * v.1 ∈ 𝒢 (i + j) := SetLike.GradedMul.mul_mem hu.1 hv.1
    have h2 : bracket u.2 v.2 ∈ 𝒢 (i + j) := by
      have hm := hJB.bracket_mem hu.2 hv.2
      have hij : (i + 1) + (j + 1) = i + j := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rwa [hij] at hm
    exact (𝒢 (i + j)).add_mem h1 (units_smul_mem_submod _ _ h2)
  · rw [KantorDouble.snd_mul, paritySign_of_mem 𝒢 hv.1, units_smul_mul_kd_right]
    have h1 : u.1 * v.2 ∈ 𝒢 ((i + j) + 1) := by
      rw [add_assoc]
      exact SetLike.GradedMul.mul_mem hu.1 hv.2
    have h2 : u.2 * v.1 ∈ 𝒢 ((i + j) + 1) := by
      have hm := SetLike.GradedMul.mul_mem hu.2 hv.1
      have hij : (i + 1) + j = (i + j) + 1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rwa [hij] at hm
    exact (𝒢 ((i + j) + 1)).add_mem h1 (units_smul_mem_submod _ _ h2)

private lemma kd_mul_supercomm {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {i j : ZMod 2} {u v : KantorDouble 𝒢 bracket}
    (hu : u ∈ kantorDoubleGrading R 𝒢 bracket i)
    (hv : v ∈ kantorDoubleGrading R 𝒢 bracket j) :
    u * v = koszulSign i j • (v * u) := by
  rw [mem_kantorDoubleGrading_iff] at hu hv
  apply KantorDouble.ext 𝒢 bracket
  · rw [KantorDouble.fst_mul, fst_units_smul_kd, KantorDouble.fst_mul,
      paritySign_of_mem 𝒢 hv.2, paritySign_of_mem 𝒢 hu.2,
      units_smul_bracket_right, units_smul_bracket_right,
      IsSuperCommutative.mul_comm_koszul hu.1 hv.1,
      IsJordanBracket.bracket_superSkew hu.2 hv.2]
    simp only [smul_add, smul_smul]
    congr 1
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp [zero_add, (by decide : (1 : ZMod 2) + 1 = 0),
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        Units.neg_smul, one_smul]
  · rw [KantorDouble.snd_mul, snd_units_smul_kd, KantorDouble.snd_mul,
      paritySign_of_mem 𝒢 hv.1, paritySign_of_mem 𝒢 hu.1,
      units_smul_mul_kd_right, units_smul_mul_kd_right,
      IsSuperCommutative.mul_comm_koszul hu.1 hv.2,
      IsSuperCommutative.mul_comm_koszul hu.2 hv.1]
    simp only [smul_add, smul_smul]
    rw [add_comm]
    congr 1
    · rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp [zero_add, (by decide : (1 : ZMod 2) + 1 = 0),
          koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
          Units.neg_smul, one_smul]
    · rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp [zero_add, (by decide : (1 : ZMod 2) + 1 = 0),
          koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
          Units.neg_smul, one_smul]

private def sjExpr {J : Type*} [NonUnitalNonAssocRing J]
    (i j k : ZMod 2) (a b c x : J) : J :=
  ((x * a) * b) * c +
    (koszulSign i j * koszulSign i k * koszulSign j k) • (((x * c) * b) * a) +
    koszulSign j k • (x * ((a * c) * b)) -
  ((x * a) * (b * c) + koszulSign i j • ((x * b) * (a * c)) +
    (koszulSign i k * koszulSign j k) • ((x * c) * (a * b)))

private lemma sjExpr_add_x {J : Type*} [NonUnitalNonAssocRing J]
    (i j k : ZMod 2) (a b c x₁ x₂ : J) :
    sjExpr i j k a b c (x₁ + x₂) =
      sjExpr i j k a b c x₁ + sjExpr i j k a b c x₂ := by
  simp only [sjExpr, add_mul, smul_add]; abel

private lemma sjExpr_add_a {J : Type*} [NonUnitalNonAssocRing J]
    (i j k : ZMod 2) (a₁ a₂ b c x : J) :
    sjExpr i j k (a₁ + a₂) b c x =
      sjExpr i j k a₁ b c x + sjExpr i j k a₂ b c x := by
  simp only [sjExpr, add_mul, mul_add, smul_add]; abel

private lemma sjExpr_add_b {J : Type*} [NonUnitalNonAssocRing J]
    (i j k : ZMod 2) (a b₁ b₂ c x : J) :
    sjExpr i j k a (b₁ + b₂) c x =
      sjExpr i j k a b₁ c x + sjExpr i j k a b₂ c x := by
  simp only [sjExpr, add_mul, mul_add, smul_add]; abel

private lemma sjExpr_add_c {J : Type*} [NonUnitalNonAssocRing J]
    (i j k : ZMod 2) (a b c₁ c₂ x : J) :
    sjExpr i j k a b (c₁ + c₂) x =
      sjExpr i j k a b c₁ x + sjExpr i j k a b c₂ x := by
  simp only [sjExpr, add_mul, mul_add, smul_add]; abel

private lemma sjExpr_swap_ac {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {i j k : ZMod 2} {a b c : KantorDouble 𝒢 bracket}
    (ha : a ∈ kantorDoubleGrading R 𝒢 bracket i)
    (hb : b ∈ kantorDoubleGrading R 𝒢 bracket j)
    (hc : c ∈ kantorDoubleGrading R 𝒢 bracket k)
    (x : KantorDouble 𝒢 bracket) :
    sjExpr i j k a b c x =
      (koszulSign i j * koszulSign i k * koszulSign j k) • sjExpr k j i c b a x := by
  simp only [sjExpr]
  rw [kd_mul_supercomm hc ha, kd_mul_supercomm hc hb, kd_mul_supercomm hb ha]
  simp only [units_smul_mul_kd_left, units_smul_mul_kd_right, smul_add, smul_sub, smul_smul]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        mul_one, mul_neg, neg_neg, Units.neg_smul, one_smul]
      abel

private lemma mul_left_comm_koszul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [IsSuperCommutative 𝒢]
    {pa pb : ZMod 2} {a b : Γ} (ha : a ∈ 𝒢 pa) (hb : b ∈ 𝒢 pb) (c : Γ) :
    b * (a * c) = koszulSign pb pa • (a * (b * c)) := by
  rw [← mul_assoc, IsSuperCommutative.mul_comm_koszul hb ha, units_smul_mul_kd_left, mul_assoc]

private lemma swap_left_mul_koszul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [IsSuperCommutative 𝒢]
    {pa pb : ZMod 2} {a b : Γ} (ha : a ∈ 𝒢 pa) (hb : b ∈ 𝒢 pb) (c : Γ) :
    a * (b * c) = koszulSign pa pb • (b * (a * c)) :=
  mul_left_comm_koszul hb ha c

private lemma mul_comm_pair_koszul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {pa pb pc : ZMod 2} {a b c : Γ} (ha : a ∈ 𝒢 pa) (hb : b ∈ 𝒢 pb) (hc : c ∈ 𝒢 pc) :
    c * (a * b) = koszulSign pc (pa + pb) • (a * (b * c)) := by
  rw [IsSuperCommutative.mul_comm_koszul hc (SetLike.GradedMul.mul_mem ha hb), mul_assoc]

private lemma mul_comm_abc_eq {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [IsSuperCommutative 𝒢]
    {pa pb pc : ZMod 2} {a b c : Γ} (ha : a ∈ 𝒢 pa) (hb : b ∈ 𝒢 pb) (hc : c ∈ 𝒢 pc) :
    (c * a = koszulSign pc pa • (a * c)) ∧
    (c * b = koszulSign pc pb • (b * c)) ∧
    (b * a = koszulSign pb pa • (a * b)) ∧
    (b * (a * c) = koszulSign pb pa • (a * (b * c))) :=
  ⟨IsSuperCommutative.mul_comm_koszul hc ha, IsSuperCommutative.mul_comm_koszul hc hb,
   IsSuperCommutative.mul_comm_koszul hb ha, mul_left_comm_koszul ha hb c⟩

private lemma sjExpr_ring_align {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {pa pb pc : ZMod 2} {a b c x : Γ} (ha : a ∈ 𝒢 pa) (hb : b ∈ 𝒢 pb) (hc : c ∈ 𝒢 pc) :
    (x * (c * (b * a)) = (koszulSign pb pa * koszulSign pc (pa + pb)) • (x * (a * (b * c)))) ∧
    (x * (a * (c * b)) = koszulSign pc pb • (x * (a * (b * c)))) ∧
    (x * (b * (a * c)) = koszulSign pb pa • (x * (a * (b * c)))) ∧
    (x * (c * (a * b)) = koszulSign pc (pa + pb) • (x * (a * (b * c)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsSuperCommutative.mul_comm_koszul hb ha]
    simp only [units_smul_mul_kd_right]
    rw [mul_comm_pair_koszul ha hb hc]
    simp only [units_smul_mul_kd_right, smul_smul]
  · rw [IsSuperCommutative.mul_comm_koszul hc hb]
    simp only [units_smul_mul_kd_right]
  · rw [mul_left_comm_koszul ha hb c, units_smul_mul_kd_right]
  · rw [mul_comm_pair_koszul ha hb hc, units_smul_mul_kd_right]

private lemma sjExpr_ring_coeff_eq_zero {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {pa pb pc : ZMod 2} {a b c x : Γ} (ha : a ∈ 𝒢 pa) (hb : b ∈ 𝒢 pb) (hc : c ∈ 𝒢 pc)
    (s1 s2 s3 s4 s5 s6 : ℤˣ)
    (hcoeff : ((s1 : ℤ) + (s2 * (koszulSign pb pa * koszulSign pc (pa + pb)) : ℤˣ) +
        (s3 * koszulSign pc pb : ℤˣ)) =
      ((s4 : ℤ) + (s5 * koszulSign pb pa : ℤˣ) + (s6 * koszulSign pc (pa + pb) : ℤˣ))) :
    s1 • (x * (a * (b * c))) + s2 • (x * (c * (b * a))) + s3 • (x * (a * (c * b))) -
      (s4 • (x * (a * (b * c))) + s5 • (x * (b * (a * c))) + s6 • (x * (c * (a * b)))) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sjExpr_ring_align (x := x) ha hb hc
  rw [h1, h2, h3, h4]
  simp only [smul_smul]
  simp only [Units.smul_def, ← add_zsmul]
  rw [sub_eq_zero, hcoeff]

private lemma sjExpr_base_ring_eq {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {i j k : ZMod 2} {a b c x : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    ((x * a) * b) * c +
        (koszulSign i j * koszulSign i k * koszulSign j k) • (((x * c) * b) * a) +
        koszulSign j k • (x * ((a * c) * b)) -
      ((x * a) * (b * c) + koszulSign i j • ((x * b) * (a * c)) +
        (koszulSign i k * koszulSign j k) • ((x * c) * (a * b))) = 0 := by
  simp only [mul_assoc]
  have h := sjExpr_ring_coeff_eq_zero (x := x) ha hb hc 1
    (koszulSign i j * koszulSign i k * koszulSign j k) (koszulSign j k) 1
    (koszulSign i j) (koszulSign i k * koszulSign j k)
    (by rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;> decide)
  simpa only [one_smul, mul_assoc] using h

private lemma sjExpr_bbb_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    {pw i j k : ZMod 2} {w a b c : Γ}
    (_hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.base 𝒢 bracket a) (KantorDouble.base 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.base 𝒢 bracket w) = 0 := by
  simp only [sjExpr, KantorDouble.base_mul_base, ← KantorDouble.base_add, ← KantorDouble.base_sub,
    units_smul_base]
  rw [sjExpr_base_ring_eq ha hb hc, KantorDouble.base_zero]

private lemma sjExpr_bbb_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    {pw i j k : ZMod 2} {w a b c : Γ}
    (_hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.base 𝒢 bracket a) (KantorDouble.base 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.shift 𝒢 bracket w) = 0 := by
  simp only [sjExpr, KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    KantorDouble.base_mul_base,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem hb hc),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hc),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hb),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _
      (SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem ha hc) hb),
    units_smul_mul_kd_left, smul_smul, ← KantorDouble.shift_add, ← KantorDouble.shift_sub,
    units_smul_shift]
  congr 1
  simp only [mul_assoc]
  apply sjExpr_ring_coeff_eq_zero ha hb hc
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> decide

private lemma sjExpr_sbb_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    {pw i j k : ZMod 2} {w a b c : Γ}
    (_hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.base 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.base 𝒢 bracket w) = 0 := by
  simp only [sjExpr, KantorDouble.base_mul_shift, KantorDouble.base_mul_base,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem hb hc),
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.shift_add, ← KantorDouble.shift_sub,
    units_smul_shift, mul_assoc]
  congr 1
  apply sjExpr_ring_coeff_eq_zero ha hb hc
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> decide

private lemma sjExpr_bsb_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    {pw i j k : ZMod 2} {w a b c : Γ}
    (_hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.base 𝒢 bracket a) (KantorDouble.shift 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.base 𝒢 bracket w) = 0 := by
  simp only [sjExpr, KantorDouble.base_mul_base, KantorDouble.base_mul_shift,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hc),
    units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.shift_add, ← KantorDouble.shift_sub,
    units_smul_shift, mul_assoc]
  congr 1
  apply sjExpr_ring_coeff_eq_zero ha hb hc
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> decide

private lemma neg_two_zsmul_eq_zero {M : Type*} [AddCommGroup M] {x : M} (h : 2 • x = 0) :
    (-2 : ℤ) • x = 0 := by
  rw [show (-2 : ℤ) • x = -(2 • x) from by abel, h, neg_zero]

private lemma two_zsmul_bracket_one_mul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket] (z : Γ) :
    (2 : ℤ) • (bracket (1 : Γ) 1 * z) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have hs := IsJordanBracket.bracket_superSkew (bracket := bracket) h1 h1
  rw [koszulSign_zero_left, one_smul] at hs
  rw [two_zsmul, ← add_mul]; nth_rw 1 [hs]; rw [neg_add_cancel, zero_mul]

private lemma neg_two_zsmul_bracket_one_mul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket] (z : Γ) :
    (-2 : ℤ) • (bracket (1 : Γ) 1 * z) = 0 := by
  rw [show (-2 : ℤ) • (bracket (1 : Γ) 1 * z) =
      -((2 : ℤ) • (bracket (1 : Γ) 1 * z)) from by abel,
    two_zsmul_bracket_one_mul 𝒢, neg_zero]

private lemma bracket_one_mem {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {i : ZMod 2} {a : Γ} (ha : a ∈ 𝒢 i) : bracket a 1 ∈ 𝒢 i := by
  simpa [add_zero] using IsJordanBracket.bracket_mem ha SetLike.GradedOne.one_mem

private lemma mul_comm_bracket_koszul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {px py pz : ZMod 2} {x y z : Γ} (hx : x ∈ 𝒢 px) (hy : y ∈ 𝒢 py) (hz : z ∈ 𝒢 pz) :
    x * bracket y z = koszulSign px (py + pz) • (bracket y z * x) :=
  IsSuperCommutative.mul_comm_koszul hx (IsJordanBracket.bracket_mem hy hz)

private lemma swap_left_bracket_koszul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {px py pz : ZMod 2} {x y z : Γ} (hx : x ∈ 𝒢 px) (hy : y ∈ 𝒢 py) (hz : z ∈ 𝒢 pz)
    (t : Γ) :
    x * (bracket y z * t) = koszulSign px (py + pz) • (bracket y z * (x * t)) :=
  swap_left_mul_koszul hx (IsJordanBracket.bracket_mem hy hz) t

private lemma swap_left_bracket_one_koszul {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {px py : ZMod 2} {x y : Γ} (hx : x ∈ 𝒢 px) (hy : y ∈ 𝒢 py) (t : Γ) :
    x * (bracket y 1 * t) = koszulSign px py • (bracket y 1 * (x * t)) :=
  swap_left_mul_koszul hx (bracket_one_mem hy) t

private lemma sjExpr_sbb_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.base 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.shift 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  simp only [sjExpr, KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _
      (SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem ha hc) hb),
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hc),
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hb),
    KantorDouble.base_mul_base, units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.base_add, ← KantorDouble.base_sub, units_smul_base]
  congr 1
  rw [bracket_mul_left_of_jb (SetLike.GradedMul.mul_mem hw hc) hb ha,
    bracket_mul_left_of_jb hw hc ha,
    IsJordanBracket.bracket_leibniz hw (SetLike.GradedMul.mul_mem ha hc) b,
    bracket_mul_left_of_jb hw hb (SetLike.GradedMul.mul_mem ha hc),
    bracket_mul_left_of_jb hw hc (SetLike.GradedMul.mul_mem ha hb),
    IsJordanBracket.bracket_leibniz hw ha c, IsJordanBracket.bracket_leibniz hb ha c,
    bracket_mul_left_of_jb ha hc h1, IsJordanBracket.bracket_leibniz hw ha b,
    IsJordanBracket.bracket_leibniz hc ha b, bracket_mul_left_of_jb ha hb h1,
    IsJordanBracket.bracket_superSkew hb ha, IsJordanBracket.bracket_superSkew hc ha,
    IsJordanBracket.bracket_superSkew hc hb]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_add, smul_sub, smul_neg, smul_smul,
    mul_assoc]
  rw [mul_comm_bracket_koszul hc ha hb, mul_comm_bracket_koszul hc hw hb,
    mul_comm_bracket_koszul ha hb hc]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_bracket_koszul hw ha hc b, swap_left_bracket_koszul hw ha hb c,
    swap_left_bracket_koszul hw hb hc a, swap_left_bracket_one_koszul hw hb (a * c),
    swap_left_bracket_one_koszul hw hc (a * b), swap_left_bracket_koszul ha hw hc b,
    swap_left_bracket_koszul ha hw hb c, swap_left_bracket_one_koszul ha hc (w * b),
    swap_left_bracket_one_koszul ha hb (w * c)]
  simp only [smul_smul]
  rw [swap_left_mul_koszul hc hw b, swap_left_mul_koszul hb hw c]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_mul_koszul ha hw (c * b), swap_left_mul_koszul ha hw (b * c),
    swap_left_mul_koszul ha hw b, swap_left_mul_koszul ha hw c]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [IsSuperCommutative.mul_comm_koszul hc hb]
  simp only [units_smul_mul_kd_right, smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]
      abel_nf
      simp only [two_zsmul_bracket_one_mul 𝒢, neg_two_zsmul_bracket_one_mul 𝒢]

private lemma sjExpr_bsb_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.base 𝒢 bracket a) (KantorDouble.shift 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.shift 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  simp only [sjExpr, KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _
      (SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem ha hc) hb),
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem hb hc),
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hb),
    KantorDouble.base_mul_shift, KantorDouble.base_mul_base,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.base_add, ← KantorDouble.base_sub, units_smul_base]
  congr 1
  rw [bracket_mul_left_of_jb hw ha hb, bracket_mul_left_of_jb hw hc hb,
    IsJordanBracket.bracket_leibniz hw (SetLike.GradedMul.mul_mem ha hc) b,
    IsJordanBracket.bracket_leibniz hw ha c,
    bracket_mul_left_of_jb hw ha (SetLike.GradedMul.mul_mem hb hc),
    IsJordanBracket.bracket_leibniz hw hb c, IsJordanBracket.bracket_leibniz ha hb c,
    bracket_mul_left_of_jb hb hc h1,
    bracket_mul_left_of_jb hw hc (SetLike.GradedMul.mul_mem ha hb),
    IsJordanBracket.bracket_leibniz hw ha b, IsJordanBracket.bracket_leibniz hc ha b,
    bracket_mul_left_of_jb ha hb h1,
    IsJordanBracket.bracket_superSkew hc ha, IsJordanBracket.bracket_superSkew hc hb]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_add, smul_sub, smul_neg, smul_smul,
    mul_assoc]
  rw [mul_comm_bracket_koszul hc hw hb, mul_comm_bracket_koszul hb ha hc,
    mul_comm_bracket_koszul ha hb hc]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_bracket_koszul ha hw hc b, swap_left_bracket_koszul ha hw hb c,
    swap_left_bracket_koszul hb hw hc a, swap_left_bracket_koszul hw ha hb c,
    swap_left_bracket_koszul hw hb hc a, swap_left_bracket_koszul hw ha hc b,
    swap_left_bracket_one_koszul hw ha (b * c), swap_left_bracket_one_koszul hw hc (a * b),
    swap_left_bracket_one_koszul hb hc (w * a), swap_left_bracket_one_koszul ha hb (w * c)]
  simp only [smul_smul]
  obtain ⟨hca, hcb, hba, hbac⟩ := mul_comm_abc_eq ha hb hc
  rw [swap_left_mul_koszul hc hw a, swap_left_mul_koszul hb hw c]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_mul_koszul hb hw a, swap_left_mul_koszul hb hw (c * a),
    swap_left_mul_koszul ha hw c, swap_left_mul_koszul ha hw (b * c)]
  simp only [hca, hcb, hba, hbac, units_smul_mul_kd_right, smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]
      abel_nf
      simp only [two_zsmul_bracket_one_mul 𝒢, neg_two_zsmul_bracket_one_mul 𝒢]

private lemma sjExpr_ssb_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.shift 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.base 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have hwc : w * c ∈ 𝒢 (pw + k) := SetLike.GradedMul.mul_mem hw hc
  simp only [sjExpr, KantorDouble.base_mul_shift, KantorDouble.base_mul_base,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem hb hc),
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hc),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.base_add, ← KantorDouble.base_sub, units_smul_base]
  congr 1
  rw [bracket_mul_left_of_jb hw ha hb, bracket_mul_left_of_jb hwc hb ha,
    bracket_mul_left_of_jb hw hc ha, bracket_mul_left_of_jb ha hc hb,
    bracket_mul_left_of_jb hw ha (SetLike.GradedMul.mul_mem hb hc),
    IsJordanBracket.bracket_leibniz hw hb c, IsJordanBracket.bracket_leibniz ha hb c,
    bracket_mul_left_of_jb hb hc h1,
    bracket_mul_left_of_jb hw hb (SetLike.GradedMul.mul_mem ha hc),
    IsJordanBracket.bracket_leibniz hw ha c, IsJordanBracket.bracket_leibniz hb ha c,
    bracket_mul_left_of_jb ha hc h1, IsJordanBracket.bracket_superSkew hb ha,
    IsJordanBracket.bracket_superSkew hc ha, IsJordanBracket.bracket_superSkew hc hb]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_add, smul_sub, smul_neg, smul_smul,
    mul_assoc]
  rw [mul_comm_bracket_koszul hc ha hb, mul_comm_bracket_koszul ha hb hc,
    mul_comm_bracket_koszul hb ha hc]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_bracket_koszul hw ha hb c, swap_left_bracket_koszul hw ha hc b,
    swap_left_bracket_koszul hw hb hc a, swap_left_bracket_one_koszul hw hb (a * c),
    swap_left_bracket_one_koszul hw ha (b * c), swap_left_bracket_koszul hb hw hc a,
    swap_left_bracket_one_koszul hb hc (w * a), swap_left_bracket_koszul ha hw hc b,
    swap_left_bracket_one_koszul ha hc (w * b)]
  simp only [smul_smul]
  obtain ⟨hca, hcb, hba, hbac⟩ := mul_comm_abc_eq ha hb hc
  rw [swap_left_mul_koszul hc hw a, swap_left_mul_koszul hc hw b, swap_left_mul_koszul hb hw a]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_mul_koszul hb hw (c * a), swap_left_mul_koszul ha hw (c * b),
    swap_left_mul_koszul ha hw b]
  simp only [hca, hcb, hba, hbac, units_smul_mul_kd_right, smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]; abel

private lemma sjExpr_sbs_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 (k + 1)) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.base 𝒢 bracket b)
      (KantorDouble.shift 𝒢 bracket c) (KantorDouble.base 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have hwa : w * a ∈ 𝒢 (pw + (i + 1)) := SetLike.GradedMul.mul_mem hw ha
  have hwc : w * c ∈ 𝒢 (pw + (k + 1)) := SetLike.GradedMul.mul_mem hw hc
  simp only [sjExpr, KantorDouble.base_mul_shift, KantorDouble.base_mul_base,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem hb hc),
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ (SetLike.GradedMul.mul_mem ha hb),
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.base_add, ← KantorDouble.base_sub, units_smul_base]
  congr 1
  rw [bracket_mul_left_of_jb hwa hb hc, bracket_mul_left_of_jb hw ha hc,
    bracket_mul_left_of_jb hwc hb ha, bracket_mul_left_of_jb hw hc ha,
    bracket_mul_left_of_jb hw ha (SetLike.GradedMul.mul_mem hb hc),
    IsJordanBracket.bracket_leibniz hw hb c, IsJordanBracket.bracket_leibniz ha hb c,
    bracket_mul_left_of_jb hb hc h1,
    bracket_mul_left_of_jb hw hc (SetLike.GradedMul.mul_mem ha hb),
    IsJordanBracket.bracket_leibniz hw ha b, IsJordanBracket.bracket_leibniz hc ha b,
    bracket_mul_left_of_jb ha hb h1, IsJordanBracket.bracket_superSkew hb ha,
    IsJordanBracket.bracket_superSkew hc ha, IsJordanBracket.bracket_superSkew hc hb]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_add, smul_sub, smul_neg, smul_smul,
    mul_assoc]
  rw [mul_comm_bracket_koszul ha hb hc, mul_comm_bracket_koszul hc ha hb,
    mul_comm_bracket_koszul hb ha hc]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_bracket_koszul hw ha hc b, swap_left_bracket_koszul hw hb hc a,
    swap_left_bracket_koszul hw ha hb c, swap_left_bracket_one_koszul hw ha (b * c),
    swap_left_bracket_one_koszul hw hc (a * b), swap_left_bracket_koszul hb hw hc a,
    swap_left_bracket_one_koszul hb hc (w * a), swap_left_bracket_koszul ha hw hb c,
    swap_left_bracket_one_koszul ha hb (w * c)]
  simp only [smul_smul]
  obtain ⟨hca, hcb, hba, hbac⟩ := mul_comm_abc_eq ha hb hc
  rw [swap_left_mul_koszul hc hw a, swap_left_mul_koszul hb hw c, swap_left_mul_koszul hb hw a]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [swap_left_mul_koszul hb hw (c * a), swap_left_mul_koszul ha hw (b * c),
    swap_left_mul_koszul ha hw c]
  simp only [hca, hcb, hba, hbac, units_smul_mul_kd_right, smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]; abel

private lemma sjExpr_ssb_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 k) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.shift 𝒢 bracket b)
      (KantorDouble.base 𝒢 bracket c) (KantorDouble.shift 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  simp only [sjExpr, KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _
      (IsJordanBracket.bracket_mem (SetLike.GradedMul.mul_mem ha hc) hb),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (IsJordanBracket.bracket_mem ha hb),
    KantorDouble.base_mul_shift,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul]
  simp only [← KantorDouble.shift_add, ← KantorDouble.shift_sub, units_smul_shift]
  congr 1
  rw [bracket_mul_left_of_jb hw hc hb, bracket_mul_left_of_jb ha hc hb,
    IsJordanBracket.bracket_superSkew hc hb]
  simp only [add_mul, mul_add, mul_neg, neg_mul, units_smul_mul_kd_left,
    units_smul_mul_kd_right, smul_add, smul_neg, smul_smul, mul_assoc]
  rw [IsSuperCommutative.mul_comm_koszul hc ha,
    IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem hb hc) ha,
    IsSuperCommutative.mul_comm_koszul hc (IsJordanBracket.bracket_mem ha hb)]
  simp only [units_smul_mul_kd_right, smul_smul]
  rw [mul_left_comm_koszul hw (IsJordanBracket.bracket_mem hb h1) (a * c)]
  simp only [smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]; abel

private lemma sjExpr_sbs_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (_hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 (k + 1)) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.base 𝒢 bracket b)
      (KantorDouble.shift 𝒢 bracket c) (KantorDouble.shift 𝒢 bracket w) = 0 := by
  simp only [sjExpr, KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _
      (SetLike.GradedMul.mul_mem (IsJordanBracket.bracket_mem ha hc) hb),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (IsJordanBracket.bracket_mem ha hc),
    KantorDouble.base_mul_shift, KantorDouble.base_mul_base,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.shift_add, ← KantorDouble.shift_sub,
    units_smul_shift]
  congr 1
  simp only [mul_assoc]
  rw [IsSuperCommutative.mul_comm_koszul hb ha,
    IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha hc) hb,
    units_smul_mul_kd_right, units_smul_mul_kd_right]
  simp only [smul_smul]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]; abel

private lemma sjExpr_sss_base {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 (k + 1)) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.shift 𝒢 bracket b)
      (KantorDouble.shift 𝒢 bracket c) (KantorDouble.base 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  simp only [sjExpr, KantorDouble.base_mul_shift,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hc,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (IsJordanBracket.bracket_mem hb hc),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (IsJordanBracket.bracket_mem ha hc),
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ (IsJordanBracket.bracket_mem ha hb),
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul,
    ← KantorDouble.shift_add, ← KantorDouble.shift_sub,
    units_smul_shift]
  congr 1
  rw [bracket_mul_left_of_jb hw ha hb, bracket_mul_left_of_jb hw hc hb,
    IsJordanBracket.bracket_superSkew hc hb]
  simp only [add_mul, mul_neg, neg_mul, units_smul_mul_kd_left, units_smul_mul_kd_right,
    smul_add, smul_neg, smul_smul, mul_assoc]
  rw [IsSuperCommutative.mul_comm_koszul hc ha,
    IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha hb) hc,
    IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem hb hc) ha,
    IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha hc) hb]
  simp only [units_smul_mul_kd_right, smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]; abel

private lemma sjExpr_sss_shift {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) [IsJordanBracket 𝒢 bracket]
    {pw i j k : ZMod 2} {w a b c : Γ}
    (hw : w ∈ 𝒢 pw) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 (k + 1)) :
    sjExpr i j k (KantorDouble.shift 𝒢 bracket a) (KantorDouble.shift 𝒢 bracket b)
      (KantorDouble.shift 𝒢 bracket c) (KantorDouble.shift 𝒢 bracket w) = 0 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  simp only [sjExpr, KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hb,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hc,
    KantorDouble.base_mul_shift, KantorDouble.base_mul_base,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _
      (SetLike.GradedMul.mul_mem (IsJordanBracket.bracket_mem ha hc) hb),
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul]
  simp only [← KantorDouble.base_add, ← KantorDouble.base_sub, units_smul_base]
  congr 1
  rw [bracket_mul_left_of_jb (IsJordanBracket.bracket_mem hw ha) hb hc,
    bracket_mul_left_of_jb (IsJordanBracket.bracket_mem hw hc) hb ha,
    IsJordanBracket.bracket_leibniz hw (IsJordanBracket.bracket_mem ha hc) b,
    IsJordanBracket.bracket_superSkew (IsJordanBracket.bracket_mem hw hc) ha,
    IsJordanBracket.bracket_jacobi hw ha hc,
    IsJordanBracket.bracket_superSkew hc hw,
    IsJordanBracket.bracket_superSkew hb ha]
  simp only [add_mul, neg_mul, mul_neg,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_add, smul_sub, smul_neg, smul_smul,
    mul_assoc]
  rw [IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha hc)
    (IsJordanBracket.bracket_mem hw hb)]
  simp only [smul_smul]
  rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul,
        one_smul]; abel

private lemma kd_super_jordan {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {i j k : ZMod 2} {a b c : KantorDouble 𝒢 bracket}
    (ha : a ∈ kantorDoubleGrading R 𝒢 bracket i)
    (hb : b ∈ kantorDoubleGrading R 𝒢 bracket j)
    (hc : c ∈ kantorDoubleGrading R 𝒢 bracket k)
    (x : KantorDouble 𝒢 bracket) :
    ((x * a) * b) * c +
        (koszulSign i j * koszulSign i k * koszulSign j k) • (((x * c) * b) * a) +
        koszulSign j k • (x * ((a * c) * b)) =
      (x * a) * (b * c) + koszulSign i j • ((x * b) * (a * c)) +
        (koszulSign i k * koszulSign j k) • ((x * c) * (a * b)) := by
  apply eq_of_sub_eq_zero
  change sjExpr i j k a b c x = 0
  rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket a,
    ← KantorDouble.base_add_shift_fst_snd 𝒢 bracket b,
    ← KantorDouble.base_add_shift_fst_snd 𝒢 bracket c]
  rw [mem_kantorDoubleGrading_iff] at ha hb hc
  simp only [sjExpr_add_a, sjExpr_add_b, sjExpr_add_c]
  set ba := KantorDouble.base 𝒢 bracket (KantorDouble.fst 𝒢 bracket a)
  set bb := KantorDouble.base 𝒢 bracket (KantorDouble.fst 𝒢 bracket b)
  set bc := KantorDouble.base 𝒢 bracket (KantorDouble.fst 𝒢 bracket c)
  set sa := KantorDouble.shift 𝒢 bracket (KantorDouble.snd 𝒢 bracket a)
  set sb := KantorDouble.shift 𝒢 bracket (KantorDouble.snd 𝒢 bracket b)
  set sc := KantorDouble.shift 𝒢 bracket (KantorDouble.snd 𝒢 bracket c)
  suffices hhom : ∀ {pw : ZMod 2} {w : Γ}, w ∈ 𝒢 pw → ∀ (y : KantorDouble 𝒢 bracket),
      (y = KantorDouble.base 𝒢 bracket w ∨ y = KantorDouble.shift 𝒢 bracket w) →
      sjExpr i j k ba bb bc y + sjExpr i j k ba bb sc y +
        (sjExpr i j k ba sb bc y + sjExpr i j k ba sb sc y) +
        (sjExpr i j k sa bb bc y + sjExpr i j k sa bb sc y +
        (sjExpr i j k sa sb bc y + sjExpr i j k sa sb sc y)) = 0 by
    induction x using DirectSum.Decomposition.inductionOn (kantorDoubleGrading R 𝒢 bracket) with
    | zero => simp [sjExpr]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [sjExpr_add_x] at ih₁ ih₂ ⊢
      have hsum := congrArg₂ (· + ·) ih₁ ih₂
      rw [add_zero] at hsum; rw [← hsum]; abel
    | @homogeneous px u =>
      have hu := u.2
      rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket (u : KantorDouble 𝒢 bracket)]
      rw [mem_kantorDoubleGrading_iff] at hu
      simp only [sjExpr_add_x]
      have hsum := congrArg₂ (· + ·) (hhom hu.1 _ (Or.inl rfl)) (hhom hu.2 _ (Or.inr rfl))
      rw [add_zero] at hsum; rw [← hsum]; abel
  intro pw w hw y hy
  have hbbs : sjExpr i j k ba bb sc y = 0 := by
    dsimp only [ba, bb, sc]
    rw [sjExpr_swap_ac (base_mem_kantorDoubleGrading_iff.mpr ha.1)
      (base_mem_kantorDoubleGrading_iff.mpr hb.1)
      (shift_mem_kantorDoubleGrading_iff.mpr hc.2) y]
    rcases hy with rfl | rfl
    · rw [sjExpr_sbb_base 𝒢 bracket hw hc.2 hb.1 ha.1, smul_zero]
    · rw [sjExpr_sbb_shift 𝒢 bracket hw hc.2 hb.1 ha.1, smul_zero]
  have hbss : sjExpr i j k ba sb sc y = 0 := by
    dsimp only [ba, sb, sc]
    rw [sjExpr_swap_ac (base_mem_kantorDoubleGrading_iff.mpr ha.1)
      (shift_mem_kantorDoubleGrading_iff.mpr hb.2)
      (shift_mem_kantorDoubleGrading_iff.mpr hc.2) y]
    rcases hy with rfl | rfl
    · rw [sjExpr_ssb_base 𝒢 bracket hw hc.2 hb.2 ha.1, smul_zero]
    · rw [sjExpr_ssb_shift 𝒢 bracket hw hc.2 hb.2 ha.1, smul_zero]
  rw [hbbs, hbss]
  dsimp only [ba, bb, bc, sa, sb, sc]
  rcases hy with rfl | rfl
  · rw [sjExpr_bbb_base 𝒢 bracket hw ha.1 hb.1 hc.1,
      sjExpr_bsb_base 𝒢 bracket hw ha.1 hb.2 hc.1,
      sjExpr_sbb_base 𝒢 bracket hw ha.2 hb.1 hc.1, sjExpr_sbs_base 𝒢 bracket hw ha.2 hb.1 hc.2,
      sjExpr_ssb_base 𝒢 bracket hw ha.2 hb.2 hc.1, sjExpr_sss_base 𝒢 bracket hw ha.2 hb.2 hc.2]
    simp
  · rw [sjExpr_bbb_shift 𝒢 bracket hw ha.1 hb.1 hc.1,
      sjExpr_bsb_shift 𝒢 bracket hw ha.1 hb.2 hc.1,
      sjExpr_sbb_shift 𝒢 bracket hw ha.2 hb.1 hc.1, sjExpr_sbs_shift 𝒢 bracket hw ha.2 hb.1 hc.2,
      sjExpr_ssb_shift 𝒢 bracket hw ha.2 hb.2 hc.1, sjExpr_sss_shift 𝒢 bracket hw ha.2 hb.2 hc.2]
    simp

private lemma kd_rmul_sq_comm_even_pair {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {a₀ a₁ : Γ} (ha₀ : a₀ ∈ 𝒢 0) (ha₁ : a₁ ∈ 𝒢 1) (x : KantorDouble 𝒢 bracket) :
    let u := KantorDouble.base 𝒢 bracket a₀
    let v := KantorDouble.shift 𝒢 bracket a₁
    (x * (u * u)) * v + ((x * (u * v)) * u + (x * (u * v)) * u) =
      (x * u) * (u * v) + (x * u) * (u * v) + (x * v) * (u * u) := by
  dsimp only
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have ha₀₁ : a₀ * a₁ ∈ 𝒢 1 := by simpa [zero_add] using SetLike.GradedMul.mul_mem ha₀ ha₁
  have ha₀₀ : a₀ * a₀ ∈ 𝒢 0 := by simpa [zero_add] using SetLike.GradedMul.mul_mem ha₀ ha₀
  induction x using DirectSum.Decomposition.inductionOn (kantorDoubleGrading R 𝒢 bracket) with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [add_mul] at ih₁ ih₂ ⊢
    have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr ih₁) (sub_eq_zero.mpr ih₂)
    rw [add_zero] at hsum; exact eq_of_sub_eq_zero (by rw [← hsum]; abel)
  | @homogeneous pw w =>
    obtain ⟨w_val, hw⟩ := w
    change (w_val * (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.base 𝒢 bracket a₀)) *
          KantorDouble.shift 𝒢 bracket a₁ +
        ((w_val * (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁)) *
            KantorDouble.base 𝒢 bracket a₀ +
          (w_val * (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁)) *
            KantorDouble.base 𝒢 bracket a₀) =
      (w_val * KantorDouble.base 𝒢 bracket a₀) *
          (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁) +
        (w_val * KantorDouble.base 𝒢 bracket a₀) *
          (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁) +
        (w_val * KantorDouble.shift 𝒢 bracket a₁) *
          (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.base 𝒢 bracket a₀)
    rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket w_val]
    simp only [add_mul]
    rw [mem_kantorDoubleGrading_iff] at hw
    apply KantorDouble.ext 𝒢 bracket
    · simp only [KantorDouble.base_mul_base, KantorDouble.base_mul_shift,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀₀,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₁,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₀₁,
        KantorDouble.fst_mul, KantorDouble.fst_add, KantorDouble.fst_neg,
        KantorDouble.fst_base, KantorDouble.fst_shift,
        KantorDouble.snd_base, map_zero, zero_add, add_zero,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul]
      rw [bracket_mul_left_of_jb hw.2 ha₀₀ ha₁, IsJordanBracket.bracket_leibniz hw.2 ha₀ a₁,
        bracket_mul_left_of_jb (c := a₀ * a₁) hw.2 ha₀ ha₀₁,
        IsJordanBracket.bracket_leibniz hw.2 ha₀ a₁, bracket_mul_left_of_jb ha₀ ha₀ ha₁,
        bracket_mul_left_of_jb ha₀ ha₁ h1, IsJordanBracket.bracket_leibniz ha₀ ha₀ a₁,
        IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha₁ h1)
          (SetLike.GradedMul.mul_mem hw.2 ha₀₀),
        IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha₀ h1) ha₀₁]
      simp only [zero_add, add_zero, koszulSign_zero_left, koszulSign_zero_right,
        one_smul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc]
      have ha₀a₀_br : bracket a₀ a₀ = -bracket a₀ a₀ := by
        have hs := IsJordanBracket.bracket_superSkew (bracket := bracket) ha₀ ha₀
        rwa [koszulSign_zero_left, one_smul] at hs
      rw [(commute_of_mem_zero ha₀ a₁).symm.eq,
        ← mul_assoc (bracket (KantorDouble.snd 𝒢 bracket w_val) a₀) a₀ a₁,
        (commute_of_mem_zero ha₀ (bracket (KantorDouble.snd 𝒢 bracket w_val) a₀)).symm.eq,
        (commute_of_mem_zero ha₀ (bracket (KantorDouble.snd 𝒢 bracket w_val) a₁)).symm.eq,
        ← mul_assoc (bracket (KantorDouble.snd 𝒢 bracket w_val) 1) a₀ (a₀ * a₁),
        (commute_of_mem_zero ha₀ (bracket (KantorDouble.snd 𝒢 bracket w_val) 1)).symm.eq,
        mul_assoc a₀ (bracket (KantorDouble.snd 𝒢 bracket w_val) 1) (a₀ * a₁),
        ← mul_assoc (bracket (KantorDouble.snd 𝒢 bracket w_val) 1) a₀ a₁,
        (commute_of_mem_zero ha₀ (bracket (KantorDouble.snd 𝒢 bracket w_val) 1)).symm.eq,
        (commute_of_mem_zero ha₀ (bracket a₀ a₁)).symm.eq,
        IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha₁ h1)
          (SetLike.GradedMul.mul_mem hw.2 ha₀),
        IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha₀ h1)
          (SetLike.GradedMul.mul_mem ha₁ (SetLike.GradedMul.mul_mem hw.2 ha₀)),
        (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val)).symm.eq,
        ← mul_assoc a₁ a₀ (KantorDouble.snd 𝒢 bracket w_val),
        (commute_of_mem_zero ha₀ a₁).symm.eq,
        ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) a₀ (a₁ * bracket a₀ 1),
        (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val)).symm.eq]
      have h0_a₀a₀n := neg_two_zsmul_eq_zero
        (show 2 • (KantorDouble.snd 𝒢 bracket w_val * (bracket a₀ a₀ * a₁)) = 0 by
          rw [two_nsmul, ← mul_add, ← add_mul]; nth_rw 1 [ha₀a₀_br]
          rw [neg_add_cancel, zero_mul, mul_zero])
      rcases eq_zero_or_eq_one pw with rfl | rfl
      · have hw1 : KantorDouble.snd 𝒢 bracket w_val ∈ 𝒢 1 := by simpa using hw.2
        have ha₁w : a₁ * KantorDouble.snd 𝒢 bracket w_val =
            -(KantorDouble.snd 𝒢 bracket w_val * a₁) := by
          have hs := IsSuperCommutative.mul_comm_koszul ha₁ hw1
          rwa [koszulSign_one_one, Units.neg_smul, one_smul] at hs
        rw [mul_assoc a₀ a₁ (KantorDouble.snd 𝒢 bracket w_val), ha₁w]
        simp only [zero_add, add_zero, koszulSign_zero_left,
          koszulSign_one_one, neg_neg, Units.neg_smul, one_smul, neg_mul, mul_neg, mul_assoc]
        rw [← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) a₀ (a₀ * bracket a₁ 1),
          (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val)).symm.eq,
          mul_assoc a₀ (KantorDouble.snd 𝒢 bracket w_val) (a₀ * bracket a₁ 1),
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) a₀ (bracket a₁ 1),
          (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val)).symm.eq,
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) (bracket a₁ 1) (a₀ * a₀),
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val * bracket a₁ 1) a₀ a₀,
          (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val * bracket a₁ 1)).symm.eq,
          (commute_of_mem_zero ha₀
            (a₀ * (KantorDouble.snd 𝒢 bracket w_val * bracket a₁ 1))).symm.eq, mul_assoc]
        abel_nf at h0_a₀a₀n ⊢
        simp only [h0_a₀a₀n, neg_two_zsmul_bracket_one_mul 𝒢 _]
        abel
      · have hw0 : KantorDouble.snd 𝒢 bracket w_val ∈ 𝒢 0 := by
          simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using hw.2
        simp only [add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
          koszulSign_zero_left, koszulSign_zero_right, one_smul, mul_assoc]
        rw [← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) a₁ (bracket a₀ 1),
          (commute_of_mem_zero hw0 a₁).eq,
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) a₀ (a₀ * bracket a₁ 1),
          (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val)).symm.eq,
          mul_assoc a₀ (KantorDouble.snd 𝒢 bracket w_val) (a₀ * bracket a₁ 1),
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) a₀ (bracket a₁ 1),
          (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val)).symm.eq,
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val) (bracket a₁ 1) (a₀ * a₀),
          ← mul_assoc (KantorDouble.snd 𝒢 bracket w_val * bracket a₁ 1) a₀ a₀,
          (commute_of_mem_zero ha₀ (KantorDouble.snd 𝒢 bracket w_val * bracket a₁ 1)).symm.eq,
          (commute_of_mem_zero ha₀
            (a₀ * (KantorDouble.snd 𝒢 bracket w_val * bracket a₁ 1))).symm.eq, mul_assoc]
        abel_nf at h0_a₀a₀n ⊢
        simp only [h0_a₀a₀n, neg_two_zsmul_bracket_one_mul 𝒢 _, mul_assoc]
        abel
    · simp only [KantorDouble.base_mul_base, KantorDouble.base_mul_shift,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀₀,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₁,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₀₁,
        KantorDouble.snd_mul, KantorDouble.snd_add, KantorDouble.snd_neg,
        KantorDouble.fst_base, KantorDouble.snd_base, KantorDouble.snd_shift,
        paritySign_of_mem 𝒢 ha₀, paritySign_of_mem 𝒢 ha₀₀,
        zero_mul, neg_zero, mul_zero, zero_add,
        koszulSign_zero_right, koszulSign_one_one, Units.neg_smul, one_smul, mul_assoc]
      rw [(commute_of_mem_zero ha₀ a₁).symm.eq, ← mul_assoc a₀ a₀ a₁,
        (commute_of_mem_zero ha₀₀ a₁).eq]
      abel

private lemma kd_rmul_sq_comm_odd_pair {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {a₀ a₁ : Γ} (ha₀ : a₀ ∈ 𝒢 0) (ha₁ : a₁ ∈ 𝒢 1) (x : KantorDouble 𝒢 bracket) :
    let u := KantorDouble.base 𝒢 bracket a₀
    let v := KantorDouble.shift 𝒢 bracket a₁
    (x * (v * v)) * u + ((x * (u * v)) * v + (x * (v * u)) * v) =
      (x * v) * (v * u) + (x * u) * (v * v) + (x * v) * (u * v) := by
  dsimp only
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have ha₀₁ : a₀ * a₁ ∈ 𝒢 1 := by simpa [zero_add] using SetLike.GradedMul.mul_mem ha₀ ha₁
  have hbb₀ : bracket a₁ a₁ ∈ 𝒢 0 := by
    simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using IsJordanBracket.bracket_mem ha₁ ha₁
  have h2_a1sq : a₁ * a₁ + a₁ * a₁ = 0 := by
    have hs := IsSuperCommutative.mul_comm_koszul ha₁ ha₁
    rw [koszulSign_one_one, Units.neg_smul, one_smul] at hs
    nth_rw 1 [hs]; exact neg_add_cancel _
  have huv_eq : KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁ =
      KantorDouble.shift 𝒢 bracket a₁ * KantorDouble.base 𝒢 bracket a₀ := by
    simp [KantorDouble.base_mul_shift, KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀,
      koszulSign_zero_right, one_smul, (commute_of_mem_zero ha₀ a₁).eq]
  rw [← huv_eq]
  induction x using DirectSum.Decomposition.inductionOn (kantorDoubleGrading R 𝒢 bracket) with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [add_mul] at ih₁ ih₂ ⊢
    have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr ih₁) (sub_eq_zero.mpr ih₂)
    rw [add_zero] at hsum; exact eq_of_sub_eq_zero (by rw [← hsum]; abel)
  | @homogeneous pw w =>
    obtain ⟨w_val, hw⟩ := w
    change (w_val * (KantorDouble.shift 𝒢 bracket a₁ * KantorDouble.shift 𝒢 bracket a₁)) *
          KantorDouble.base 𝒢 bracket a₀ +
        ((w_val * (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁)) *
            KantorDouble.shift 𝒢 bracket a₁ +
          (w_val * (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁)) *
            KantorDouble.shift 𝒢 bracket a₁) =
      (w_val * KantorDouble.shift 𝒢 bracket a₁) *
          (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁) +
        (w_val * KantorDouble.base 𝒢 bracket a₀) *
          (KantorDouble.shift 𝒢 bracket a₁ * KantorDouble.shift 𝒢 bracket a₁) +
        (w_val * KantorDouble.shift 𝒢 bracket a₁) *
          (KantorDouble.base 𝒢 bracket a₀ * KantorDouble.shift 𝒢 bracket a₁)
    rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket w_val]
    simp only [add_mul]
    rw [mem_kantorDoubleGrading_iff] at hw
    apply KantorDouble.ext 𝒢 bracket
    · simp only [KantorDouble.base_mul_base, KantorDouble.base_mul_shift,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₁,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₀₁,
        KantorDouble.fst_mul, KantorDouble.fst_add, KantorDouble.fst_neg,
        KantorDouble.snd_neg, KantorDouble.fst_base, KantorDouble.fst_shift,
        KantorDouble.snd_base, KantorDouble.snd_shift, LinearMap.zero_apply,
        map_zero, map_neg, paritySign_of_mem 𝒢 ha₁, paritySign_of_mem 𝒢 ha₀₁,
        zero_mul, mul_zero, neg_zero, add_zero, mul_assoc,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul]
      have hwa₀ : KantorDouble.fst 𝒢 bracket w_val * a₀ ∈ 𝒢 (pw + 0) :=
        SetLike.GradedMul.mul_mem hw.1 ha₀
      rw [add_zero] at hwa₀
      rw [← mul_assoc (KantorDouble.fst 𝒢 bracket w_val) a₀ a₁,
        bracket_mul_left_of_jb hwa₀ ha₁ ha₁, bracket_mul_left_of_jb hw.1 ha₀ ha₁,
        bracket_mul_left_of_jb hw.1 ha₁ ha₀₁, bracket_mul_left_of_jb ha₀ ha₁ h1,
        IsJordanBracket.bracket_leibniz hw.1 ha₀ a₁,
        IsJordanBracket.bracket_leibniz ha₁ ha₀ a₁,
        IsJordanBracket.bracket_superSkew ha₁ ha₀,
        IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha₁ h1)
          (SetLike.GradedMul.mul_mem hwa₀ ha₁)]
      simp only [zero_add, add_zero, koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul,
        mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc]
      rw [(commute_of_mem_zero ha₀ (bracket a₁ a₁)).eq,
        (commute_of_mem_zero ha₀ (KantorDouble.fst 𝒢 bracket w_val)).symm.eq,
        ← mul_assoc (bracket (KantorDouble.fst 𝒢 bracket w_val) a₁) a₀ a₁,
        (commute_of_mem_zero ha₀ (bracket (KantorDouble.fst 𝒢 bracket w_val) a₁)).symm.eq,
        (commute_of_mem_zero ha₀ ((bracket a₁) 1 * (KantorDouble.fst 𝒢 bracket w_val * a₁))).eq,
        (commute_of_mem_zero ha₀ (a₁ * (KantorDouble.fst 𝒢 bracket w_val * a₁))).eq,
        ← mul_assoc (bracket a₁ 1) a₀ a₁, (commute_of_mem_zero ha₀ (bracket a₁ 1)).symm.eq,
        mul_assoc a₀ (bracket a₁ 1) a₁,
        IsSuperCommutative.mul_comm_koszul (IsJordanBracket.bracket_mem ha₁ h1) ha₁]
      have h_a1sq_kill : ∀ (z : Γ), z * (a₁ * a₁) + z * (a₁ * a₁) = 0 := fun z ↦ by
        rw [← mul_add, h2_a1sq, mul_zero]
      have hc1 : 2 • (bracket a₀ 1 * (a₁ * (KantorDouble.fst 𝒢 bracket w_val * a₁))) = 0 := by
        rw [two_nsmul, ← mul_add]
        have : a₁ * (KantorDouble.fst 𝒢 bracket w_val * a₁) +
            a₁ * (KantorDouble.fst 𝒢 bracket w_val * a₁) = 0 := by
          have hs := IsSuperCommutative.mul_comm_koszul hw.1 ha₁
          rcases eq_zero_or_eq_one pw with rfl | rfl
          · rw [koszulSign_zero_left, one_smul] at hs
            rw [hs, ← mul_assoc, ← add_mul, h2_a1sq, zero_mul]
          · rw [koszulSign_one_one, Units.neg_smul, one_smul] at hs
            rw [hs, mul_neg, ← mul_assoc, ← neg_add, ← add_mul, h2_a1sq, zero_mul, neg_zero]
        rw [this, mul_zero]
      have hc1n := neg_two_zsmul_eq_zero hc1
      have hc2 : 2 • (bracket (KantorDouble.fst 𝒢 bracket w_val) a₀ * (a₁ * a₁)) = 0 := by
        rw [two_nsmul]; exact h_a1sq_kill _
      have hc3 := neg_two_zsmul_eq_zero
        (show 2 • (bracket (KantorDouble.fst 𝒢 bracket w_val) 1 * (a₀ * (a₁ * a₁))) = 0 by
          rw [two_nsmul, ← mul_assoc]; exact h_a1sq_kill _)
      rcases eq_zero_or_eq_one pw with rfl | rfl <;>
        · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
            koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
            neg_neg, Units.neg_smul, one_smul, neg_mul, mul_neg, mul_assoc]
          rw [(commute_of_mem_zero ha₀ a₁).symm.eq,
            ← mul_assoc (KantorDouble.fst 𝒢 bracket w_val) a₀ a₁,
            (commute_of_mem_zero ha₀ (KantorDouble.fst 𝒢 bracket w_val)).symm.eq,
            mul_assoc a₀ (KantorDouble.fst 𝒢 bracket w_val) a₁]
          abel_nf at hc1 hc1n hc2 hc3 ⊢
          simp only [hc1, hc1n, hc2, hc3, two_zsmul_bracket_one_mul 𝒢 _,
            neg_two_zsmul_bracket_one_mul 𝒢 _]
          abel
    · simp only [KantorDouble.base_mul_base, KantorDouble.base_mul_shift,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ ha₀,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₁,
        KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₀₁,
        KantorDouble.snd_mul, KantorDouble.snd_add, KantorDouble.snd_neg,
        KantorDouble.fst_neg, KantorDouble.fst_base, KantorDouble.fst_shift,
        KantorDouble.snd_base, KantorDouble.snd_shift,
        map_zero, map_neg, paritySign_of_mem 𝒢 ha₀, paritySign_of_mem 𝒢 hbb₀,
        zero_mul, mul_zero, neg_zero, zero_add, add_zero,
        koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul]
      rw [IsJordanBracket.bracket_leibniz hw.2 ha₀ a₁]
      simp only [neg_mul, mul_neg, koszulSign_zero_right, one_smul]
      rw [(commute_of_mem_zero ha₀ _).eq]
      have h_a1sq_kill : ∀ (z : Γ), z * (a₁ * a₁) + z * (a₁ * a₁) = 0 := fun z ↦ by
        rw [← mul_add, h2_a1sq, mul_zero]
      have hc1 := h_a1sq_kill (bracket (KantorDouble.snd 𝒢 bracket w_val) a₀)
      have hc2 := h_a1sq_kill (bracket (KantorDouble.snd 𝒢 bracket w_val) 1 * a₀)
      calc -(KantorDouble.snd 𝒢 bracket w_val * bracket a₁ a₁ * a₀) +
            (-((bracket (KantorDouble.snd 𝒢 bracket w_val) a₀ * a₁ +
                bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * a₀ -
                bracket (KantorDouble.snd 𝒢 bracket w_val) 1 * (a₀ * a₁)) * a₁) +
              -((bracket (KantorDouble.snd 𝒢 bracket w_val) a₀ * a₁ +
                bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * a₀ -
                bracket (KantorDouble.snd 𝒢 bracket w_val) 1 * (a₀ * a₁)) * a₁)) =
          -(KantorDouble.snd 𝒢 bracket w_val * a₀ * bracket a₁ a₁) -
            (bracket (KantorDouble.snd 𝒢 bracket w_val) a₀ * (a₁ * a₁) +
              bracket (KantorDouble.snd 𝒢 bracket w_val) a₀ * (a₁ * a₁)) +
            (bracket (KantorDouble.snd 𝒢 bracket w_val) 1 * a₀ * (a₁ * a₁) +
              bracket (KantorDouble.snd 𝒢 bracket w_val) 1 * a₀ * (a₁ * a₁)) -
            (bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * a₀ * a₁ +
              bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * a₀ * a₁) := by
              rw [mul_assoc (KantorDouble.snd 𝒢 bracket w_val),
                (commute_of_mem_zero ha₀ (bracket a₁ a₁)).symm.eq]
              simp only [add_mul, sub_mul, mul_assoc]; abel
        _ = -(KantorDouble.snd 𝒢 bracket w_val * a₀ * bracket a₁ a₁) - 0 + 0 -
              (bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * a₀ * a₁ +
                bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * a₀ * a₁) := by
              rw [hc1, hc2]
        _ = -(bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * (a₀ * a₁)) +
              -(KantorDouble.snd 𝒢 bracket w_val * a₀ * bracket a₁ a₁) +
              -(bracket (KantorDouble.snd 𝒢 bracket w_val) a₁ * (a₀ * a₁)) := by
              simp only [mul_assoc]; abel

private lemma kd_rmul_sq_comm {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket]
    {i : ZMod 2} {a : KantorDouble 𝒢 bracket}
    (ha : a ∈ kantorDoubleGrading R 𝒢 bracket i) (x : KantorDouble 𝒢 bracket) :
    (x * (a * a)) * a = (x * a) * (a * a) := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  rw [mem_kantorDoubleGrading_iff] at ha
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [zero_add] at ha
    have ha₀ : a.1 ∈ 𝒢 0 := ha.1
    have ha₁ : a.2 ∈ 𝒢 1 := ha.2
    have ha₀_sq : a.1 * a.1 ∈ 𝒢 0 := by
      simpa [zero_add] using SetLike.GradedMul.mul_mem ha₀ ha₀
    have hbase : ∀ z : KantorDouble 𝒢 bracket,
        (z * (KantorDouble.base 𝒢 bracket a.1 * KantorDouble.base 𝒢 bracket a.1)) *
          KantorDouble.base 𝒢 bracket a.1 =
        (z * KantorDouble.base 𝒢 bracket a.1) *
          (KantorDouble.base 𝒢 bracket a.1 * KantorDouble.base 𝒢 bracket a.1) := fun z ↦ by
      apply KantorDouble.ext 𝒢 bracket
      · simp [paritySign_of_mem 𝒢 ha₀, paritySign_of_mem 𝒢 ha₀_sq, koszulSign_zero_right, mul_assoc]
      · simp [paritySign_of_mem 𝒢 ha₀, paritySign_of_mem 𝒢 ha₀_sq, koszulSign_zero_right, mul_assoc]
    have hshift_y : ∀ {b : Γ} (_hb : b ∈ 𝒢 1) {k : ZMod 2} {y : Γ} (hy : y ∈ 𝒢 k),
        (KantorDouble.shift 𝒢 bracket y *
          (KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket b)) *
          KantorDouble.shift 𝒢 bracket b =
        (KantorDouble.shift 𝒢 bracket y * KantorDouble.shift 𝒢 bracket b) *
          (KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket b) := by
      intro b hb k y hy
      have hc : bracket b b ∈ 𝒢 0 := by
        simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using IsJordanBracket.bracket_mem hb hb
      have hb1 : bracket b 1 ∈ 𝒢 (1 + 0) := IsJordanBracket.bracket_mem hb h1
      simp only [KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ hb,
        KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
        KantorDouble.base_mul_base, koszulSign_one_one, koszulSign_zero_right,
        Units.neg_smul, one_smul, neg_mul, mul_neg, neg_neg]
      congr 1
      rw [bracket_mul_left_of_jb hy hc hb,
        IsJordanBracket.bracket_superSkew hc hb,
        IsJordanBracket.bracket_odd_self hb,
        ← mul_assoc (bracket b 1) y (bracket b b),
        IsSuperCommutative.mul_comm_koszul hb1 hy]
      simp only [koszulSign_zero_left, one_smul,
        units_smul_mul_kd_left, smul_smul, mul_assoc, mul_neg]
      rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [show koszulSign ((0 : ZMod 2) + 0) 1 * koszulSign ((1 : ZMod 2) + 0) 0 = 1 by decide,
          one_smul, (commute_of_mem_zero hc (bracket b 1)).eq]
        abel
      · rw [show koszulSign ((1 : ZMod 2) + 0) 1 * koszulSign ((1 : ZMod 2) + 0) 1 = 1 by decide,
          one_smul, (commute_of_mem_zero hc (bracket b 1)).eq]
        abel
    have hshift : ∀ z : KantorDouble 𝒢 bracket,
        (z * (KantorDouble.shift 𝒢 bracket a.2 * KantorDouble.shift 𝒢 bracket a.2)) *
          KantorDouble.shift 𝒢 bracket a.2 =
        (z * KantorDouble.shift 𝒢 bracket a.2) *
          (KantorDouble.shift 𝒢 bracket a.2 * KantorDouble.shift 𝒢 bracket a.2) := fun z ↦ by
      induction z using DirectSum.Decomposition.inductionOn (kantorDoubleGrading R 𝒢 bracket) with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ => simp only [add_mul, ih₁, ih₂]
      | @homogeneous pz u =>
        obtain ⟨u_val, hu⟩ := u
        change (u_val * (KantorDouble.shift 𝒢 bracket a.2 * KantorDouble.shift 𝒢 bracket a.2)) *
              KantorDouble.shift 𝒢 bracket a.2 =
          (u_val * KantorDouble.shift 𝒢 bracket a.2) *
              (KantorDouble.shift 𝒢 bracket a.2 * KantorDouble.shift 𝒢 bracket a.2)
        rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket u_val,
          add_mul, add_mul, add_mul, add_mul]
        rw [mem_kantorDoubleGrading_iff] at hu
        rw [hshift_y ha₁ hu.2]
        congr 1
        have hc : bracket a.2 a.2 ∈ 𝒢 0 := by
          simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using IsJordanBracket.bracket_mem ha₁ ha₁
        apply KantorDouble.ext 𝒢 bracket <;>
          simp [KantorDouble.shift_mul_shift_of_mem 𝒢 bracket _ ha₁,
            KantorDouble.base_mul_shift,
            KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc,
            koszulSign_zero_right, koszulSign_one_one, Units.neg_smul, one_smul,
            mul_assoc, (commute_of_mem_zero hc _).eq]
    set u := KantorDouble.base 𝒢 bracket a.1
    set v := KantorDouble.shift 𝒢 bracket a.2
    have hu0 : u ∈ kantorDoubleGrading R 𝒢 bracket 0 :=
      (base_mem_kantorDoubleGrading_iff).mpr ha₀
    have hv0 : v ∈ kantorDoubleGrading R 𝒢 bracket 0 := by
      rw [shift_mem_kantorDoubleGrading_iff, zero_add]; exact ha₁
    have huv : u * v = v * u := by
      have hc := kd_mul_supercomm (bracket := bracket) hu0 hv0
      rwa [koszulSign_zero_left, one_smul] at hc
    have hpair1 := kd_rmul_sq_comm_even_pair (bracket := bracket) ha₀ ha₁ x
    have hpair2 := kd_rmul_sq_comm_odd_pair (bracket := bracket) ha₀ ha₁ x
    dsimp only at hpair1 hpair2
    rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket a]
    change (x * ((u + v) * (u + v))) * (u + v) = (x * (u + v)) * ((u + v) * (u + v))
    have hLHS : (x * ((u + v) * (u + v))) * (u + v) =
        (x * (u * u)) * u + (x * (v * v)) * v +
        ((x * (u * u)) * v + ((x * (u * v)) * u + (x * (u * v)) * u)) +
        ((x * (v * v)) * u + ((x * (u * v)) * v + (x * (v * u)) * v)) := by
      simp only [add_mul, mul_add, ← huv]
      abel
    have hRHS : (x * (u + v)) * ((u + v) * (u + v)) =
        (x * u) * (u * u) + (x * v) * (v * v) +
        ((x * u) * (u * v) + (x * u) * (u * v) + (x * v) * (u * u)) +
        ((x * v) * (v * u) + (x * u) * (v * v) + (x * v) * (u * v)) := by
      simp only [add_mul, mul_add, ← huv]
      abel
    rw [hLHS, hRHS, hbase x, hshift x, hpair1, hpair2]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide] at ha
    have ha1 : KantorDouble.fst 𝒢 bracket a ∈ 𝒢 1 := ha.1
    have ha2 : KantorDouble.snd 𝒢 bracket a ∈ 𝒢 0 := ha.2
    have ha₁ : a.1 ∈ 𝒢 1 := ha.1
    have ha₀ : a.2 ∈ 𝒢 0 := ha.2
    have ha1_sq_mem : a.1 * a.1 ∈ 𝒢 0 := by
      simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using SetLike.GradedMul.mul_mem ha₁ ha₁
    have h2_a1sq : a.1 * a.1 + a.1 * a.1 = 0 := by
      have hs := IsSuperCommutative.mul_comm_koszul ha₁ ha₁
      rw [koszulSign_one_one, Units.neg_smul, one_smul] at hs
      calc a.1 * a.1 + a.1 * a.1 = -(a.1 * a.1) + a.1 * a.1 := by nth_rw 1 [hs]
        _ = 0 := neg_add_cancel _
    set c : Γ := a.1 * a.1 + bracket a.2 a.2
    have hc0 : c ∈ 𝒢 0 :=
      (𝒢 0).add_mem ha1_sq_mem (by simpa using IsJordanBracket.bracket_mem ha₀ ha₀)
    have haa : a * a = KantorDouble.base 𝒢 bracket c := by
      apply KantorDouble.ext 𝒢 bracket
      · rw [KantorDouble.fst_mul, KantorDouble.fst_base, paritySign_of_mem 𝒢 ha2,
          koszulSign_zero_right, one_smul]
        rfl
      · rw [KantorDouble.snd_mul, KantorDouble.snd_base, paritySign_of_mem 𝒢 ha1,
          koszulSign_one_one, Units.neg_smul, one_smul, mul_neg,
          (commute_of_mem_zero ha2 _).eq, add_neg_cancel]
    have hc_skew : bracket a.2 a.2 = -bracket a.2 a.2 := by
      simpa [koszulSign_zero_left] using IsJordanBracket.bracket_superSkew ha₀ ha₀
    have h2_bb : bracket a.2 a.2 + bracket a.2 a.2 = 0 := by
      calc bracket a.2 a.2 + bracket a.2 a.2 =
          (-bracket a.2 a.2) + bracket a.2 a.2 := by nth_rw 1 [hc_skew]
        _ = 0 := neg_add_cancel _
    have h2c : c + c = 0 := by
      calc c + c = (a.1 * a.1 + a.1 * a.1) + (bracket a.2 a.2 + bracket a.2 a.2) := by
            dsimp only [c]; abel
        _ = 0 + 0 := by rw [h2_a1sq, h2_bb]
        _ = 0 := add_zero 0
    have h_a1sq_a2 : bracket (a.1 * a.1) a.2 = bracket a.2 1 * (a.1 * a.1) := by
      rw [bracket_mul_left_of_jb ha₁ ha₁ ha₀]
      have hbr1 : bracket a.1 a.2 ∈ 𝒢 1 := by
        simpa [add_zero] using IsJordanBracket.bracket_mem ha₁ ha₀
      have hcomm1 : bracket a.1 a.2 * a.1 = -(a.1 * bracket a.1 a.2) := by
        have hs := IsSuperCommutative.mul_comm_koszul hbr1 ha₁
        rwa [koszulSign_one_one, Units.neg_smul, one_smul] at hs
      simp only [koszulSign_zero_right, one_smul, hcomm1]
      abel
    have h_bb_a2 : bracket (bracket a.2 a.2) a.2 = bracket a.2 1 * bracket a.2 a.2 := by
      have hj := IsJordanBracket.bracket_jacobi (bracket := bracket) ha₀ ha₀ ha₀
      simp only [koszulSign_zero_left, one_smul, mul_one] at hj
      have h3 : (bracket a.2 1 * bracket a.2 a.2) + (bracket a.2 1 * bracket a.2 a.2) = 0 := by
        rw [← mul_add, h2_bb, mul_zero]
      have hc_a2 : bracket (bracket a.2 a.2) a.2 = -bracket a.2 (bracket a.2 a.2) := by
        have hbb0 : bracket a.2 a.2 ∈ 𝒢 0 := by
          simpa using IsJordanBracket.bracket_mem ha₀ ha₀
        simpa [koszulSign_zero_left] using IsJordanBracket.bracket_superSkew hbb0 ha₀
      apply eq_of_sub_eq_zero
      have hj0 : bracket a.2 (bracket a.2 a.2) -
          (bracket (bracket a.2 a.2) a.2 + bracket a.2 (bracket a.2 a.2) +
            bracket a.2 1 * bracket a.2 a.2 + bracket a.2 1 * bracket a.2 a.2 +
            bracket a.2 1 * bracket a.2 a.2) = 0 := sub_eq_zero.mpr hj
      rw [hc_a2] at hj0 ⊢
      calc -bracket a.2 (bracket a.2 a.2) - bracket a.2 1 * bracket a.2 a.2 =
          -(bracket a.2 (bracket a.2 a.2) -
            (-bracket a.2 (bracket a.2 a.2) + bracket a.2 (bracket a.2 a.2) +
              bracket a.2 1 * bracket a.2 a.2 + bracket a.2 1 * bracket a.2 a.2 +
              bracket a.2 1 * bracket a.2 a.2)) -
          (((bracket a.2 1 * bracket a.2 a.2) + (bracket a.2 1 * bracket a.2 a.2)) +
            ((bracket a.2 1 * bracket a.2 a.2) + (bracket a.2 1 * bracket a.2 a.2))) := by abel
        _ = -0 - (0 + 0) := by rw [hj0, h3]
        _ = 0 := by simp
    have h_c_snd : bracket c (KantorDouble.snd 𝒢 bracket a) =
        bracket (KantorDouble.snd 𝒢 bracket a) 1 * c := by
      change bracket c a.2 = bracket a.2 1 * c
      dsimp only [c]
      rw [map_add, LinearMap.add_apply, h_a1sq_a2, h_bb_a2, mul_add]
    rw [haa]
    induction x using DirectSum.Decomposition.inductionOn (kantorDoubleGrading R 𝒢 bracket) with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp only [add_mul, ih₁, ih₂]
    | @homogeneous px u =>
      obtain ⟨u_val, hu⟩ := u
      change (u_val * KantorDouble.base 𝒢 bracket c) * a =
        (u_val * a) * KantorDouble.base 𝒢 bracket c
      rw [← KantorDouble.base_add_shift_fst_snd 𝒢 bracket u_val,
        add_mul, add_mul, add_mul, add_mul]
      rw [mem_kantorDoubleGrading_iff] at hu
      congr 1
      · apply KantorDouble.ext 𝒢 bracket <;>
          simp [paritySign_of_mem 𝒢 hc0, koszulSign_zero_right, mul_assoc,
            (commute_of_mem_zero hc0 _).eq]
      · apply KantorDouble.ext 𝒢 bracket
        · simp only [KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc0,
            koszulSign_zero_right, one_smul, KantorDouble.fst_mul, KantorDouble.fst_shift,
            KantorDouble.snd_shift, KantorDouble.fst_base, KantorDouble.snd_base,
            zero_mul, zero_add, paritySign_of_mem 𝒢 ha2]
          have hu2 : KantorDouble.snd 𝒢 bracket u_val ∈ 𝒢 (px + 1) := hu.2
          rw [bracket_mul_left_of_jb hu2 hc0 ha2, h_c_snd]
          simp only [koszulSign_zero_right, one_smul]
          have hba1_mem : bracket (KantorDouble.snd 𝒢 bracket a) 1 ∈ 𝒢 0 := by
            simpa [add_zero] using IsJordanBracket.bracket_mem ha2 h1
          have hwc : KantorDouble.snd 𝒢 bracket u_val *
                (bracket (KantorDouble.snd 𝒢 bracket a) 1 * c) +
              bracket (KantorDouble.snd 𝒢 bracket a) 1 *
                (KantorDouble.snd 𝒢 bracket u_val * c) = 0 := by
            rw [← mul_assoc (KantorDouble.snd 𝒢 bracket u_val),
              (commute_of_mem_zero hba1_mem (KantorDouble.snd 𝒢 bracket u_val)).symm.eq,
              mul_assoc, ← mul_add, ← mul_add, h2c, mul_zero, mul_zero]
          rw [add_assoc, hwc, add_zero]
          simp only [map_zero, add_zero]
        · simp [KantorDouble.shift_mul_base_of_mem 𝒢 bracket _ hc0,
            paritySign_of_mem 𝒢 hc0, koszulSign_zero_right, mul_assoc,
            (commute_of_mem_zero hc0 _).eq]

private lemma isJordanSuperalgebra_of_isJordanBracket {R Γ : Type*} [CommRing R] [Ring Γ]
    [Algebra R Γ] {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} [IsJordanBracket 𝒢 bracket] :
    IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket) where
  mul_mem_grading := fun _ _ _ _ hx hy ↦ kd_mul_mem_grading hx hy
  mul_supercomm := fun _ _ _ _ hx hy ↦ kd_mul_supercomm hx hy
  rmul_sq_comm := fun _ _ ha x ↦ kd_rmul_sq_comm ha x
  super_jordan := fun _ _ _ _ _ _ ha hb hc x ↦ kd_super_jordan ha hb hc x

end KingMcCrimmonSufficiency

/-- **King--McCrimmon characterization**: over any commutative ring `R`, the Kantor double
`J(Γ, { , }) = Γ ⊕ Γx` of an associative supercommutative `R`-superalgebra `(Γ, 𝒢)` with respect
to an `R`-bilinear bracket `{ , }` is a Jordan superalgebra if and only if `{ , }` is a Jordan
bracket satisfying equations (5)--(7). -/
theorem isJordanSuperalgebra_kantorDouble_iff (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ]
    [Algebra R Γ] (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) :
    IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket) ↔ IsJordanBracket 𝒢 bracket :=
  ⟨fun hJ ↦ isJordanBracket_of_isJordanSuperalgebra hJ,
   fun hB ↦ @isJordanSuperalgebra_of_isJordanBracket R Γ _ _ _ 𝒢 _ _ bracket hB⟩

/-! ### Specialization to the Jordan superalgebra of vector type `J(Γ, D)` -/

section VectorSpecialization

variable {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]

/-- The bilinear bracket `{a, b} = D(a) * b - a * D(b)` induced by an `R`-derivation `D` of a
commutative `R`-algebra `Γ`. -/
def vectorBracket (D : Derivation R Γ Γ) : Γ →ₗ[R] Γ →ₗ[R] Γ where
  toFun a :=
    { toFun := fun b ↦ D a * b - a * D b
      map_add' := fun b₁ b₂ ↦ by simp only [map_add, mul_add]; ring
      map_smul' := fun r b ↦ by
        simp only [Derivation.map_smul, RingHom.id_apply, mul_smul_comm, smul_sub] }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    change D (a₁ + a₂) * b - (a₁ + a₂) * D b = (D a₁ * b - a₁ * D b) + (D a₂ * b - a₂ * D b)
    simp only [map_add, add_mul]; ring
  map_smul' r a := LinearMap.ext fun b ↦ by
    change D (r • a) * b - (r • a) * D b = r • (D a * b - a * D b)
    simp only [Derivation.map_smul, smul_mul_assoc, smul_sub]

/-- Evaluation formula for `vectorBracket D`. -/
@[simp, grind =]
theorem vectorBracket_apply (D : Derivation R Γ Γ) (a b : Γ) :
    vectorBracket D a b = D a * b - a * D b := rfl

/-- Canonical graded algebra isomorphism `J(Γ, D) ≃ J(Γ, { , })` identifying the Jordan
superalgebra of vector type `J(Γ, D)` with the Kantor double of `Γ` (concentrated in even degree)
equipped with `{a, b} = D(a) * b - a * D(b)`. -/
def vectorJordanEquivKantorDouble (D : Derivation R Γ Γ) :
    BinaryLie.SuperAlgEquiv R (vectorJordanGrading R D)
      (kantorDoubleGrading R (purelyEvenGrading R Γ) (vectorBracket D)) where
  toFun x := KantorDouble.mk (purelyEvenGrading R Γ) (vectorBracket D)
    (VectorJordan.fst D x) (VectorJordan.snd D x)
  invFun u := VectorJordan.mk D
    (KantorDouble.fst (purelyEvenGrading R Γ) (vectorBracket D) u)
    (KantorDouble.snd (purelyEvenGrading R Γ) (vectorBracket D) u)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' x y := by
    apply KantorDouble.ext (purelyEvenGrading R Γ) (vectorBracket D) <;> simp
  map_grading' i x := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp [mem_vectorJordanGrading_zero_iff, mem_kantorDoubleGrading_iff]
    · simp [mem_vectorJordanGrading_one_iff, mem_kantorDoubleGrading_iff,
        show (1 : ZMod 2) + 1 = 0 by decide]

/-- For every `R`-derivation `D` of a commutative `R`-algebra `Γ`, the bracket
`{a, b} = D(a) * b - a * D(b)` is a Jordan bracket on `Γ` (with purely even grading). -/
theorem isJordanBracket_vectorBracket (D : Derivation R Γ Γ) :
    IsJordanBracket (purelyEvenGrading R Γ) (vectorBracket D) :=
  (isJordanSuperalgebra_kantorDouble_iff R (purelyEvenGrading R Γ) (vectorBracket D)).mp
    ((superAlgEquiv_isJordanSuperalgebra_iff (vectorJordanEquivKantorDouble D)).mp
      (instIsJordanSuperalgebraVectorJordan R D))

end VectorSpecialization

end Papers.arxiv_1007_2772
