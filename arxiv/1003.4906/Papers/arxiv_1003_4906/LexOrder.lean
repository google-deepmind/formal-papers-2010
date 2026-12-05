module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun Daochun, Gu Zhendong, Liu Weiqun, Yue
   Chao, "The order of complex numbers", arXiv:1003.4906 (v1), https://arxiv.org/abs/1003.4906.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lexicographic Order on Complex Numbers

Formalizes Section 2 of Sun, Gu, Liu, and Yue, *The order of complex numbers* (`arXiv:1003.4906v1`),
defining the lexicographic total order on `ℂ` (comparing real parts first and imaginary parts
second), proving reflexivity, antisymmetry, transitivity, totality, and extension of the standard
order on `ℝ`, and establishing compatibility with addition and real scalar multiplication.

## Main declarations

- `Papers.arxiv_1003_4906.cle`, `Papers.arxiv_1003_4906.cge`,
  `Papers.arxiv_1003_4906.clt`: lexicographic weak and strict order relations on `ℂ`, with
  definitional characterizations `cle_def` and `cge_def`.
- `Papers.arxiv_1003_4906.cle_refl`, `Papers.arxiv_1003_4906.cge_and_cle_iff_eq`,
  `Papers.arxiv_1003_4906.cle_trans`, `Papers.arxiv_1003_4906.cle_or_cge`: order axioms and
  totality.
- `Papers.arxiv_1003_4906.toLexProd`: equivalence between `ℂ` under `cle` and `Lex (ℝ × ℝ)`.
- `Papers.arxiv_1003_4906.ofReal_cle_ofReal_iff`: compatibility with the standard order on `ℝ`.
- `Papers.arxiv_1003_4906.cle_add_iff_right`, `Papers.arxiv_1003_4906.add_cle_iff_cle_sub`,
  `Papers.arxiv_1003_4906.cle_add_cle`: additive order compatibility.
- `Papers.arxiv_1003_4906.cle_iff_smul_cle_of_pos`,
  `Papers.arxiv_1003_4906.cle_iff_smul_cge_of_neg`, `Papers.arxiv_1003_4906.cle_iff_neg_cge`:
  real scalar multiplication order preservation and reversal.

## Paper correspondence

- Section 2, Definition 1 (lexicographic weak and strict order on `ℂ`): `cle`, `cge`, `clt`.
- Section 2, Property 1 (reflexivity): `cle_refl`, `cge_refl`.
- Section 2, Property 2 (antisymmetry): `cge_and_cle_iff_eq`, `cle_antisymm`.
- Section 2, Property 3 (transitivity): `cle_trans`.
- Section 2 (totality, correspondence with `Lex (ℝ × ℝ)`, and restriction to `ℝ`): `cle_or_cge`,
  `toLexProd`, `toLexProd_le_iff`, `ofReal_cle_ofReal_iff`.
- Section 2, Theorem 1 (additive translation invariance): `cle_add_iff_right`, `cle_add_iff_left`.
- Section 2, Theorem 2 (transposing additive terms across `≤ᶜ`): `add_cle_iff_cle_sub`.
- Section 2, Theorem 3 (componentwise addition of inequalities): `cle_add_cle`.
- Section 2, Theorem 4 (positive real scalar compatibility): `cle_iff_smul_cle_of_pos`.
- Section 2, Theorem 5 (negative real scalar reversal and negation): `cle_iff_smul_cge_of_neg`,
  `cle_iff_neg_cge`.
-/

public section

namespace Papers.arxiv_1003_4906

/-- Lexicographic less-than-or-equal relation on `ℂ`: `cle a b` holds iff `a.re < b.re`, or
`a.re = b.re` and `a.im ≤ b.im`. -/
def cle (a b : ℂ) : Prop :=
  a.re < b.re ∨ (a.re = b.re ∧ a.im ≤ b.im)

/-- Lexicographic greater-than-or-equal relation on `ℂ`: `cge a b` holds iff `a.re > b.re`, or
`a.re = b.re` and `a.im ≥ b.im`. -/
def cge (a b : ℂ) : Prop :=
  b.re < a.re ∨ (b.re = a.re ∧ b.im ≤ a.im)

/-- Strict lexicographic less-than relation on `ℂ`. -/
def clt (a b : ℂ) : Prop :=
  cle a b ∧ ¬cle b a

/-- Scoped notation `a ≤ᶜ b` for `cle a b`. -/
scoped infix:50 " ≤ᶜ " => cle
/-- Scoped notation `a ≥ᶜ b` for `cge a b`. -/
scoped infix:50 " ≥ᶜ " => cge
/-- Scoped notation `a <ᶜ b` for `clt a b`. -/
scoped infix:50 " <ᶜ " => clt

/-- Definitional expansion of `cle`. -/
theorem cle_def (a b : ℂ) : (a ≤ᶜ b) ↔ a.re < b.re ∨ (a.re = b.re ∧ a.im ≤ b.im) :=
  Iff.rfl

/-- Definitional expansion of `cge`. -/
theorem cge_def (a b : ℂ) : (a ≥ᶜ b) ↔ b.re < a.re ∨ (b.re = a.re ∧ b.im ≤ a.im) :=
  Iff.rfl

/-- `a ≥ᶜ b` is equivalent to `b ≤ᶜ a`. -/
@[simp, grind =]
theorem cge_iff_cle (a b : ℂ) : (a ≥ᶜ b) ↔ (b ≤ᶜ a) :=
  Iff.rfl

/-- Characterization of the strict lexicographic order `a <ᶜ b`. -/
@[simp, grind =]
theorem clt_iff (a b : ℂ) : (a <ᶜ b) ↔ a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with hre | ⟨hre, him⟩
    · exact Or.inl hre
    · refine Or.inr ⟨hre, lt_of_le_of_ne him ?_⟩
      intro heq
      exact h2 (Or.inr ⟨hre.symm, heq.symm.le⟩)
  · rintro (hre | ⟨hre, him⟩)
    · refine ⟨Or.inl hre, ?_⟩
      rintro (hre' | ⟨hre', _⟩) <;> linarith
    · refine ⟨Or.inr ⟨hre, him.le⟩, ?_⟩
      rintro (hre' | ⟨_, him'⟩) <;> linarith

/-- Equivalence between `cle` and the standard lexicographic order on `Lex (ℝ × ℝ)`. -/
theorem cle_iff_toLex_le (a b : ℂ) :
    (a ≤ᶜ b) ↔ toLex (a.re, a.im) ≤ toLex (b.re, b.im) := by
  rw [Prod.Lex.toLex_le_toLex]
  rfl

/-- Reflexivity of the lexicographic order on `ℂ` (Property 1). -/
@[simp]
theorem cle_refl (a : ℂ) : a ≤ᶜ a :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Reflexivity of `cge`. -/
theorem cge_refl (a : ℂ) : a ≥ᶜ a :=
  cle_refl a

/-- Antisymmetry of the lexicographic order on `ℂ` (Property 2): `a ≥ᶜ b` and `a ≤ᶜ b` iff
`a = b`. -/
theorem cge_and_cle_iff_eq (a b : ℂ) : ((a ≥ᶜ b) ∧ (a ≤ᶜ b)) ↔ a = b := by
  constructor
  · rintro ⟨hge, hle⟩
    rcases hge with hre1 | ⟨hre1, him1⟩ <;> rcases hle with hre2 | ⟨hre2, him2⟩
    · linarith
    · linarith
    · linarith
    · exact Complex.ext hre2 (le_antisymm him2 him1)
  · rintro rfl
    exact ⟨cge_refl a, cle_refl a⟩

/-- Antisymmetry in implication form. -/
theorem cle_antisymm {a b : ℂ} (hab : a ≤ᶜ b) (hba : b ≤ᶜ a) : a = b :=
  (cge_and_cle_iff_eq a b).mp ⟨hba, hab⟩

/-- Transitivity of the lexicographic order on `ℂ` (Property 3). -/
theorem cle_trans {a b c : ℂ} (hab : a ≤ᶜ b) (hbc : b ≤ᶜ c) : a ≤ᶜ c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩

/-- Totality of the lexicographic order on `ℂ`: for all `a, b : ℂ`, `a ≤ᶜ b` or `a ≥ᶜ b`. -/
theorem cle_or_cge (a b : ℂ) : (a ≤ᶜ b) ∨ (a ≥ᶜ b) := by
  rcases lt_trichotomy a.re b.re with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a.im b.im with him | him
    · exact Or.inl (Or.inr ⟨heq, him⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, him⟩)
  · exact Or.inr (Or.inl hgt)

/-- Canonical bijection between `ℂ` and `Lex (ℝ × ℝ)`. -/
@[expose] def toLexProd : ℂ ≃ Lex (ℝ × ℝ) where
  toFun z := toLex (z.re, z.im)
  invFun p := ⟨(ofLex p).1, (ofLex p).2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

@[simp]
theorem toLexProd_apply (z : ℂ) : toLexProd z = toLex (z.re, z.im) :=
  rfl

@[simp]
theorem toLexProd_symm_apply (p : Lex (ℝ × ℝ)) :
    toLexProd.symm p = ⟨(ofLex p).1, (ofLex p).2⟩ :=
  rfl

/-- `toLexProd` preserves and reflects `cle` against the canonical linear order on `Lex (ℝ × ℝ)`. -/
theorem toLexProd_le_iff (a b : ℂ) : toLexProd a ≤ toLexProd b ↔ (a ≤ᶜ b) :=
  (cle_iff_toLex_le a b).symm

/-- The lexicographic order on `ℂ` extends the standard order on `ℝ`. -/
@[simp]
theorem ofReal_cle_ofReal_iff (x y : ℝ) : ((x : ℂ) ≤ᶜ (y : ℂ)) ↔ x ≤ y := by
  simp only [cle_def, Complex.ofReal_re, Complex.ofReal_im, le_rfl, and_true]
  exact (@le_iff_lt_or_eq ℝ _ x y).symm

/-- Translation invariance of `cle` on the right (Theorem 1). -/
theorem cle_add_iff_right (a b c : ℂ) : (a ≤ᶜ b) ↔ (a + c ≤ᶜ b + c) := by
  simp only [cle_def, Complex.add_re, Complex.add_im]
  constructor
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Translation invariance of `cle` on the left (Theorem 1, symmetric form). -/
theorem cle_add_iff_left (a b c : ℂ) : (a ≤ᶜ b) ↔ (c + a ≤ᶜ c + b) := by
  simpa [add_comm] using cle_add_iff_right a b c

/-- Moving a term from the left-hand side to the right-hand side of a `cle` inequality
(Theorem 2). -/
theorem add_cle_iff_cle_sub (a b c : ℂ) : (a + b ≤ᶜ c) ↔ (a ≤ᶜ c - b) := by
  rw [cle_add_iff_right (a + b) c (-b)]
  simp [sub_eq_add_neg]

/-- Componentwise addition of `cle` inequalities (Theorem 3). -/
theorem cle_add_cle {a b c d : ℂ} (hab : a ≤ᶜ b) (hcd : c ≤ᶜ d) : a + c ≤ᶜ b + d := by
  have h1 : a + c ≤ᶜ b + c := (cle_add_iff_right a b c).mp hab
  have h2 : b + c ≤ᶜ b + d := (cle_add_iff_left c d b).mp hcd
  exact cle_trans h1 h2

/-- Positive real scalar multiplication preserves and reflects `cle` (Theorem 4). -/
theorem cle_iff_smul_cle_of_pos {r : ℝ} (hr : 0 < r) (a b : ℂ) :
    (a ≤ᶜ b) ↔ ((r : ℂ) * a ≤ᶜ (r : ℂ) * b) := by
  simp only [cle_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (mul_lt_mul_of_pos_left hre hr)
    · exact Or.inr ⟨congrArg (r * ·) hre, mul_le_mul_of_nonneg_left him hr.le⟩
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (lt_of_mul_lt_mul_left hre hr.le)
    · exact Or.inr ⟨mul_left_cancel₀ hr.ne' hre, le_of_mul_le_mul_left him hr⟩

/-- Negative real scalar multiplication reverses `cle` to `cge` (Theorem 5). -/
theorem cle_iff_smul_cge_of_neg {r : ℝ} (hr : r < 0) (a b : ℂ) :
    (a ≤ᶜ b) ↔ ((r : ℂ) * a ≥ᶜ (r : ℂ) * b) := by
  simp only [cge_iff_cle, cle_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (mul_lt_mul_of_neg_left hre hr)
    · exact Or.inr ⟨congrArg (r * ·) hre.symm, mul_le_mul_of_nonpos_left him hr.le⟩
  · rintro (hre | ⟨hre, him⟩)
    · exact Or.inl (lt_of_mul_lt_mul_of_nonpos_left hre hr.le)
    · refine Or.inr ⟨(mul_left_cancel₀ hr.ne hre).symm, ?_⟩
      by_contra hnot
      push Not at hnot
      have hlt := mul_lt_mul_of_neg_left hnot hr
      linarith

/-- Negation reverses `cle` to `cge` (Theorem 5, special case `r = -1`). -/
theorem cle_iff_neg_cge (a b : ℂ) : (a ≤ᶜ b) ↔ (-a ≥ᶜ -b) := by
  have h := cle_iff_smul_cge_of_neg (by norm_num : (-1 : ℝ) < 0) a b
  simpa using h

end Papers.arxiv_1003_4906

end
