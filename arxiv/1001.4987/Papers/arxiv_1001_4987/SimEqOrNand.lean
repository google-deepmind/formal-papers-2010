module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.Relations
public import Papers.arxiv_1001_4987.SimEq
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Simulating equality: Lemma 8, Lemma 9, and `HasPPPEqCore` (Section 4)

This module proves:
* **Lemma 8** (`lemma:valid-eq`, `dyer.tex:744-748`): every `0`-valid, `1`-valid, non-complete
  Boolean relation of arity `r ≥ 2` ppp-defines `R_=` or `R_→`, hence `3`-simulates equality.
* **Lemma 9** (`lemma:OR-NAND-eq`, `dyer.tex:757-761`): if `R_OR ≤_ppp R₁` and `R_NAND ≤_ppp R₂`,
  then `{R₁, R₂}` admits a symmetric 4-step `BinaryEqGadget` and `3`-simulates equality.
* `HasPPPEqCore`: the upwards-closed, complement-invariant equality-simulation core used in
  Lemma 10 and Theorem 11.

## Main definitions

* `Papers.arxiv_1001_4987.HasPPPEqCore`: ppp-definable equality core.

## Main results

* `Papers.arxiv_1001_4987.lemma_valid_ppp_eq_or_imp`,
  `Papers.arxiv_1001_4987.lemma_valid_eq`: **Lemma 8**.
* `Papers.arxiv_1001_4987.lemma_OR_NAND_eq_gadget`,
  `Papers.arxiv_1001_4987.lemma_OR_NAND_eq`: **Lemma 9**.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Logic.PL

private theorem flatMap_singleton_eq_map' {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

/-! ### Lemma 8 (`lemma:valid-eq`): `0`-valid, `1`-valid, non-complete `R` (`r ≥ 2`) -/

/-- Every `0`-valid, `1`-valid, non-complete Boolean relation of arity `r ≥ 2` ppp-defines either
`R_=` or `R_→`. -/
theorem lemma_valid_ppp_eq_or_imp : ∀ {r : ℕ}, 2 ≤ r → ∀ {R : BoolRel r},
    IsZeroValid R → IsOneValid R → ¬ IsComplete R →
    PPPReducible rEq R ∨ PPPReducible rImp R := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro hr R h0 h1 hnc
    rcases Nat.eq_or_lt_of_le hr with heq | hgt
    · have hr1 : r = 1 := by omega
      subst hr1
      have h00 : (fun _ : Fin 2 => false) ∈ R := h0
      have h11 : (fun _ : Fin 2 => true) ∈ R := h1
      let t01 : Fin 2 → Bool := fun i => decide (i = 1)
      let t10 : Fin 2 → Bool := fun i => decide (i = 0)
      by_cases h01 : t01 ∈ R
      · by_cases h10 : t10 ∈ R
        · exfalso; apply hnc
          ext a; simp only [Finset.mem_univ, iff_true]
          cases ha0 : a 0 <;> cases ha1 : a 1
          · have ha : a = fun _ => false := by funext i; fin_cases i <;> simp [ha0, ha1]
            exact ha ▸ h00
          · have ha : a = t01 := by funext i; fin_cases i <;> simp [t01, ha0, ha1]
            exact ha ▸ h01
          · have ha : a = t10 := by funext i; fin_cases i <;> simp [t10, ha0, ha1]
            exact ha ▸ h10
          · have ha : a = fun _ => true := by funext i; fin_cases i <;> simp [ha0, ha1]
            exact ha ▸ h11
        · right
          have hReq : R = rImp := by
            ext a; rw [mem_rImp]
            cases ha0 : a 0 <;> cases ha1 : a 1
            · have ha : a = fun _ => false := by funext i; fin_cases i <;> simp [ha0, ha1]
              simp [ha, h00]
            · have ha : a = t01 := by funext i; fin_cases i <;> simp [t01, ha0, ha1]
              simp [ha, h01]
            · have ha : a = t10 := by funext i; fin_cases i <;> simp [t10, ha0, ha1]
              simp [ha, h10]
            · have ha : a = fun _ => true := by funext i; fin_cases i <;> simp [ha0, ha1]
              simp [ha, h11]
          rw [hReq]; exact .refl rImp
      · by_cases h10 : t10 ∈ R
        · right
          have hReq : permuteCol (Equiv.swap (0 : Fin 2) 1) R = rImp := by
            ext a
            simp only [mem_permuteCol, mem_rImp]
            cases ha0 : a 0 <;> cases ha1 : a 1
            · have ha : a ∘ Equiv.swap (0 : Fin 2) 1 = fun _ => false := by
                funext i; fin_cases i <;> simp [ha0, ha1]
              simp [ha, h00]
            · have ha : a ∘ Equiv.swap (0 : Fin 2) 1 = t10 := by
                funext i; fin_cases i <;> simp [t10, ha0, ha1]
              simp [ha, h10]
            · have ha : a ∘ Equiv.swap (0 : Fin 2) 1 = t01 := by
                funext i; fin_cases i <;> simp [t01, ha0, ha1]
              simp [ha, h01]
            · have ha : a ∘ Equiv.swap (0 : Fin 2) 1 = fun _ => true := by
                funext i; fin_cases i <;> simp [ha0, ha1]
              simp [ha, h11]
          rw [← hReq]; exact .permute _ (.refl R)
        · left
          have hReq : R = rEq := by
            ext a; rw [mem_rEq]
            cases ha0 : a 0 <;> cases ha1 : a 1
            · have ha : a = fun _ => false := by funext i; fin_cases i <;> simp [ha0, ha1]
              simp [ha, h00]
            · have ha : a = t01 := by funext i; fin_cases i <;> simp [t01, ha0, ha1]
              simp [ha, h01]
            · have ha : a = t10 := by funext i; fin_cases i <;> simp [t10, ha0, ha1]
              simp [ha, h10]
            · have ha : a = fun _ => true := by funext i; fin_cases i <;> simp [ha0, ha1]
              simp [ha, h11]
          rw [hReq]; exact .refl rEq
    · by_cases hproj : ∃ k : Fin (r + 1), ¬ IsComplete (projCol k R)
      · obtain ⟨k, hnc_k⟩ := hproj
        have h0_k : IsZeroValid (projCol k R) := mem_projCol.mpr ⟨_, h0, rfl⟩
        have h1_k : IsOneValid (projCol k R) := mem_projCol.mpr ⟨_, h1, rfl⟩
        rcases ih (by omega) h0_k h1_k hnc_k with hEq | hImp
        · exact Or.inl (hEq.trans (.proj k (.refl R)))
        · exact Or.inr (hImp.trans (.proj k (.refl R)))
      · push Not at hproj
        have hex_miss : ∃ x : Fin (r + 1) → Bool, x ∉ R := by
          by_contra hall; push Not at hall; apply hnc; ext x; simp [hall x]
        obtain ⟨x, hx⟩ := hex_miss
        have hex_t : ∃ i : Fin (r + 1), x i = true := by
          by_contra hall; push Not at hall; apply hx
          have hx0 : x = fun _ => false := by funext i; exact Bool.eq_false_iff.mpr (hall i)
          exact hx0 ▸ (show (fun _ => false) ∈ R from h0)
        have hex_f : ∃ j : Fin (r + 1), x j = false := by
          by_contra hall; push Not at hall; apply hx
          have hx1 : x = fun _ => true := by
            funext i; exact Bool.eq_true_of_not_eq_false (hall i)
          exact hx1 ▸ (show (fun _ => true) ∈ R from h1)
        obtain ⟨i, hi⟩ := hex_t
        obtain ⟨j, hj⟩ := hex_f
        have hne_ij : i ≠ j := fun h => by rw [h, hj] at hi; exact Bool.false_ne_true hi
        have hxi : Function.update x i false ∈ R := by
          have hmem : (x ∘ i.succAbove) ∈ projCol i R := by
            rw [hproj i]; exact Finset.mem_univ _
          obtain ⟨b, hbR, hbeq⟩ := mem_projCol.mp hmem
          have hbi : b i = false := by
            by_contra hbt
            have hbt' := Bool.eq_true_of_not_eq_false hbt
            apply hx
            have hxb : x = b := by
              funext k
              by_cases hki : k = i
              · rw [hki, hi, hbt']
              · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
                exact (congrFun hbeq l).symm
            exact hxb ▸ hbR
          have hub : Function.update x i false = b := by
            funext k
            by_cases hki : k = i
            · rw [hki, Function.update_self, hbi]
            · rw [Function.update_of_ne hki]
              obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
              exact (congrFun hbeq l).symm
          exact hub ▸ hbR
        have hxj : Function.update x j true ∈ R := by
          have hmem : (x ∘ j.succAbove) ∈ projCol j R := by
            rw [hproj j]; exact Finset.mem_univ _
          obtain ⟨b, hbR, hbeq⟩ := mem_projCol.mp hmem
          have hbj : b j = true := by
            by_contra hbf
            have hbf' := Bool.eq_false_iff.mpr hbf
            apply hx
            have hxb : x = b := by
              funext k
              by_cases hkj : k = j
              · rw [hkj, hj, hbf']
              · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
                exact (congrFun hbeq l).symm
            exact hxb ▸ hbR
          have hub : Function.update x j true = b := by
            funext k
            by_cases hkj : k = j
            · rw [hkj, Function.update_self, hbj]
            · rw [Function.update_of_ne hkj]
              obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
              exact (congrFun hbeq l).symm
          exact hub ▸ hbR
        let f : Fin 2 ↪ Fin (r + 1) :=
          ⟨fun t => if t = 0 then i else j, fun a b h => by
            fin_cases a <;> fin_cases b <;> simp_all⟩
        let P : Finset (Fin (r + 1) × Bool) :=
          (Finset.univ.filter fun k : Fin (r + 1) => k ≠ i ∧ k ≠ j).image fun k => (k, x k)
        let S : BoolRel 2 := Finset.univ.filter fun a =>
          ∃ b ∈ R, (∀ t, b (f t) = a t) ∧ ∀ jc ∈ P, b jc.1 = jc.2
        have hS_ppp : PPPReducible S R :=
          ppPReducible_of_normalForm ⟨f, P, fun a => by simp [S]⟩
        have hf0 : f 0 = i := rfl
        have hf1 : f 1 = j := rfl
        have hS00 : (fun _ : Fin 2 => false) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Function.update x i false, hxi, fun t => ?_, fun jc hjc => ?_⟩
          · fin_cases t
            · change Function.update x i false (f 0) = false; rw [hf0]; simp
            · change Function.update x i false (f 1) = false; rw [hf1]; simp [hne_ij.symm, hj]
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjc
            have hk' := (Finset.mem_filter.mp hk).2
            simp [hk'.1]
        have hS11 : (fun _ : Fin 2 => true) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Function.update x j true, hxj, fun t => ?_, fun jc hjc => ?_⟩
          · fin_cases t
            · change Function.update x j true (f 0) = true; rw [hf0]; simp [hne_ij, hi]
            · change Function.update x j true (f 1) = true; rw [hf1]; simp
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjc
            have hk' := (Finset.mem_filter.mp hk).2
            simp [hk'.2]
        have hS10 : (fun t : Fin 2 => decide (t = 0)) ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          rintro b ⟨hbR, hbf, hbP⟩
          apply hx
          have hxb : x = b := by
            funext k
            by_cases hki : k = i
            · rw [hki, hi, ← hf0]; exact (hbf 0).symm
            · by_cases hkj : k = j
              · rw [hkj, hj, ← hf1]; exact (hbf 1).symm
              · exact (hbP (k, x k) (Finset.mem_image.mpr
                  ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hkj⟩, rfl⟩)).symm
          exact hxb ▸ hbR
        by_cases h01 : (fun t : Fin 2 => decide (t = 1)) ∈ S
        · right
          have hSeq : S = rImp := by
            ext a; simp only [mem_rImp]
            cases ha0 : a 0 <;> cases ha1 : a 1
            · have ha : a = fun _ => false := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, hS00]
            · have ha : a = fun t => decide (t = 1) := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, h01]
            · have ha : a = fun t => decide (t = 0) := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, hS10]
            · have ha : a = fun _ => true := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, hS11]
          exact hSeq ▸ hS_ppp
        · left
          have hSeq : S = rEq := by
            ext a; simp only [mem_rEq]
            cases ha0 : a 0 <;> cases ha1 : a 1
            · have ha : a = fun _ => false := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, hS00]
            · have ha : a = fun t => decide (t = 1) := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, h01]
            · have ha : a = fun t => decide (t = 0) := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, hS10]
            · have ha : a = fun _ => true := by funext t; fin_cases t <;> simp [ha0, ha1]
              simp [ha, hS11]
          exact hSeq ▸ hS_ppp

/-- Constructive `BinaryEqGadget` version of **Lemma 8** (`lemma:valid-eq`). -/
theorem lemma_valid_eq_gadget {r : ℕ} (hr : 2 ≤ r) {R : BoolRel r}
    (h0 : IsZeroValid R) (h1 : IsOneValid R) (hnc : ¬ IsComplete R) :
    Nonempty (BinaryEqGadget (fun _ : Unit => r) (singleSem R)) := by
  rcases lemma_valid_ppp_eq_or_imp hr h0 h1 hnc with hEq | hImp
  · exact lemma_proj_eq_gadget (Or.inl hEq)
  · exact lemma_proj_eq_gadget (Or.inr (Or.inr hImp))

/-- **Lemma 8** (`lemma:valid-eq`, `dyer.tex:744-748`): every `0`-valid, `1`-valid, non-complete
Boolean relation of arity `r ≥ 2` `3`-simulates equality. -/
theorem lemma_valid_eq {r : ℕ} (hr : 2 ≤ r) {R : BoolRel r}
    (h0 : IsZeroValid R) (h1 : IsOneValid R) (hnc : ¬ IsComplete R) :
    RelDSimulatesEq 3 R :=
  (lemma_valid_eq_gadget hr h0 h1 hnc).some.toDSimulatesEq le_rfl

/-! ### Lemma 9 (`lemma:OR-NAND-eq`): `R_OR ≤_ppp R` and `R_NAND ≤_ppp R'` -/

/-- Constructive `BinaryEqGadget` version of **Lemma 9** (`lemma:OR-NAND-eq`, `dyer.tex:757-761`):
builds the symmetric 4-step block
`OR(z, y₁) ∧ NAND(y₁, y₂) ∧ OR(y₃, y₂) ∧ NAND(x, y₃)`
with port `0 = x`, port `1 = z`, internal degree `≤ 2`, equal multiplicity
`256 * a₀₁ * b₁₀ * a₁₀ * b₀₁ ≥ 1`, and `0` extensions for `(x = 1, z = 0)`. -/
theorem lemma_OR_NAND_eq_gadget {r₁ r₂ : ℕ} {R₁ : BoolRel r₁} {R₂ : BoolRel r₂}
    (hOR : PPPReducible rOr R₁) (hNAND : PPPReducible rNand R₂) :
    Nonempty (BinaryEqGadget (pairArity r₁ r₂) (pairSem R₁ R₂)) := by
  classical
  have hvar0_or : (∃ a ∈ rOr, a 0 = false) ∧ (∃ a ∈ rOr, a 0 = true) :=
    ⟨⟨fun k => decide (k = 1), by simp [mem_rOr], rfl⟩, ⟨fun _ => true, by simp [mem_rOr], rfl⟩⟩
  have hvar1_or : (∃ a ∈ rOr, a 1 = false) ∧ (∃ a ∈ rOr, a 1 = true) :=
    ⟨⟨fun k => decide (k = 0), by simp [mem_rOr], rfl⟩, ⟨fun _ => true, by simp [mem_rOr], rfl⟩⟩
  have hvar0_nand : (∃ a ∈ rNand, a 0 = false) ∧ (∃ a ∈ rNand, a 0 = true) :=
    ⟨⟨fun _ => false, by simp [mem_rNand], rfl⟩,
      ⟨fun k => decide (k = 0), by simp [mem_rNand], rfl⟩⟩
  have hvar1_nand : (∃ a ∈ rNand, a 1 = false) ∧ (∃ a ∈ rNand, a 1 = true) :=
    ⟨⟨fun _ => false, by simp [mem_rNand], rfl⟩,
      ⟨fun k => decide (k = 1), by simp [mem_rNand], rfl⟩⟩
  obtain ⟨i₀, i₁, P₁, val₁, hne₁, hP10, hP11, hspec₁⟩ :=
    extract_clean_pins_2 hOR hvar0_or hvar1_or
  obtain ⟨j₀, j₁, P₂, val₂, hne₂, hP20, hP21, hspec₂⟩ :=
    extract_clean_pins_2 hNAND hvar0_nand hvar1_nand
  let auxN := 3 + 2 * r₁ + 2 * r₂
  let base1 := 5
  let base2 := 5 + r₁
  let base3 := 5 + r₁ + r₂
  let base4 := 5 + 2 * r₁ + r₂
  let col1 (k : Fin r₁) : ℕ := if k = i₀ then 1 else if k = i₁ then 2 else base1 + k.val
  let col2 (k : Fin r₂) : ℕ := if k = j₀ then 2 else if k = j₁ then 3 else base2 + k.val
  let col3 (k : Fin r₁) : ℕ := if k = i₀ then 4 else if k = i₁ then 3 else base3 + k.val
  let col4 (k : Fin r₂) : ℕ := if k = j₀ then 0 else if k = j₁ then 4 else base4 + k.val
  let c1 : Constraint (WithPins Bool) ℕ := ⟨.base false, List.ofFn col1⟩
  let c2 : Constraint (WithPins Bool) ℕ := ⟨.base true, List.ofFn col2⟩
  let c3 : Constraint (WithPins Bool) ℕ := ⟨.base false, List.ofFn col3⟩
  let c4 : Constraint (WithPins Bool) ℕ := ⟨.base true, List.ofFn col4⟩
  let mkPins {r : ℕ} (P : Finset (Fin r)) (val : Fin r → Bool) (base : ℕ) :
      CSP (WithPins Bool) ℕ :=
    P.toList.map fun k => ⟨if val k then .pinOne else .pinZero, [base + k.val]⟩
  let F : CSP (WithPins Bool) ℕ :=
    c1 :: c2 :: c3 :: c4 ::
      (mkPins P₁ val₁ base1 ++ mkPins P₂ val₂ base2 ++
       mkPins P₁ val₁ base3 ++ mkPins P₂ val₂ base4)
  set A01 := R₁.filter fun b => b i₀ = false ∧ b i₁ = true ∧ ∀ k ∈ P₁, b k = val₁ k
  set A10 := R₁.filter fun b => b i₀ = true ∧ b i₁ = false ∧ ∀ k ∈ P₁, b k = val₁ k
  set B01 := R₂.filter fun b => b j₀ = false ∧ b j₁ = true ∧ ∀ k ∈ P₂, b k = val₂ k
  set B10 := R₂.filter fun b => b j₀ = true ∧ b j₁ = false ∧ ∀ k ∈ P₂, b k = val₂ k
  have hA01_pos : 1 ≤ A01.card := Finset.card_pos.mpr (by
    obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec₁ (fun k => decide (k = 1))).mp (by simp [mem_rOr])
    exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩)
  have hA10_pos : 1 ≤ A10.card := Finset.card_pos.mpr (by
    obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec₁ (fun k => decide (k = 0))).mp (by simp [mem_rOr])
    exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩)
  have hB01_pos : 1 ≤ B01.card := Finset.card_pos.mpr (by
    obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec₂ (fun k => decide (k = 1))).mp (by simp [mem_rNand])
    exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩)
  have hB10_pos : 1 ≤ B10.card := Finset.card_pos.mpr (by
    obtain ⟨b, hbR, h0, h1, hP⟩ := (hspec₂ (fun k => decide (k = 0))).mp (by simp [mem_rNand])
    exact ⟨b, Finset.mem_filter.mpr ⟨hbR, h0, h1, hP⟩⟩)
  have hOR_no00 : ∀ b ∈ R₁, (∀ k ∈ P₁, b k = val₁ k) → ¬ (b i₀ = false ∧ b i₁ = false) := by
    rintro b hbR hbP ⟨h0, h1⟩
    have hm : (fun _ : Fin 2 => false) ∈ rOr := (hspec₁ _).mpr ⟨b, hbR, h0, h1, hbP⟩
    simp [mem_rOr] at hm
  have hNAND_no11 : ∀ b ∈ R₂, (∀ k ∈ P₂, b k = val₂ k) → ¬ (b j₀ = true ∧ b j₁ = true) := by
    rintro b hbR hbP ⟨h0, h1⟩
    have hm : (fun _ : Fin 2 => true) ∈ rNand := (hspec₂ _).mpr ⟨b, hbR, h0, h1, hbP⟩
    simp [mem_rNand] at hm
  have heval_iff : ∀ (x z : Bool) (τ : Fin auxN → Bool),
      F.eval (withPinsSem (pairSem R₁ R₂))
        (fun v => if v = 0 then x else if v = 1 then z
          else if h : v - 2 < auxN then τ ⟨v - 2, h⟩ else false) = true ↔
      let y1 := τ ⟨0, by omega⟩
      let y2 := τ ⟨1, by omega⟩
      let y3 := τ ⟨2, by omega⟩
      (fun k : Fin r₁ =>
        if k = i₀ then z else if k = i₁ then y1 else τ ⟨3 + k.val, by omega⟩) ∈ R₁ ∧
      (fun k : Fin r₂ =>
        if k = j₀ then y1 else if k = j₁ then y2 else τ ⟨3 + r₁ + k.val, by omega⟩) ∈ R₂ ∧
      (fun k : Fin r₁ =>
        if k = i₀ then y3 else if k = i₁ then y2 else τ ⟨3 + r₁ + r₂ + k.val, by omega⟩) ∈ R₁ ∧
      (fun k : Fin r₂ =>
        if k = j₀ then x else if k = j₁ then y3
        else τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩) ∈ R₂ ∧
      (∀ k ∈ P₁, τ ⟨3 + k.val, by omega⟩ = val₁ k) ∧
      (∀ k ∈ P₂, τ ⟨3 + r₁ + k.val, by omega⟩ = val₂ k) ∧
      (∀ k ∈ P₁, τ ⟨3 + r₁ + r₂ + k.val, by omega⟩ = val₁ k) ∧
      (∀ k ∈ P₂, τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩ = val₂ k) := by
    intro x z τ
    let σ : ℕ → Bool := fun v => if v = 0 then x else if v = 1 then z
      else if h : v - 2 < auxN then τ ⟨v - 2, h⟩ else false
    have hσ2 : σ 2 = τ ⟨0, by omega⟩ := by
      simp only [σ, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show 2 - 2 < auxN by omega, ↓reduceIte, ↓reduceDIte]
    have hσ3 : σ 3 = τ ⟨1, by omega⟩ := by
      simp only [σ, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show 3 - 2 < auxN by omega, ↓reduceIte, ↓reduceDIte]
    have hσ4 : σ 4 = τ ⟨2, by omega⟩ := by
      simp only [σ, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show 4 - 2 < auxN by omega, ↓reduceIte, ↓reduceDIte]
    have hpin0 : ∀ b : Bool, withPinsSem (pairSem R₁ R₂) .pinZero [b] = !b := by
      intro b; cases b <;> rfl
    have hpin1 : ∀ b : Bool, withPinsSem (pairSem R₁ R₂) .pinOne [b] = b := by
      intro b; cases b <;> rfl
    have hσ_off : ∀ (b t : ℕ) (hb : 2 ≤ b) (hlt : b - 2 + t < auxN),
        σ (b + t) = τ ⟨b - 2 + t, hlt⟩ := by
      intro b t hb hlt
      have hne0 : b + t ≠ 0 := by omega
      have hne1 : b + t ≠ 1 := by omega
      have hlt' : b + t - 2 < auxN := by omega
      simp only [σ, hne0, hne1, hlt', ↓reduceIte, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hmk : ∀ {r : ℕ} (P : Finset (Fin r)) (val : Fin r → Bool) (b : ℕ) (hb : 2 ≤ b)
        (hb_lt : b - 2 + r ≤ auxN),
        (mkPins P val b).all (Constraint.eval (withPinsSem (pairSem R₁ R₂)) σ) = true ↔
        ∀ k ∈ P, τ ⟨b - 2 + k.val, by omega⟩ = val k := by
      intro r P val b hb hb_lt
      simp only [mkPins, List.all_map, List.all_eq_true, Finset.mem_toList]
      refine forall₂_congr fun k _ => ?_
      have hσk := hσ_off b k.val hb (by omega)
      cases hv : val k <;> simp [Constraint.eval, hv, hσk, hpin0, hpin1]
    have hc1 : c1.eval (withPinsSem (pairSem R₁ R₂)) σ = true ↔
        (fun k : Fin r₁ => if k = i₀ then z else if k = i₁ then τ ⟨0, by omega⟩
          else τ ⟨3 + k.val, by omega⟩) ∈ R₁ := by
      simp only [c1, Constraint.eval, withPinsSem_base, pairSem_false, List.map_ofFn,
        singleSem_ofFn, decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R₁) ?_)
      funext k; simp only [Function.comp_apply]
      by_cases h1 : k = i₀
      · simp [col1, σ, h1]
      · by_cases h2 : k = i₁
        · rw [h2]; simp [col1, hne₁.symm, hσ2]
        · simp only [col1, h1, h2, ↓reduceIte]
          exact hσ_off base1 k.val (by omega) (by omega)
    have hc2 : c2.eval (withPinsSem (pairSem R₁ R₂)) σ = true ↔
        (fun k : Fin r₂ => if k = j₀ then τ ⟨0, by omega⟩ else if k = j₁ then τ ⟨1, by omega⟩
          else τ ⟨3 + r₁ + k.val, by omega⟩) ∈ R₂ := by
      simp only [c2, Constraint.eval, withPinsSem_base, pairSem_true, List.map_ofFn,
        singleSem_ofFn, decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R₂) ?_)
      funext k; simp only [Function.comp_apply]
      by_cases h1 : k = j₀
      · simp [col2, h1, hσ2]
      · by_cases h2 : k = j₁
        · rw [h2]; simp [col2, hne₂.symm, hσ3]
        · simp only [col2, h1, h2, ↓reduceIte]
          have h := hσ_off base2 k.val (by omega) (by omega)
          have hsub : base2 - 2 + k.val = 3 + r₁ + k.val := by omega
          simpa only [hsub] using h
    have hc3 : c3.eval (withPinsSem (pairSem R₁ R₂)) σ = true ↔
        (fun k : Fin r₁ => if k = i₀ then τ ⟨2, by omega⟩ else if k = i₁ then τ ⟨1, by omega⟩
          else τ ⟨3 + r₁ + r₂ + k.val, by omega⟩) ∈ R₁ := by
      simp only [c3, Constraint.eval, withPinsSem_base, pairSem_false, List.map_ofFn,
        singleSem_ofFn, decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R₁) ?_)
      funext k; simp only [Function.comp_apply]
      by_cases h1 : k = i₀
      · simp [col3, h1, hσ4]
      · by_cases h2 : k = i₁
        · rw [h2]; simp [col3, hne₁.symm, hσ3]
        · simp only [col3, h1, h2, ↓reduceIte]
          have h := hσ_off base3 k.val (by omega) (by omega)
          have hsub : base3 - 2 + k.val = 3 + r₁ + r₂ + k.val := by omega
          simpa only [hsub] using h
    have hc4 : c4.eval (withPinsSem (pairSem R₁ R₂)) σ = true ↔
        (fun k : Fin r₂ => if k = j₀ then x else if k = j₁ then τ ⟨2, by omega⟩
          else τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩) ∈ R₂ := by
      simp only [c4, Constraint.eval, withPinsSem_base, pairSem_true, List.map_ofFn,
        singleSem_ofFn, decide_eq_true_eq]
      refine Eq.to_iff (congrArg (· ∈ R₂) ?_)
      funext k; simp only [Function.comp_apply]
      by_cases h1 : k = j₀
      · simp [col4, σ, h1]
      · by_cases h2 : k = j₁
        · rw [h2]; simp [col4, hne₂.symm, hσ4]
        · simp only [col4, h1, h2, ↓reduceIte]
          have h := hσ_off base4 k.val (by omega) (by omega)
          have hsub : base4 - 2 + k.val = 3 + 2 * r₁ + r₂ + k.val := by omega
          simpa only [hsub] using h
    change (F.all (Constraint.eval (withPinsSem (pairSem R₁ R₂)) σ) = true) ↔ _
    simp only [F, List.all_cons, List.all_append, Bool.and_eq_true]
    rw [hc1, hc2, hc3, hc4,
      hmk P₁ val₁ base1 (by omega) (by omega),
      hmk P₂ val₂ base2 (by omega) (by omega),
      hmk P₁ val₁ base3 (by omega) (by omega),
      hmk P₂ val₂ base4 (by omega) (by omega)]
    have hb1 : base1 - 2 = 3 := rfl
    have hb2 : base2 - 2 = 3 + r₁ := by omega
    have hb3 : base3 - 2 = 3 + r₁ + r₂ := by omega
    have hb4 : base4 - 2 = 3 + 2 * r₁ + r₂ := by omega
    simp only [hb1, hb2, hb3, hb4]
    exact ⟨fun ⟨h1, h2, h3, h4, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩⟩⟩
  have hforced : ∀ (x z : Bool) (τ : Fin auxN → Bool),
      F.eval (withPinsSem (pairSem R₁ R₂))
        (fun v => if v = 0 then x else if v = 1 then z
          else if h : v - 2 < auxN then τ ⟨v - 2, h⟩ else false) = true →
      (z = false → τ ⟨0, by omega⟩ = true ∧ τ ⟨1, by omega⟩ = false ∧
        τ ⟨2, by omega⟩ = true ∧ x = false) ∧
      (x = true → τ ⟨2, by omega⟩ = false ∧ τ ⟨1, by omega⟩ = true ∧
        τ ⟨0, by omega⟩ = false ∧ z = true) := by
    intro x z τ hsat
    obtain ⟨hb1, hb2, hb3, hb4, hp1, hp2, hp3, hp4⟩ := (heval_iff x z τ).mp hsat
    have hp1' : ∀ k ∈ P₁,
        (if k = i₀ then z else if k = i₁ then τ ⟨0, by omega⟩
          else τ ⟨3 + k.val, by omega⟩) = val₁ k := fun k hk => by
      simp [show k ≠ i₀ from fun h => hP10 (h ▸ hk),
        show k ≠ i₁ from fun h => hP11 (h ▸ hk), hp1 k hk]
    have hp2' : ∀ k ∈ P₂,
        (if k = j₀ then τ ⟨0, by omega⟩ else if k = j₁ then τ ⟨1, by omega⟩
          else τ ⟨3 + r₁ + k.val, by omega⟩) = val₂ k := fun k hk => by
      simp [show k ≠ j₀ from fun h => hP20 (h ▸ hk),
        show k ≠ j₁ from fun h => hP21 (h ▸ hk), hp2 k hk]
    have hp3' : ∀ k ∈ P₁,
        (if k = i₀ then τ ⟨2, by omega⟩ else if k = i₁ then τ ⟨1, by omega⟩
          else τ ⟨3 + r₁ + r₂ + k.val, by omega⟩) = val₁ k := fun k hk => by
      simp [show k ≠ i₀ from fun h => hP10 (h ▸ hk),
        show k ≠ i₁ from fun h => hP11 (h ▸ hk), hp3 k hk]
    have hp4' : ∀ k ∈ P₂,
        (if k = j₀ then x else if k = j₁ then τ ⟨2, by omega⟩
          else τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩) = val₂ k := fun k hk => by
      simp [show k ≠ j₀ from fun h => hP20 (h ▸ hk),
        show k ≠ j₁ from fun h => hP21 (h ▸ hk), hp4 k hk]
    constructor
    · intro hz
      have hy1 : τ ⟨0, by omega⟩ = true := by
        by_contra h
        exact hOR_no00 _ hb1 hp1'
          ⟨by simp only [↓reduceIte]; exact hz,
           by simp only [hne₁.symm, ↓reduceIte]; exact Bool.eq_false_iff.mpr h⟩
      have hy2 : τ ⟨1, by omega⟩ = false := by
        by_contra h
        exact hNAND_no11 _ hb2 hp2'
          ⟨by simp only [↓reduceIte]; exact hy1,
           by simp only [hne₂.symm, ↓reduceIte]; exact Bool.eq_true_of_not_eq_false h⟩
      have hy3 : τ ⟨2, by omega⟩ = true := by
        by_contra h
        exact hOR_no00 _ hb3 hp3'
          ⟨by simp only [↓reduceIte]; exact Bool.eq_false_iff.mpr h,
           by simp only [hne₁.symm, ↓reduceIte]; exact hy2⟩
      have hx : x = false := by
        by_contra h
        exact hNAND_no11 _ hb4 hp4'
          ⟨by simp only [↓reduceIte]; exact Bool.eq_true_of_not_eq_false h,
           by simp only [hne₂.symm, ↓reduceIte]; exact hy3⟩
      exact ⟨hy1, hy2, hy3, hx⟩
    · intro hx
      have hy3 : τ ⟨2, by omega⟩ = false := by
        by_contra h
        exact hNAND_no11 _ hb4 hp4'
          ⟨by simp only [↓reduceIte]; exact hx,
           by simp only [hne₂.symm, ↓reduceIte]; exact Bool.eq_true_of_not_eq_false h⟩
      have hy2 : τ ⟨1, by omega⟩ = true := by
        by_contra h
        exact hOR_no00 _ hb3 hp3'
          ⟨by simp only [↓reduceIte]; exact hy3,
           by simp only [hne₁.symm, ↓reduceIte]; exact Bool.eq_false_iff.mpr h⟩
      have hy1 : τ ⟨0, by omega⟩ = false := by
        by_contra h
        exact hNAND_no11 _ hb2 hp2'
          ⟨by simp only [↓reduceIte]; exact Bool.eq_true_of_not_eq_false h,
           by simp only [hne₂.symm, ↓reduceIte]; exact hy2⟩
      have hz : z = true := by
        by_contra h
        exact hOR_no00 _ hb1 hp1'
          ⟨by simp only [↓reduceIte]; exact Bool.eq_false_iff.mpr h,
           by simp only [hne₁.symm, ↓reduceIte]; exact hy1⟩
      exact ⟨hy3, hy2, hy1, hz⟩
  have hcard_cc : ∀ (c : Bool) (S1 S3 : Finset (Fin r₁ → Bool)) (S2 S4 : Finset (Fin r₂ → Bool)),
      S1 = (R₁.filter fun b => b i₀ = c ∧ b i₁ = !c ∧ ∀ k ∈ P₁, b k = val₁ k) →
      S2 = (R₂.filter fun b => b j₀ = !c ∧ b j₁ = c ∧ ∀ k ∈ P₂, b k = val₂ k) →
      S3 = (R₁.filter fun b => b i₀ = !c ∧ b i₁ = c ∧ ∀ k ∈ P₁, b k = val₁ k) →
      S4 = (R₂.filter fun b => b j₀ = c ∧ b j₁ = !c ∧ ∀ k ∈ P₂, b k = val₂ k) →
      (Finset.univ.filter fun τ : Fin auxN → Bool =>
        F.eval (withPinsSem (pairSem R₁ R₂))
          (fun v => if v = 0 then c else if v = 1 then c
            else if h : v - 2 < auxN then τ ⟨v - 2, h⟩ else false) = true).card =
      256 * (S1.card * S2.card * S3.card * S4.card) := by
    intro c S1 S3 S2 S4 hS1 hS2 hS3 hS4
    subst hS1 hS2 hS3 hS4
    let Dum := ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool))
    have hDum : (Finset.univ : Finset Dum).card = 256 := by
      simp [Dum, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have hbij :
        (Finset.univ.filter fun τ : Fin auxN → Bool =>
          F.eval (withPinsSem (pairSem R₁ R₂))
            (fun v => if v = 0 then c else if v = 1 then c
              else if h : v - 2 < auxN then τ ⟨v - 2, h⟩ else false) = true).card =
        ((Finset.univ : Finset Dum) ×ˢ
          (((R₁.filter fun b => b i₀ = c ∧ b i₁ = !c ∧ ∀ k ∈ P₁, b k = val₁ k) ×ˢ
            (R₂.filter fun b => b j₀ = !c ∧ b j₁ = c ∧ ∀ k ∈ P₂, b k = val₂ k)) ×ˢ
           ((R₁.filter fun b => b i₀ = !c ∧ b i₁ = c ∧ ∀ k ∈ P₁, b k = val₁ k) ×ˢ
            (R₂.filter fun b => b j₀ = c ∧ b j₁ = !c ∧ ∀ k ∈ P₂, b k = val₂ k)))).card := by
      refine Finset.card_bij
        (fun τ _ =>
          ((((τ ⟨3 + i₀.val, by omega⟩, τ ⟨3 + i₁.val, by omega⟩),
             (τ ⟨3 + r₁ + j₀.val, by omega⟩, τ ⟨3 + r₁ + j₁.val, by omega⟩)),
            ((τ ⟨3 + r₁ + r₂ + i₀.val, by omega⟩, τ ⟨3 + r₁ + r₂ + i₁.val, by omega⟩),
             (τ ⟨3 + 2 * r₁ + r₂ + j₀.val, by omega⟩, τ ⟨3 + 2 * r₁ + r₂ + j₁.val, by omega⟩))),
           (((fun k => if k = i₀ then c else if k = i₁ then !c else τ ⟨3 + k.val, by omega⟩),
             (fun k =>
               if k = j₀ then !c else if k = j₁ then c else τ ⟨3 + r₁ + k.val, by omega⟩)),
            ((fun k =>
               if k = i₀ then !c else if k = i₁ then c else τ ⟨3 + r₁ + r₂ + k.val, by omega⟩),
             (fun k =>
               if k = j₀ then c else if k = j₁ then !c
               else τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩)))))
        (fun τ hτ => ?_) (fun τ₁ hτ₁ τ₂ hτ₂ heq => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        have hf := hforced c c τ hτ
        have hy : τ ⟨0, by omega⟩ = !c ∧ τ ⟨1, by omega⟩ = c ∧ τ ⟨2, by omega⟩ = !c := by
          cases c
          · exact ⟨(hf.1 rfl).1, (hf.1 rfl).2.1, (hf.1 rfl).2.2.1⟩
          · exact ⟨(hf.2 rfl).2.2.1, (hf.2 rfl).2.1, (hf.2 rfl).1⟩
        obtain ⟨hb1, hb2, hb3, hb4, hp1, hp2, hp3, hp4⟩ := (heval_iff c c τ).mp hτ
        rw [hy.1] at hb1 hb2
        rw [hy.2.1] at hb2 hb3
        rw [hy.2.2] at hb3 hb4
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
        refine ⟨⟨⟨hb1, by simp, by simp [hne₁.symm], fun k hk => by
              simp [show k ≠ i₀ from fun h => hP10 (h ▸ hk),
                show k ≠ i₁ from fun h => hP11 (h ▸ hk), hp1 k hk]⟩,
            ⟨hb2, by simp, by simp [hne₂.symm], fun k hk => by
              simp [show k ≠ j₀ from fun h => hP20 (h ▸ hk),
                show k ≠ j₁ from fun h => hP21 (h ▸ hk), hp2 k hk]⟩⟩,
          ⟨⟨hb3, by simp, by simp [hne₁.symm], fun k hk => by
              simp [show k ≠ i₀ from fun h => hP10 (h ▸ hk),
                show k ≠ i₁ from fun h => hP11 (h ▸ hk), hp3 k hk]⟩,
            ⟨hb4, by simp, by simp [hne₂.symm], fun k hk => by
              simp [show k ≠ j₀ from fun h => hP20 (h ▸ hk),
                show k ≠ j₁ from fun h => hP21 (h ▸ hk), hp4 k hk]⟩⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
        have hy1 : τ₁ ⟨0, by omega⟩ = !c ∧ τ₁ ⟨1, by omega⟩ = c ∧ τ₁ ⟨2, by omega⟩ = !c := by
          have hf := hforced c c τ₁ hτ₁
          cases c
          · exact ⟨(hf.1 rfl).1, (hf.1 rfl).2.1, (hf.1 rfl).2.2.1⟩
          · exact ⟨(hf.2 rfl).2.2.1, (hf.2 rfl).2.1, (hf.2 rfl).1⟩
        have hy2 : τ₂ ⟨0, by omega⟩ = !c ∧ τ₂ ⟨1, by omega⟩ = c ∧ τ₂ ⟨2, by omega⟩ = !c := by
          have hf := hforced c c τ₂ hτ₂
          cases c
          · exact ⟨(hf.1 rfl).1, (hf.1 rfl).2.1, (hf.1 rfl).2.2.1⟩
          · exact ⟨(hf.2 rfl).2.2.1, (hf.2 rfl).2.1, (hf.2 rfl).1⟩
        obtain ⟨hdum, hfun⟩ := Prod.mk.inj heq
        obtain ⟨hL, hR⟩ := Prod.mk.inj hdum
        obtain ⟨hL1, hL2⟩ := Prod.mk.inj hL
        obtain ⟨hR1, hR2⟩ := Prod.mk.inj hR
        obtain ⟨d10, d11⟩ := Prod.mk.inj hL1
        obtain ⟨d20, d21⟩ := Prod.mk.inj hL2
        obtain ⟨d30, d31⟩ := Prod.mk.inj hR1
        obtain ⟨d40, d41⟩ := Prod.mk.inj hR2
        obtain ⟨hfL, hfR⟩ := Prod.mk.inj hfun
        obtain ⟨f1, f2⟩ := Prod.mk.inj hfL
        obtain ⟨f3, f4⟩ := Prod.mk.inj hfR
        funext ⟨t, ht⟩
        rcases t with _ | _ | _ | t'
        · exact hy1.1.trans hy2.1.symm
        · exact hy1.2.1.trans hy2.2.1.symm
        · exact hy1.2.2.trans hy2.2.2.symm
        · by_cases h1 : t' < r₁
          · have hteq : (⟨t' + 3, ht⟩ : Fin auxN) = ⟨3 + t', by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hteq]
            by_cases hk0 : (⟨t', h1⟩ : Fin r₁) = i₀
            · have he : (⟨3 + t', by omega⟩ : Fin auxN) = ⟨3 + i₀.val, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hk0; dsimp only at this ⊢; omega)
              rw [he]; exact d10
            · by_cases hk1 : (⟨t', h1⟩ : Fin r₁) = i₁
              · have he : (⟨3 + t', by omega⟩ : Fin auxN) = ⟨3 + i₁.val, by omega⟩ :=
                  Fin.ext (by have := congrArg Fin.val hk1; dsimp only at this ⊢; omega)
                rw [he]; exact d11
              · have := congrFun f1 ⟨t', h1⟩; simpa [hk0, hk1] using this
          · by_cases h2 : t' < r₁ + r₂
            · have hteq : (⟨t' + 3, ht⟩ : Fin auxN) = ⟨3 + r₁ + (t' - r₁), by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hteq]
              by_cases hk0 : (⟨t' - r₁, by omega⟩ : Fin r₂) = j₀
              · have he : (⟨3 + r₁ + (t' - r₁), by omega⟩ : Fin auxN) =
                    ⟨3 + r₁ + j₀.val, by omega⟩ :=
                  Fin.ext (by have := congrArg Fin.val hk0; dsimp only at this ⊢; omega)
                rw [he]; exact d20
              · by_cases hk1 : (⟨t' - r₁, by omega⟩ : Fin r₂) = j₁
                · have he : (⟨3 + r₁ + (t' - r₁), by omega⟩ : Fin auxN) =
                      ⟨3 + r₁ + j₁.val, by omega⟩ :=
                    Fin.ext (by have := congrArg Fin.val hk1; dsimp only at this ⊢; omega)
                  rw [he]; exact d21
                · have := congrFun f2 ⟨t' - r₁, by omega⟩; simpa [hk0, hk1] using this
            · by_cases h3 : t' < 2 * r₁ + r₂
              · have hteq : (⟨t' + 3, ht⟩ : Fin auxN) =
                    ⟨3 + r₁ + r₂ + (t' - r₁ - r₂), by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hteq]
                by_cases hk0 : (⟨t' - r₁ - r₂, by omega⟩ : Fin r₁) = i₀
                · have he : (⟨3 + r₁ + r₂ + (t' - r₁ - r₂), by omega⟩ : Fin auxN) =
                      ⟨3 + r₁ + r₂ + i₀.val, by omega⟩ :=
                    Fin.ext (by have := congrArg Fin.val hk0; dsimp only at this ⊢; omega)
                  rw [he]; exact d30
                · by_cases hk1 : (⟨t' - r₁ - r₂, by omega⟩ : Fin r₁) = i₁
                  · have he : (⟨3 + r₁ + r₂ + (t' - r₁ - r₂), by omega⟩ : Fin auxN) =
                        ⟨3 + r₁ + r₂ + i₁.val, by omega⟩ :=
                      Fin.ext (by have := congrArg Fin.val hk1; dsimp only at this ⊢; omega)
                    rw [he]; exact d31
                  · have := congrFun f3 ⟨t' - r₁ - r₂, by omega⟩; simpa [hk0, hk1] using this
              · have hteq : (⟨t' + 3, ht⟩ : Fin auxN) =
                    ⟨3 + 2 * r₁ + r₂ + (t' - 2 * r₁ - r₂), by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hteq]
                by_cases hk0 : (⟨t' - 2 * r₁ - r₂, by omega⟩ : Fin r₂) = j₀
                · have he : (⟨3 + 2 * r₁ + r₂ + (t' - 2 * r₁ - r₂), by omega⟩ : Fin auxN) =
                      ⟨3 + 2 * r₁ + r₂ + j₀.val, by omega⟩ :=
                    Fin.ext (by have := congrArg Fin.val hk0; dsimp only at this ⊢; omega)
                  rw [he]; exact d40
                · by_cases hk1 : (⟨t' - 2 * r₁ - r₂, by omega⟩ : Fin r₂) = j₁
                  · have he : (⟨3 + 2 * r₁ + r₂ + (t' - 2 * r₁ - r₂), by omega⟩ : Fin auxN) =
                        ⟨3 + 2 * r₁ + r₂ + j₁.val, by omega⟩ :=
                      Fin.ext (by have := congrArg Fin.val hk1; dsimp only at this ⊢; omega)
                    rw [he]; exact d41
                  · have := congrFun f4 ⟨t' - 2 * r₁ - r₂, by omega⟩; simpa [hk0, hk1] using this
      · obtain ⟨⟨⟨⟨d10, d11⟩, ⟨d20, d21⟩⟩, ⟨⟨d30, d31⟩, ⟨d40, d41⟩⟩⟩, ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩⟩ := p
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        obtain ⟨⟨⟨hb1R, hb10, hb11, hb1P⟩, ⟨hb2R, hb20, hb21, hb2P⟩⟩,
                ⟨⟨hb3R, hb30, hb31, hb3P⟩, ⟨hb4R, hb40, hb41, hb4P⟩⟩⟩ := hp
        let τ : Fin auxN → Bool := fun x =>
          if x.val = 0 then !c
          else if x.val = 1 then c
          else if x.val = 2 then !c
          else if h1 : x.val - 3 < r₁ then
            let k : Fin r₁ := ⟨x.val - 3, h1⟩
            if k = i₀ then d10 else if k = i₁ then d11 else b1 k
          else if h2 : x.val - 3 < r₁ + r₂ then
            let k : Fin r₂ := ⟨x.val - 3 - r₁, by omega⟩
            if k = j₀ then d20 else if k = j₁ then d21 else b2 k
          else if h3 : x.val - 3 < 2 * r₁ + r₂ then
            let k : Fin r₁ := ⟨x.val - 3 - r₁ - r₂, by omega⟩
            if k = i₀ then d30 else if k = i₁ then d31 else b3 k
          else
            let k : Fin r₂ := ⟨x.val - 3 - 2 * r₁ - r₂, by omega⟩
            if k = j₀ then d40 else if k = j₁ then d41 else b4 k
        have hτ_b1 : ∀ k : Fin r₁, τ ⟨3 + k.val, by omega⟩ =
            if k = i₀ then d10 else if k = i₁ then d11 else b1 k := fun k => by
          dsimp only [τ]
          have h0 : 3 + k.val ≠ 0 := by omega
          have h1 : 3 + k.val ≠ 1 := by omega
          have h2 : 3 + k.val ≠ 2 := by omega
          have h3 : 3 + k.val - 3 < r₁ := by omega
          have hs : (⟨3 + k.val - 3, h3⟩ : Fin r₁) = k := Fin.ext (by dsimp only; omega)
          simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte, hs]
        have hτ_b2 : ∀ k : Fin r₂, τ ⟨3 + r₁ + k.val, by omega⟩ =
            if k = j₀ then d20 else if k = j₁ then d21 else b2 k := fun k => by
          dsimp only [τ]
          have h0 : 3 + r₁ + k.val ≠ 0 := by omega
          have h1 : 3 + r₁ + k.val ≠ 1 := by omega
          have h2 : 3 + r₁ + k.val ≠ 2 := by omega
          have h3 : ¬ (3 + r₁ + k.val - 3 < r₁) := by omega
          have h4 : 3 + r₁ + k.val - 3 < r₁ + r₂ := by omega
          have hs : (⟨3 + r₁ + k.val - 3 - r₁, by omega⟩ : Fin r₂) = k :=
            Fin.ext (by dsimp only; omega)
          simp only [h0, h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, hs]
        have hτ_b3 : ∀ k : Fin r₁, τ ⟨3 + r₁ + r₂ + k.val, by omega⟩ =
            if k = i₀ then d30 else if k = i₁ then d31 else b3 k := fun k => by
          dsimp only [τ]
          have h0 : 3 + r₁ + r₂ + k.val ≠ 0 := by omega
          have h1 : 3 + r₁ + r₂ + k.val ≠ 1 := by omega
          have h2 : 3 + r₁ + r₂ + k.val ≠ 2 := by omega
          have h3 : ¬ (3 + r₁ + r₂ + k.val - 3 < r₁) := by omega
          have h4 : ¬ (3 + r₁ + r₂ + k.val - 3 < r₁ + r₂) := by omega
          have h5 : 3 + r₁ + r₂ + k.val - 3 < 2 * r₁ + r₂ := by omega
          have hs : (⟨3 + r₁ + r₂ + k.val - 3 - r₁ - r₂, by omega⟩ : Fin r₁) = k :=
            Fin.ext (by dsimp only; omega)
          simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte, hs]
        have hτ_b4 : ∀ k : Fin r₂, τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩ =
            if k = j₀ then d40 else if k = j₁ then d41 else b4 k := fun k => by
          dsimp only [τ]
          have h0 : 3 + 2 * r₁ + r₂ + k.val ≠ 0 := by omega
          have h1 : 3 + 2 * r₁ + r₂ + k.val ≠ 1 := by omega
          have h2 : 3 + 2 * r₁ + r₂ + k.val ≠ 2 := by omega
          have h3 : ¬ (3 + 2 * r₁ + r₂ + k.val - 3 < r₁) := by omega
          have h4 : ¬ (3 + 2 * r₁ + r₂ + k.val - 3 < r₁ + r₂) := by omega
          have h5 : ¬ (3 + 2 * r₁ + r₂ + k.val - 3 < 2 * r₁ + r₂) := by omega
          have hs : (⟨3 + 2 * r₁ + r₂ + k.val - 3 - 2 * r₁ - r₂, by omega⟩ : Fin r₂) = k :=
            Fin.ext (by dsimp only; omega)
          simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte, hs]
        have hb1_eq : (fun k : Fin r₁ => if k = i₀ then c else if k = i₁ then !c
            else τ ⟨3 + k.val, by omega⟩) = b1 := by
          funext k; rw [hτ_b1]; by_cases h0 : k = i₀
          · rw [h0]; simp only [↓reduceIte, hb10]
          · by_cases h1 : k = i₁
            · rw [h1]; simp only [hne₁.symm, ↓reduceIte, hb11]
            · simp only [h0, h1, ↓reduceIte]
        have hb2_eq : (fun k : Fin r₂ => if k = j₀ then !c else if k = j₁ then c
            else τ ⟨3 + r₁ + k.val, by omega⟩) = b2 := by
          funext k; rw [hτ_b2]; by_cases h0 : k = j₀
          · rw [h0]; simp only [↓reduceIte, hb20]
          · by_cases h1 : k = j₁
            · rw [h1]; simp only [hne₂.symm, ↓reduceIte, hb21]
            · simp only [h0, h1, ↓reduceIte]
        have hb3_eq : (fun k : Fin r₁ => if k = i₀ then !c else if k = i₁ then c
            else τ ⟨3 + r₁ + r₂ + k.val, by omega⟩) = b3 := by
          funext k; rw [hτ_b3]; by_cases h0 : k = i₀
          · rw [h0]; simp only [↓reduceIte, hb30]
          · by_cases h1 : k = i₁
            · rw [h1]; simp only [hne₁.symm, ↓reduceIte, hb31]
            · simp only [h0, h1, ↓reduceIte]
        have hb4_eq : (fun k : Fin r₂ => if k = j₀ then c else if k = j₁ then !c
            else τ ⟨3 + 2 * r₁ + r₂ + k.val, by omega⟩) = b4 := by
          funext k; rw [hτ_b4]; by_cases h0 : k = j₀
          · rw [h0]; simp only [↓reduceIte, hb40]
          · by_cases h1 : k = j₁
            · rw [h1]; simp only [hne₂.symm, ↓reduceIte, hb41]
            · simp only [h0, h1, ↓reduceIte]
        refine ⟨τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_iff]
          have h0 : τ ⟨0, by omega⟩ = !c := rfl
          have h1 : τ ⟨1, by omega⟩ = c := rfl
          have h2 : τ ⟨2, by omega⟩ = !c := rfl
          rw [h0, h1, h2, hb1_eq, hb2_eq, hb3_eq, hb4_eq]
          refine ⟨hb1R, hb2R, hb3R, hb4R, fun k hk => ?_, fun k hk => ?_,
            fun k hk => ?_, fun k hk => ?_⟩
          · rw [hτ_b1]; simp only [show k ≠ i₀ from fun h => hP10 (h ▸ hk),
              show k ≠ i₁ from fun h => hP11 (h ▸ hk), ↓reduceIte, hb1P k hk]
          · rw [hτ_b2]; simp only [show k ≠ j₀ from fun h => hP20 (h ▸ hk),
              show k ≠ j₁ from fun h => hP21 (h ▸ hk), ↓reduceIte, hb2P k hk]
          · rw [hτ_b3]; simp only [show k ≠ i₀ from fun h => hP10 (h ▸ hk),
              show k ≠ i₁ from fun h => hP11 (h ▸ hk), ↓reduceIte, hb3P k hk]
          · rw [hτ_b4]; simp only [show k ≠ j₀ from fun h => hP20 (h ▸ hk),
              show k ≠ j₁ from fun h => hP21 (h ▸ hk), ↓reduceIte, hb4P k hk]
        · refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
            (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
            (Prod.ext (Prod.ext hb1_eq hb2_eq) (Prod.ext hb3_eq hb4_eq))
          · simp only [hτ_b1, ↓reduceIte]
          · simp only [hτ_b1, hne₁.symm, ↓reduceIte]
          · simp only [hτ_b2, ↓reduceIte]
          · simp only [hτ_b2, hne₂.symm, ↓reduceIte]
          · simp only [hτ_b3, ↓reduceIte]
          · simp only [hτ_b3, hne₁.symm, ↓reduceIte]
          · simp only [hτ_b4, ↓reduceIte]
          · simp only [hτ_b4, hne₂.symm, ↓reduceIte]
    rw [hbij, Finset.card_product, hDum, Finset.card_product, Finset.card_product,
      Finset.card_product]
    simp only [mul_assoc]
  have hcol1_inj : Function.Injective col1 := inj_two_ports (by omega) (by omega) (by omega)
  have hcol2_inj : Function.Injective col2 := inj_two_ports (by omega) (by omega) (by omega)
  have hcol3_inj : Function.Injective col3 := inj_two_ports (by omega) (by omega) (by omega)
  have hcol4_inj : Function.Injective col4 := inj_two_ports (by omega) (by omega) (by omega)
  have hF_vars : F.vars =
      List.ofFn col1 ++ List.ofFn col2 ++ List.ofFn col3 ++ List.ofFn col4 ++
      (P₁.toList.map fun k => base1 + k.val) ++ (P₂.toList.map fun k => base2 + k.val) ++
      (P₁.toList.map fun k => base3 + k.val) ++ (P₂.toList.map fun k => base4 + k.val) := by
    simp [F, CSP.vars, c1, c2, c3, c4, mkPins, List.flatMap_append, List.flatMap_map,
      flatMap_singleton_eq_map', List.append_assoc]
  have hzero_map : ∀ {r : ℕ} (P : Finset (Fin r)) (b v : ℕ),
      (v < b ∨ b + r ≤ v) → (P.toList.map fun k => b + k.val).count v = 0 := by
    intro r P b v h; refine List.count_eq_zero.mpr ?_
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]; intro k _; omega
  have hle1_map : ∀ {r : ℕ} (P : Finset (Fin r)) (b v : ℕ),
      (P.toList.map fun k => b + k.val).count v ≤ 1 := by
    intro r P b v
    exact List.nodup_iff_count_le_one.mp
      ((Finset.nodup_toList P).map (f := fun k : Fin r => b + k.val)
        fun x y h => Fin.ext (by dsimp only at h; omega)) v
  have hmult_pos : 1 ≤ 256 * (A01.card * B10.card * A10.card * B01.card) := by
    have : 1 ≤ A01.card * B10.card := Nat.mul_pos hA01_pos hB10_pos
    have : 1 ≤ A10.card * B01.card := Nat.mul_pos hA10_pos hB01_pos
    nlinarith
  refine ⟨⟨auxN, F, 256 * (A01.card * B10.card * A10.card * B01.card), hmult_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp only [F, List.mem_cons, List.mem_append, mkPins, List.mem_map, Finset.mem_toList] at hc
    rcases hc with rfl | rfl | rfl | rfl |
      (((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩)
    · simp [c1]
    · simp [c2]
    · simp [c3]
    · simp [c4]
    · cases val₁ k <;> simp
    · cases val₂ k <;> simp
    · cases val₁ k <;> simp
    · cases val₂ k <;> simp
  · intro v hv
    rw [hF_vars] at hv
    simp only [List.mem_append, List.mem_ofFn, List.mem_map, Finset.mem_toList] at hv
    rcases hv with ((((((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) |
      ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
    · dsimp only [col1, base1, auxN]; split_ifs <;> omega
    · dsimp only [col2, base2, auxN]; split_ifs <;> omega
    · dsimp only [col3, base3, auxN]; split_ifs <;> omega
    · dsimp only [col4, base4, auxN]; split_ifs <;> omega
    · dsimp only [base1, auxN]; omega
    · dsimp only [base2, auxN]; omega
    · dsimp only [base3, auxN]; omega
    · dsimp only [base4, auxN]; omega
  · rw [hF_vars]; simp only [List.count_append]
    have h4 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol4_inj) 0
    have h1 : (List.ofFn col1).count 0 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      dsimp only [col1, base1] at hk; split_ifs at hk; omega)
    have h2 : (List.ofFn col2).count 0 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      dsimp only [col2, base2] at hk; split_ifs at hk; omega)
    have h3 : (List.ofFn col3).count 0 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      dsimp only [col3, base3] at hk; split_ifs at hk; omega)
    have hp1 := hzero_map P₁ base1 0 (Or.inl (by omega))
    have hp2 := hzero_map P₂ base2 0 (Or.inl (by omega))
    have hp3 := hzero_map P₁ base3 0 (Or.inl (by omega))
    have hp4 := hzero_map P₂ base4 0 (Or.inl (by omega))
    omega
  · rw [hF_vars]; simp only [List.count_append]
    have h1 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol1_inj) 1
    have h2 : (List.ofFn col2).count 1 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      dsimp only [col2, base2] at hk; split_ifs at hk <;> omega)
    have h3 : (List.ofFn col3).count 1 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      dsimp only [col3, base3] at hk; split_ifs at hk <;> omega)
    have h4 : (List.ofFn col4).count 1 = 0 := List.count_eq_zero.mpr (by
      intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      dsimp only [col4, base4] at hk; split_ifs at hk <;> omega)
    have hp1 := hzero_map P₁ base1 1 (Or.inl (by omega))
    have hp2 := hzero_map P₂ base2 1 (Or.inl (by omega))
    have hp3 := hzero_map P₁ base3 1 (Or.inl (by omega))
    have hp4 := hzero_map P₂ base4 1 (Or.inl (by omega))
    omega
  · intro v hv
    rw [hF_vars]; simp only [List.count_append]
    have h1 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol1_inj) v
    have h2 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol2_inj) v
    have h3 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol3_inj) v
    have h4 := List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hcol4_inj) v
    have hp1 := hle1_map P₁ base1 v
    have hp2 := hle1_map P₂ base2 v
    have hp3 := hle1_map P₁ base3 v
    have hp4 := hle1_map P₂ base4 v
    by_cases hv2 : v = 2
    · subst hv2
      have z3 : (List.ofFn col3).count 2 = 0 := List.count_eq_zero.mpr (by
        intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
        dsimp only [col3, base3] at hk; split_ifs at hk <;> omega)
      have z4 : (List.ofFn col4).count 2 = 0 := List.count_eq_zero.mpr (by
        intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
        dsimp only [col4, base4] at hk; split_ifs at hk <;> omega)
      have zp1 := hzero_map P₁ base1 2 (Or.inl (by omega))
      have zp2 := hzero_map P₂ base2 2 (Or.inl (by omega))
      have zp3 := hzero_map P₁ base3 2 (Or.inl (by omega))
      have zp4 := hzero_map P₂ base4 2 (Or.inl (by omega))
      omega
    · by_cases hv3 : v = 3
      · subst hv3
        have z1 : (List.ofFn col1).count 3 = 0 := List.count_eq_zero.mpr (by
          intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
          dsimp only [col1, base1] at hk; split_ifs at hk <;> omega)
        have z4 : (List.ofFn col4).count 3 = 0 := List.count_eq_zero.mpr (by
          intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
          dsimp only [col4, base4] at hk; split_ifs at hk <;> omega)
        have zp1 := hzero_map P₁ base1 3 (Or.inl (by omega))
        have zp2 := hzero_map P₂ base2 3 (Or.inl (by omega))
        have zp3 := hzero_map P₁ base3 3 (Or.inl (by omega))
        have zp4 := hzero_map P₂ base4 3 (Or.inl (by omega))
        omega
      · by_cases hv4 : v = 4
        · subst hv4
          have z1 : (List.ofFn col1).count 4 = 0 := List.count_eq_zero.mpr (by
            intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
            dsimp only [col1, base1] at hk; split_ifs at hk <;> omega)
          have z2 : (List.ofFn col2).count 4 = 0 := List.count_eq_zero.mpr (by
            intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
            dsimp only [col2, base2] at hk; split_ifs at hk <;> omega)
          have zp1 := hzero_map P₁ base1 4 (Or.inl (by omega))
          have zp2 := hzero_map P₂ base2 4 (Or.inl (by omega))
          have zp3 := hzero_map P₁ base3 4 (Or.inl (by omega))
          have zp4 := hzero_map P₂ base4 4 (Or.inl (by omega))
          omega
        · by_cases hb1 : v < base2
          · have z2 : (List.ofFn col2).count v = 0 := List.count_eq_zero.mpr (by
              intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
              dsimp only [col2, base2] at hk; split_ifs at hk <;> omega)
            have z3 : (List.ofFn col3).count v = 0 := List.count_eq_zero.mpr (by
              intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
              dsimp only [col3, base3] at hk; split_ifs at hk <;> omega)
            have z4 : (List.ofFn col4).count v = 0 := List.count_eq_zero.mpr (by
              intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
              dsimp only [col4, base4] at hk; split_ifs at hk <;> omega)
            have zp2 := hzero_map P₂ base2 v (Or.inl (by omega))
            have zp3 := hzero_map P₁ base3 v (Or.inl (by omega))
            have zp4 := hzero_map P₂ base4 v (Or.inl (by omega))
            omega
          · by_cases hb2 : v < base3
            · have z1 : (List.ofFn col1).count v = 0 := List.count_eq_zero.mpr (by
                intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                dsimp only [col1, base1] at hk; split_ifs at hk <;> omega)
              have z3 : (List.ofFn col3).count v = 0 := List.count_eq_zero.mpr (by
                intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                dsimp only [col3, base3] at hk; split_ifs at hk <;> omega)
              have z4 : (List.ofFn col4).count v = 0 := List.count_eq_zero.mpr (by
                intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                dsimp only [col4, base4] at hk; split_ifs at hk <;> omega)
              have zp1 := hzero_map P₁ base1 v (Or.inr (by omega))
              have zp3 := hzero_map P₁ base3 v (Or.inl (by omega))
              have zp4 := hzero_map P₂ base4 v (Or.inl (by omega))
              omega
            · by_cases hb3 : v < base4
              · have z1 : (List.ofFn col1).count v = 0 := List.count_eq_zero.mpr (by
                  intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                  dsimp only [col1, base1] at hk; split_ifs at hk <;> omega)
                have z2 : (List.ofFn col2).count v = 0 := List.count_eq_zero.mpr (by
                  intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                  dsimp only [col2, base2] at hk; split_ifs at hk <;> omega)
                have z4 : (List.ofFn col4).count v = 0 := List.count_eq_zero.mpr (by
                  intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                  dsimp only [col4, base4] at hk; split_ifs at hk <;> omega)
                have zp1 := hzero_map P₁ base1 v (Or.inr (by omega))
                have zp2 := hzero_map P₂ base2 v (Or.inr (by omega))
                have zp4 := hzero_map P₂ base4 v (Or.inl (by omega))
                omega
              · have z1 : (List.ofFn col1).count v = 0 := List.count_eq_zero.mpr (by
                  intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                  dsimp only [col1, base1] at hk; split_ifs at hk <;> omega)
                have z2 : (List.ofFn col2).count v = 0 := List.count_eq_zero.mpr (by
                  intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                  dsimp only [col2, base2] at hk; split_ifs at hk <;> omega)
                have z3 : (List.ofFn col3).count v = 0 := List.count_eq_zero.mpr (by
                  intro hm; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
                  dsimp only [col3, base3] at hk; split_ifs at hk <;> omega)
                have zp1 := hzero_map P₁ base1 v (Or.inr (by omega))
                have zp2 := hzero_map P₂ base2 v (Or.inr (by omega))
                have zp3 := hzero_map P₁ base3 v (Or.inr (by omega))
                omega
  · exact hcard_cc false A01 A10 B10 B01 rfl rfl rfl rfl
  · have h := hcard_cc true A10 A01 B01 B10 rfl rfl rfl rfl
    rw [h]; ring
  · intro τ
    rw [Bool.eq_false_iff]
    intro hsat
    have hx := (hforced true false τ hsat).2 rfl
    exact Bool.false_ne_true hx.2.2.2

/-- **Lemma 9** (`lemma:OR-NAND-eq`, `dyer.tex:757-761`): if `R_OR ≤_ppp R` and `R_NAND ≤_ppp R'`,
then `{R, R'}` `3`-simulates equality. -/
theorem lemma_OR_NAND_eq {r₁ r₂ : ℕ} {R₁ : BoolRel r₁} {R₂ : BoolRel r₂}
    (hOR : PPPReducible rOr R₁) (hNAND : PPPReducible rNand R₂) :
    PairDSimulatesEq 3 R₁ R₂ :=
  (lemma_OR_NAND_eq_gadget hOR hNAND).some.toDSimulatesEq le_rfl

/-- Single-relation specialization of Lemma 9: if `R_OR ≤_ppp R` and `R_NAND ≤_ppp R`, then `R`
itself has a `BinaryEqGadget`. -/
theorem single_OR_NAND_eq_gadget {r : ℕ} {R : BoolRel r}
    (hOR : PPPReducible rOr R) (hNAND : PPPReducible rNand R) :
    Nonempty (BinaryEqGadget (fun _ : Unit => r) (singleSem R)) := by
  obtain ⟨G⟩ := lemma_OR_NAND_eq_gadget hOR hNAND
  exact ⟨G.mapLang (fun _ : Bool => ()) (fun b => by cases b <;> rfl)
    (fun b xs => by cases b <;> rfl)⟩

/-! ### `HasPPPEqCore`: ppp-definable equality-simulation core -/

/-- A Boolean relation `R` has a **ppp equality core** if it ppp-defines `R_=`, `R_≠`, `R_→`,
or both `R_OR` and `R_NAND`. This property is closed upwards under `PPPReducible`, self-dual under
`bwComp`, and yields an explicit `BinaryEqGadget` (and hence `RelDSimulatesEq 3 R`). -/
@[expose] def HasPPPEqCore {r : ℕ} (R : BoolRel r) : Prop :=
  PPPReducible rEq R ∨ PPPReducible rNeq R ∨ PPPReducible rImp R ∨
    (PPPReducible rOr R ∧ PPPReducible rNand R)

theorem HasPPPEqCore.trans {r r' : ℕ} {R : BoolRel r} {R' : BoolRel r'}
    (h : HasPPPEqCore R) (hR : PPPReducible R R') : HasPPPEqCore R' := by
  rcases h with hEq | hNeq | hImp | ⟨hOr, hNand⟩
  · exact Or.inl (hEq.trans hR)
  · exact Or.inr (Or.inl (hNeq.trans hR))
  · exact Or.inr (Or.inr (Or.inl (hImp.trans hR)))
  · exact Or.inr (Or.inr (Or.inr ⟨hOr.trans hR, hNand.trans hR⟩))

theorem HasPPPEqCore.bwComp {r : ℕ} {R : BoolRel r} (h : HasPPPEqCore R) :
    HasPPPEqCore (Papers.arxiv_1001_4987.bwComp R) := by
  have hbw_eq : Papers.arxiv_1001_4987.bwComp rEq = rEq := by
    ext a; simp only [mem_bwComp, mem_rEq]
    cases a 0 <;> cases a 1 <;> decide
  have hbw_neq : Papers.arxiv_1001_4987.bwComp rNeq = rNeq := by
    ext a; simp only [mem_bwComp, mem_rNeq]
    cases a 0 <;> cases a 1 <;> decide
  have hbw_imp : permuteCol (Equiv.swap (0 : Fin 2) 1)
      (Papers.arxiv_1001_4987.bwComp rImp) = rImp := by
    ext a
    simp only [mem_permuteCol, mem_bwComp, mem_rImp, Function.comp_apply, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    cases a 0 <;> cases a 1 <;> decide
  have hbw_or : Papers.arxiv_1001_4987.bwComp rOr = rNand := by
    ext a; simp only [mem_bwComp, mem_rOr, mem_rNand]
    cases a 0 <;> cases a 1 <;> decide
  have hbw_nand : Papers.arxiv_1001_4987.bwComp rNand = rOr := by
    ext a; simp only [mem_bwComp, mem_rOr, mem_rNand]
    cases a 0 <;> cases a 1 <;> decide
  rcases h with hEq | hNeq | hImp | ⟨hOr, hNand⟩
  · exact Or.inl (hbw_eq ▸ hEq.bwComp)
  · exact Or.inr (Or.inl (hbw_neq ▸ hNeq.bwComp))
  · exact Or.inr (Or.inr (Or.inl (hbw_imp ▸ PPPReducible.permute _ hImp.bwComp)))
  · exact Or.inr (Or.inr (Or.inr ⟨hbw_nand ▸ hNand.bwComp, hbw_or ▸ hOr.bwComp⟩))

theorem HasPPPEqCore.toBinaryEqGadget {r : ℕ} {R : BoolRel r} (h : HasPPPEqCore R) :
    Nonempty (BinaryEqGadget (fun _ : Unit => r) (singleSem R)) := by
  rcases h with hEq | hNeq | hImp | ⟨hOr, hNand⟩
  · exact lemma_proj_eq_gadget (Or.inl hEq)
  · exact lemma_proj_eq_gadget (Or.inr (Or.inl hNeq))
  · exact lemma_proj_eq_gadget (Or.inr (Or.inr hImp))
  · exact single_OR_NAND_eq_gadget hOr hNand

theorem HasPPPEqCore.toRelDSimulatesEq {r : ℕ} {R : BoolRel r} (h : HasPPPEqCore R)
    {d : ℕ} (hd : 3 ≤ d) : RelDSimulatesEq d R :=
  h.toBinaryEqGadget.some.toDSimulatesEq hd

end Papers.arxiv_1001_4987
