module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1011_0706.PlaneInvariance
public import Papers.arxiv_1011_0706.Trig
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Plane Cross-Product Invariance, Angle Calculus, and Printed-Formula Counterexamples

Formalization of `arXiv:1011.0706v1` Section 2 (`main.tex` lines 160–169) for $m$-planes in
Cayley–Klein spaces:
- unconditional space-transformation invariance of `planeCrossSq` and `planeCross` under
  generalized orthogonal matrices (including degenerate $k_{m+1} = 0$ parabolic cases via Schur
  complement reduction and block trace identities);
- right-frame invariance of `IsPlaneFrame`, `planeLocus`, `|planeDot|`, `planeCrossSq`, and
  `planeCross` under internal generalized orthogonal reparameterizations, plus column-`0` negation;
- distance and angle realization (Equations (10)–(11)): $X \odot Y = C_{m+1}(\varphi)$ and
  $X \otimes Y = S_{m+1}(\varphi)$ for plane frames;
- explicit hyperbolic-plane ($k = (-1, 1)$) counterexamples demonstrating why the $p = 0$ factor
  is essential in Equations (8) and (9).

## Main declarations

- `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.planeCrossSq_mul`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.planeCross_mul`.
- `Papers.arxiv_1011_0706.IsPlaneFrame.mul_right`,
  `Papers.arxiv_1011_0706.planeLocus_mul_right_of_isUnit_det`,
  `Papers.arxiv_1011_0706.abs_planeDot_mul_right_of_isGeneralizedOrthogonal`,
  `Papers.arxiv_1011_0706.planeCrossSq_mul_right_of_isGeneralizedOrthogonal`,
  `Papers.arxiv_1011_0706.planeCross_mul_right_of_isGeneralizedOrthogonal`,
  `Papers.arxiv_1011_0706.negColZero`, `Papers.arxiv_1011_0706.IsPlaneFrame.negColZero`,
  `Papers.arxiv_1011_0706.planeDot_pos_or_negColZero_pos_of_isPlaneFrame`,
  `Papers.arxiv_1011_0706.exists_angle_of_isPlaneFrame`.
- `Papers.arxiv_1011_0706.printedPlaneWeight`, `Papers.arxiv_1011_0706.printedPlaneDot`,
  `Papers.arxiv_1011_0706.printedPlaneCrossWeight`,
  `Papers.arxiv_1011_0706.printedPlaneCrossSq`,
  `Papers.arxiv_1011_0706.hyperbolicBoost1`, `Papers.arxiv_1011_0706.hyperbolicPlaneY₀`,
  `Papers.arxiv_1011_0706.isCharTuple_hyperbolicPlane`,
  `Papers.arxiv_1011_0706.isGeneralizedOrthogonal_hyperbolicBoost1`,
  `Papers.arxiv_1011_0706.isPlaneFrame_hyperbolicPlaneY₀`,
  `Papers.arxiv_1011_0706.printedPlaneDot_firstCols_hyperbolicBoost1_ne_one`,
  `Papers.arxiv_1011_0706.printedPlaneDot_hyperbolicBoost1_mul_ne`,
  `Papers.arxiv_1011_0706.printedPlaneCrossSq_hyperbolicBoost1_mul_ne`,
  `Papers.arxiv_1011_0706.planeDot_and_planeCrossSq_hyperbolicBoost1_mul_eq`.

## Source correspondence

- Section 2, transformation invariance and Equations (10)–(11) (`main.tex` lines 160–169).

## Formalization notes

In `arXiv:1011.0706v1`, printed Equations (8) (`main.tex` line 133) and (9) (`main.tex` line 151)
index the weight product from $p = 1$ to $m$, omitting the $p = 0$ factor $K_{i_0} / K_0 = K_{i_0}$
(respectively $K_{i_0} K_{j_0} / K_0^2$). Without the $p = 0$ factor, a boosted line frame in the
hyperbolic plane $k = (-1, 1)$ fails both self-normalization $X \odot X = 1$ and invariance under
generalized orthogonal transformations (`printedPlaneDot_firstCols_hyperbolicBoost1_ne_one`,
`printedPlaneDot_hyperbolicBoost1_mul_ne`, `printedPlaneCrossSq_hyperbolicBoost1_mul_ne`). Including
$p = 0$ (`p : Fin (m + 1)`) restores full transformation invariance and Equations (10)–(11).-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open scoped Matrix

variable {m n : ℕ}


/-- Generalized orthogonal space transformations preserve `planeCrossSq` (including when
$k_{m+1} = 0$). -/
theorem IsGeneralizedOrthogonal.planeCrossSq_mul {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G)
    (hk : IsCharTuple k) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCrossSq k (G * X) (G * Y) = planeCrossSq k X Y := by
  by_cases hm : m < n
  · by_cases hkm : k ⟨m, hm⟩ ≠ 0
    · have h1 := planeDot_sq_add_mul_planeCrossSq k (G * X) (G * Y)
      have h2 := planeDot_sq_add_mul_planeCrossSq k X Y
      simp only [hm, ↓reduceDIte, hG.planeDot_mul hk] at h1 h2
      exact mul_left_cancel₀ hkm (by linarith)
    · push Not at hkm
      let m' : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm.le⟩
      let m1' : Fin (n + 1) := ⟨m + 1, Nat.succ_lt_succ hm⟩
      let cMax : ℕ := zeroCount k m'
      have hzc_m1 : zeroCount k m1' = cMax + 1 := by
        let Sm := Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < m ∧ k u = 0
        let Sm1 := Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < m + 1 ∧ k u = 0
        have hins : Sm1 = insert ⟨m, hm⟩ Sm := by
          ext u; simp only [Sm1, Sm, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          refine ⟨fun ⟨hlt, hu0⟩ ↦ ?_, ?_⟩
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨hlt', hu0⟩
          · rintro (rfl | ⟨hlt', hu0⟩) <;> [exact ⟨Nat.lt_succ_self m, hkm⟩;
              exact ⟨Nat.lt_succ_of_lt hlt', hu0⟩]
        have hnot : (⟨m, hm⟩ : Fin n) ∉ Sm := by simp [Sm]
        dsimp only [cMax]; rw [zeroCount_def, zeroCount_def]
        change Sm1.card = Sm.card + 1; rw [hins, Finset.card_insert_of_notMem hnot]
      have hzc_le_iff : ∀ s : Fin (n + 1), zeroCount k s ≤ cMax ↔ (s : ℕ) ≤ m := fun s ↦ by
        refine ⟨fun hle ↦ ?_, fun hle ↦ zeroCount_mono k hle⟩
        by_contra hgt
        have hge : zeroCount k m1' ≤ zeroCount k s := zeroCount_mono k (Nat.succ_le_of_lt
          (Nat.lt_of_not_ge hgt))
        omega
      let emb0 := Fin.castLE (Nat.succ_le_succ hm.le)
      let I₀ : Fin (m + 1) ↪o Fin (n + 1) := Fin.castLEOrderEmb (Nat.succ_le_succ hm.le)
      let B₀ : Finset (Fin (m + 1)) := Finset.univ.filter fun q ↦ zeroCount k (emb0 q) = cMax
      let B₁ : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ zeroCount k r = cMax + 1
      let mkEmb : ∀ (q : Fin (m + 1)) (r : Fin (n + 1)), m + 1 ≤ (r : ℕ) →
          Fin (m + 1) ↪o Fin (n + 1) := fun q r hr ↦
        OrderEmbedding.ofStrictMono
          (Fin.lastCases r (fun p ↦ emb0 (q.succAbove p)))
          (fun a b ↦ by
            refine Fin.lastCases ?_ (fun pa ↦ ?_) a
            · intro hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last b))
            · refine Fin.lastCases ?_ (fun pb ↦ ?_) b
              · intro _
                simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.lt_def, emb0,
                  Fin.val_castLE]
                exact lt_of_lt_of_le (q.succAbove pa).isLt hr
              · intro hlt
                simp only [Fin.lastCases_castSucc]
                exact (Fin.castLEOrderEmb (Nat.succ_le_succ hm.le)).strictMono
                  ((Fin.succAboveOrderEmb q).strictMono (Fin.castSucc_lt_castSucc_iff.mp hlt)))
      have hmkEmb_last : ∀ q r hr, mkEmb q r hr (Fin.last m) = r := fun q r hr ↦ by
        exact @Fin.lastCases_last m (fun _ ↦ Fin (n + 1)) r (fun p ↦ emb0 (q.succAbove p))
      have hmkEmb_cast : ∀ q r hr (p : Fin m), mkEmb q r hr p.castSucc = emb0 (q.succAbove p) :=
        fun q r hr p ↦ by
          exact @Fin.lastCases_castSucc m (fun _ ↦ Fin (n + 1)) r
            (fun p ↦ emb0 (q.succAbove p)) p
      -- Express `planeCrossSq` as a weighted sum over `B₀ × B₁` via Cramer/adjugate.
      have hcross_formula : ∀ Z W : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ,
          let Z₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Z.submatrix emb0 id
          let W₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := W.submatrix emb0 id
          planeCrossSq k Z W = blockSign k m' *
            ∑ q ∈ B₀, ∑ r ∈ B₁, blockSign k (emb0 q) * blockSign k r *
              (Z₀.det * (∑ s : Fin (m + 1), W r s * W₀.adjugate s q) -
               W₀.det * (∑ s : Fin (m + 1), Z r s * Z₀.adjugate s q)) ^ 2 := by
        intro Z W Z₀ W₀
        rw [planeCrossSq_def, dite_eq_left_of_eq_true (eq_true hm)]
        -- Outer sum collapses to `I = I₀`.
        rw [Finset.sum_eq_single I₀]
        · -- Map `(q, r) ∈ B₀ ×ˢ B₁` to `J = mkEmb q r`.
          have hr_ge : ∀ r ∈ B₁, m + 1 ≤ (r : ℕ) := fun r hr ↦ by
            have hzc := (Finset.mem_filter.mp hr).2
            by_contra hlt; have := (hzc_le_iff r).mpr (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))
            omega
          let φ : (Fin (m + 1) × Fin (n + 1)) → (Fin (m + 1) ↪o Fin (n + 1)) := fun qr ↦
            if h : m + 1 ≤ (qr.2 : ℕ) then mkEmb qr.1 qr.2 h else I₀
          have hφ_inj : Set.InjOn φ (B₀ ×ˢ B₁ : Finset (Fin (m + 1) × Fin (n + 1))) := by
            intro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
            rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
            have hr₁ : m + 1 ≤ (r₁ : ℕ) := hr_ge r₁ h₁.2
            have hr₂ : m + 1 ≤ (r₂ : ℕ) := hr_ge r₂ h₂.2
            simp only [φ, hr₁, hr₂, ↓reduceDIte] at heq
            have hr_eq : r₁ = r₂ := by
              have hlast : mkEmb q₁ r₁ hr₁ (Fin.last m) = mkEmb q₂ r₂ hr₂ (Fin.last m) :=
                congrArg (fun E : Fin (m + 1) ↪o Fin (n + 1) ↦ E (Fin.last m)) heq
              rwa [hmkEmb_last, hmkEmb_last] at hlast
            subst hr_eq
            have hsucc_eq : ∀ p : Fin m, q₁.succAbove p = q₂.succAbove p := fun p ↦
              Fin.castLE_injective _ (by
                have hp : mkEmb q₁ r₁ hr₁ p.castSucc = mkEmb q₂ r₁ hr₂ p.castSucc :=
                  congrArg (fun E : Fin (m + 1) ↪o Fin (n + 1) ↦ E p.castSucc) heq
                rwa [hmkEmb_cast, hmkEmb_cast] at hp)
            have hq_eq : q₁ = q₂ := by
              by_contra hne
              obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hne
              exact q₁.succAbove_ne p ((hsucc_eq p).trans hp)
            exact Prod.ext hq_eq rfl
          classical
          rw [← Finset.sum_subset (Finset.subset_univ ((B₀ ×ˢ B₁).image φ))]
          · rw [Finset.sum_image hφ_inj, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr' := hr_ge r hr
            simp only [φ, hr', ↓reduceDIte]
            set J := mkEmb q r hr'
            have hlex_lt : toLex (I₀ : Fin (m + 1) → Fin (n + 1)) <
                toLex (J : Fin (m + 1) → Fin (n + 1)) := by
              refine Pi.toLex_strictMono (Pi.lt_def.mpr ⟨fun p ↦ orderEmb_id_le J p,
                ⟨Fin.last m, ?_⟩⟩)
              have hval_I₀ : (I₀ (Fin.last m) : ℕ) = m := rfl
              have hval_J : (J (Fin.last m) : ℕ) = (r : ℕ) := congrArg Fin.val (hmkEmb_last q r hr')
              change (I₀ (Fin.last m) : ℕ) < (J (Fin.last m) : ℕ)
              rw [hval_I₀, hval_J]; omega
            simp only [hlex_lt, ↓reduceIte]
            -- Weight evaluation:
            have hq_zc : zeroCount k (emb0 q) = cMax := (Finset.mem_filter.mp hq).2
            have hr_zc : zeroCount k r = cMax + 1 := (Finset.mem_filter.mp hr).2
            have hbm_r : blockMin k r = m1' := by
              have hbm_le : blockMin k r ≤ m1' := by
                rw [blockMin_def]
                exact Finset.min'_le _ m1' (by simp [hzc_m1, hr_zc])
              refine le_antisymm hbm_le ?_
              by_contra hlt
              have hle : (blockMin k r : ℕ) ≤ m := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
              have h1 := (hzc_le_iff (blockMin k r)).mpr hle
              rw [zeroCount_blockMin, hr_zc] at h1; omega
            have hwJ : planeCrossWeight hm k I₀ J =
                blockSign k m' * blockSign k (emb0 q) * blockSign k r := by
              rw [planeCrossWeight_def]
              have hlastJ : J (Fin.last m) = r := hmkEmb_last q r hr'
              have hlastI₀ : I₀ (Fin.last m) = m' := by ext; simp [I₀, m']
              have hm_le_r : m' ≤ r := Nat.le_trans (Nat.le_succ m) hr'
              rw [hlastI₀, hlastJ, min_eq_left hm_le_r, max_eq_right hm_le_r, relChar_self,
                mul_one]
              have hr_bs : relChar k m1' r = blockSign k r := by simp [blockSign_def, hbm_r]
              rw [hr_bs]
              have hinit : (∏ p : Fin m,
                  relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                    (I₀ p.castSucc) *
                  relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                    (J p.castSucc)) =
                  relChar k (emb0 q) m' := by
                have hterm : ∀ p : Fin m,
                    relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                      (I₀ p.castSucc) *
                    relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                      (J p.castSucc) =
                    if (q : ℕ) ≤ (p : ℕ) then
                      k ⟨p, Nat.lt_of_lt_of_le p.isLt hm.le⟩ else 1 := by
                  intro p
                  have hI0p : I₀ p.castSucc =
                      ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩ := rfl
                  have hJp : J p.castSucc = emb0 (q.succAbove p) := hmkEmb_cast q r hr' p
                  rw [hI0p, relChar_self, one_mul, hJp]
                  by_cases hqp : (q : ℕ) ≤ (p : ℕ)
                  · have hqp' : ¬ p.castSucc < q := by simp [Fin.lt_def]; omega
                    rw [Fin.succAbove_of_le_castSucc q p (Nat.le_of_not_lt hqp')]
                    simp only [hqp, ↓reduceIte]
                    rw [relChar_def, Finset.prod_eq_single ⟨p, Nat.lt_of_lt_of_le p.isLt hm.le⟩]
                    · simp [emb0]
                    · intro j _ hjp
                      have hjne : (j : ℕ) ≠ (p : ℕ) := fun e ↦ hjp (Fin.ext e)
                      have hfalse : ¬ ((p : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (p : ℕ) + 1) := by omega
                      simp only [emb0, Fin.val_castLE, Fin.val_succ, hfalse, ↓reduceIte]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · have hqp' : p.castSucc < q := Nat.lt_of_not_ge hqp
                    rw [Fin.succAbove_of_castSucc_lt q p hqp']
                    simp only [hqp, ↓reduceIte]; exact relChar_self _ _
                simp_rw [hterm]; rw [relChar_def]; symm
                rw [← Finset.prod_subset
                  (Finset.subset_univ (Finset.univ.image (Fin.castLE hm.le)))]
                · rw [Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
                  refine Finset.prod_congr rfl fun p _ ↦ ?_
                  simp only [Fin.val_castLE, emb0, m', p.isLt, and_true]; rfl
                · intro j _ hj
                  have hge : m ≤ (j : ℕ) := by
                    by_contra hlt
                    exact hj (Finset.mem_image.mpr
                      ⟨⟨j, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
                  simp [m', Nat.not_lt.mpr hge]
              have hqm' : relChar k (emb0 q) m' = blockSign k m' * blockSign k (emb0 q) := by
                have hsym := symRelChar_eq_blockSign_mul hk (hq_zc.trans rfl)
                have hle_qm : emb0 q ≤ m' := Nat.le_of_lt_succ q.isLt
                have hsym' : symRelChar k (emb0 q) m' = relChar k (emb0 q) m' := by
                  rw [symRelChar_def]; split_ifs with hge
                  · have heq : emb0 q = m' := le_antisymm hle_qm hge
                    rw [heq, relChar_self]
                  · rfl
                rw [← hsym', hsym, mul_comm]
              rw [hinit, hqm', mul_assoc]
            -- Minor evaluation via row permutation and Cramer's rule:
            let πq : Equiv.Perm (Fin (m + 1)) :=
              { toFun := fun i ↦ i.lastCases q q.succAbove
                invFun := fun i ↦ if hi : (i : ℕ) = (q : ℕ) then Fin.last m else
                  if hlt : (i : ℕ) < (q : ℕ) then
                    Fin.castSucc ⟨(i : ℕ), lt_of_lt_of_le hlt (Nat.le_of_lt_succ q.isLt)⟩
                  else Fin.castSucc ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
                left_inv := fun i ↦ by
                  induction i using Fin.lastCases with
                  | last => simp
                  | cast p =>
                    simp only [Fin.lastCases_castSucc]
                    by_cases hp : (p : ℕ) < (q : ℕ)
                    · have hp' : p.castSucc < q := hp
                      have hne : ((q.succAbove p : Fin (m + 1)) : ℕ) ≠ (q : ℕ) := by
                        rw [Fin.succAbove_of_castSucc_lt q p hp']; exact Nat.ne_of_lt hp
                      have hlt : ((q.succAbove p : Fin (m + 1)) : ℕ) < (q : ℕ) := by
                        rw [Fin.succAbove_of_castSucc_lt q p hp']; exact hp
                      simp only [hne, ↓reduceDIte, hlt]
                      ext; simp [Fin.succAbove_of_castSucc_lt q p hp']
                    · have hp' : ¬ p.castSucc < q := hp
                      have hne : ((q.succAbove p : Fin (m + 1)) : ℕ) ≠ (q : ℕ) := by
                        rw [Fin.succAbove_of_le_castSucc q p (Nat.le_of_not_lt hp')]; simp; omega
                      have hnlt : ¬ ((q.succAbove p : Fin (m + 1)) : ℕ) < (q : ℕ) := by
                        rw [Fin.succAbove_of_le_castSucc q p (Nat.le_of_not_lt hp')]; simp; omega
                      simp only [hne, ↓reduceDIte, hnlt]
                      ext; simp [Fin.succAbove_of_le_castSucc q p (Nat.le_of_not_lt hp')]
                right_inv := fun i ↦ by
                  by_cases hi : (i : ℕ) = (q : ℕ)
                  · have hi' : i = q := Fin.ext hi
                    simp only [↓reduceDIte, Fin.lastCases_last, hi']
                  · by_cases hlt : (i : ℕ) < (q : ℕ)
                    · simp only [hi, hlt, ↓reduceDIte]
                      have hlt' : (⟨(i : ℕ), lt_of_lt_of_le hlt (Nat.le_of_lt_succ q.isLt)⟩ :
                          Fin m).castSucc < q := hlt
                      change Fin.lastCases q q.succAbove
                        (Fin.castSucc ⟨(i : ℕ), lt_of_lt_of_le hlt (Nat.le_of_lt_succ q.isLt)⟩) = i
                      rw [Fin.lastCases_castSucc, Fin.succAbove_of_castSucc_lt q _ hlt']
                      ext; rfl
                    · simp only [hi, hlt, ↓reduceDIte]
                      have hnlt : ¬ (⟨(i : ℕ) - 1, by
                          have := i.isLt; omega⟩ : Fin m).castSucc < q := by
                        simp [Fin.lt_def]; omega
                      change Fin.lastCases q q.succAbove
                        (Fin.castSucc ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) = i
                      rw [Fin.lastCases_castSucc,
                        Fin.succAbove_of_le_castSucc q _ (Nat.le_of_not_lt hnlt)]
                      ext; simp; omega }
            have hπq_last : πq (Fin.last m) = q := by simp [πq]
            have hπq_cast : ∀ p : Fin m, πq p.castSucc = q.succAbove p := fun p ↦ by simp [πq]
            have hminor_perm : ∀ M : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ,
                planeMinor M J = (πq.sign : ℝ) *
                  ∑ s : Fin (m + 1), M r s * (M.submatrix emb0 id).adjugate s q := fun M ↦ by
              let M₀ := M.submatrix emb0 id
              have hsub_eq :
                  M.submatrix J id = (M₀.updateRow q (fun s ↦ M r s)).submatrix πq id := by
                ext p s
                induction p using Fin.lastCases with
                | last =>
                  simp only [Matrix.submatrix_apply, id_eq, hπq_last, Matrix.updateRow_self]
                  rw [hmkEmb_last q r hr']
                | cast i =>
                  simp only [Matrix.submatrix_apply, id_eq, hπq_cast,
                    Matrix.updateRow_ne (q.succAbove_ne i), M₀]
                  rw [hmkEmb_cast q r hr' i]
              rw [planeMinor_def, hsub_eq, Matrix.det_permute,
                ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
                ← Matrix.adjugate_transpose]
              congr 1; simp [Matrix.mulVec, dotProduct, mul_comm, M₀]
            have hminor_I₀ : ∀ M : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ,
                planeMinor M I₀ = (M.submatrix emb0 id).det := fun _ ↦ by
              rw [planeMinor_def]; rfl
            have hsign_sq : ((πq.sign : ℝ)) ^ 2 = 1 := by
              rcases Int.units_eq_one_or πq.sign with h | h <;> simp [h]
            rw [hwJ, hminor_I₀ Z, hminor_I₀ W, hminor_perm Z, hminor_perm W]
            calc (Z₀.det * (↑πq.sign * ∑ s, W r s * W₀.adjugate s q) -
                    ↑πq.sign * (∑ s, Z r s * Z₀.adjugate s q) * W₀.det) ^ 2 *
                    (blockSign k m' * blockSign k (emb0 q) * blockSign k r)
                = (↑πq.sign : ℝ) ^ 2 * (blockSign k m' * (blockSign k (emb0 q) * blockSign k r *
                    (Z₀.det * (∑ s, W r s * W₀.adjugate s q) -
                     W₀.det * (∑ s, Z r s * Z₀.adjugate s q)) ^ 2)) := by ring
              _ = _ := by rw [hsign_sq, one_mul, mul_assoc]
          · intro J _ hJ_not
            by_cases hlt : toLex (I₀ : Fin (m + 1) → Fin (n + 1)) <
                toLex (J : Fin (m + 1) → Fin (n + 1))
            · simp only [hlt, ↓reduceIte]
              have hJ_ne : J ≠ I₀ := fun e ↦ lt_irrefl _ (e ▸ hlt)
              suffices planeCrossWeight hm k I₀ J = 0 by rw [this, mul_zero]
              by_contra hw_ne
              rw [planeCrossWeight_def] at hw_ne
              have hr_ge_m1 : m + 1 ≤ (J (Fin.last m) : ℕ) := by
                by_contra hle
                exact hJ_ne (eq_castLEOrderEmb_of_last_le (hm := hm.le)
                  (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)))
              have hr_rel_ne : relChar k m1' (max (I₀ (Fin.last m)) (J (Fin.last m))) ≠ 0 :=
                fun h0 ↦ hw_ne (by rw [h0, mul_zero])
              have hmax_eq : max (I₀ (Fin.last m)) (J (Fin.last m)) = J (Fin.last m) :=
                max_eq_right (show I₀ (Fin.last m) ≤ J (Fin.last m) from Nat.le_of_succ_le hr_ge_m1)
              rw [hmax_eq] at hr_rel_ne
              have hr_B₁ : J (Fin.last m) ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((relChar_ne_zero_iff_zeroCount_eq (show m1' ≤ J (Fin.last m) from hr_ge_m1)).mp
                  hr_rel_ne).symm.trans hzc_m1⟩
              have hp_le_m : ∀ p : Fin m, (J p.castSucc : ℕ) < m + 1 := fun p ↦ by
                have hp_ne :
                    relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                      (J p.castSucc) ≠ 0 := by
                  intro h0
                  have hprod0 : (∏ p' : Fin m,
                      relChar k
                        ⟨p', Nat.lt_of_lt_of_le p'.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                        (I₀ p'.castSucc) *
                      relChar k
                        ⟨p', Nat.lt_of_lt_of_le p'.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                        (J p'.castSucc)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ p) (by rw [h0, mul_zero])
                  exact hw_ne (by rw [hprod0, zero_mul, zero_mul])
                have hzc_eq :=
                  (relChar_ne_zero_iff_zeroCount_eq (orderEmb_id_le J p.castSucc)).mp hp_ne
                have hle_c : zeroCount k (J p.castSucc) ≤ cMax :=
                  hzc_eq.symm.trans_le (zeroCount_mono k (Nat.le_of_lt p.isLt))
                exact Nat.lt_succ_of_le ((hzc_le_iff _).mp hle_c)
              let fEmb : Fin m ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono
                (fun p ↦ ⟨(J p.castSucc : ℕ), hp_le_m p⟩)
                (fun a b hab ↦ J.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab))
              let sf := Set.powersetCard.ofFinEmbEquiv fEmb
              have hcard_sdiff : (Finset.univ \ sf.val).card = 1 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, sf.prop]; omega
              obtain ⟨q, hq_sdiff⟩ := Finset.card_eq_one.mp hcard_sdiff
              have hsf_eq : sf = Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb q) := by
                apply Subtype.ext; ext x
                have hx_not_q : x ∈ sf.val ↔ x ≠ q := by
                  have hcompl : x ∈ Finset.univ \ sf.val ↔ x = q := by
                    rw [hq_sdiff, Finset.mem_singleton]
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hcompl
                  tauto
                rw [hx_not_q]
                change x ≠ q ↔ x ∈ Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb q)
                rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
                simp [Fin.range_succAbove]
              have hfEmb_eq : fEmb = Fin.succAboveOrderEmb q :=
                Set.powersetCard.ofFinEmbEquiv.injective hsf_eq
              have hJ_eq : J = mkEmb q (J (Fin.last m)) hr_ge_m1 := by
                ext p; induction p using Fin.lastCases with
                | last =>
                  exact congrArg Fin.val (hmkEmb_last q (J (Fin.last m)) hr_ge_m1).symm
                | cast i =>
                  have hi : (fEmb i : ℕ) = (q.succAbove i : ℕ) :=
                    congrArg (fun E : Fin m ↪o Fin (m + 1) ↦ (E i : ℕ)) hfEmb_eq
                  have hcast := congrArg Fin.val (hmkEmb_cast q (J (Fin.last m)) hr_ge_m1 i)
                  rw [hcast]
                  exact hi
              have hq_B₀ : q ∈ B₀ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
                  (zeroCount_mono k (Nat.le_of_lt_succ q.isLt)) ?_⟩
                by_contra hlt_c
                have hq_lt_m : (q : ℕ) < m := by
                  by_contra hge
                  have hqm : (q : ℕ) = m := by have := q.isLt; omega
                  have heq_q : emb0 q = m' := Fin.ext hqm
                  rw [heq_q] at hlt_c
                  exact absurd (le_refl cMax) hlt_c
                have hrel_qm : relChar k (emb0 q) m' = 0 := by
                  by_contra hne
                  exact ne_of_lt (Nat.lt_of_not_ge hlt_c)
                    ((relChar_ne_zero_iff_zeroCount_eq (Nat.le_of_lt hq_lt_m)).mp hne)
                obtain ⟨u, huq, hum, hku⟩ :
                    ∃ u : Fin n, (q : ℕ) ≤ (u : ℕ) ∧ (u : ℕ) < m ∧ k u = 0 := by
                  by_contra! hall
                  have hne_qm : relChar k (emb0 q) m' ≠ 0 :=
                    relChar_ne_zero_iff.mpr fun j hj1 hj2 ↦ by
                      have hj1' : (q : ℕ) ≤ (j : ℕ) := by simpa [emb0] using hj1
                      have hj2' : (j : ℕ) < m := by simpa [m'] using hj2
                      exact hall j hj1' hj2'
                  exact hne_qm hrel_qm
                let p : Fin m := ⟨u, hum⟩
                have hp_ne :
                    relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                      (J p.castSucc) ≠ 0 := by
                  intro h0
                  have hprod0 : (∏ p' : Fin m,
                      relChar k
                        ⟨p', Nat.lt_of_lt_of_le p'.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                        (I₀ p'.castSucc) *
                      relChar k
                        ⟨p', Nat.lt_of_lt_of_le p'.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
                        (J p'.castSucc)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ p) (by rw [h0, mul_zero])
                  exact hw_ne (by rw [hprod0, zero_mul, zero_mul])
                have hJp_val : (J p.castSucc : ℕ) = (u : ℕ) + 1 := by
                  rw [hJ_eq, hmkEmb_cast q (J (Fin.last m)) hr_ge_m1 p]
                  have hqp : ¬ p.castSucc < q := by simp [Fin.lt_def, p]; omega
                  simp only [emb0, Fin.val_castLE]
                  rw [Fin.succAbove_of_le_castSucc q p (Nat.le_of_not_lt hqp)]
                  rfl
                exact (relChar_ne_zero_iff.mp hp_ne) u (le_rfl) (by rw [hJp_val]; omega) hku
              have hmem_im : J ∈ Finset.image φ (B₀ ×ˢ B₁) := by
                refine Finset.mem_image.mpr ⟨(q, J (Fin.last m)),
                  Finset.mem_product.mpr ⟨hq_B₀, hr_B₁⟩, ?_⟩
                dsimp only [φ]
                rw [dite_eq_left_of_eq_true (eq_true hr_ge_m1)]
                exact hJ_eq.symm
              exact hJ_not hmem_im
            · simp [hlt]
        · intro I _ hI_ne
          refine Finset.sum_eq_zero fun J _ ↦ ?_
          by_cases hlt : toLex (I : Fin (m + 1) → Fin (n + 1)) <
              toLex (J : Fin (m + 1) → Fin (n + 1))
          · simp only [hlt, ↓reduceIte]
            have hI_gt : m + 1 ≤ (I (Fin.last m) : ℕ) := by
              by_contra hle
              exact hI_ne (eq_castLEOrderEmb_of_last_le (hm := hm.le)
                (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)))
            have hJ_ne : J ≠ I₀ := fun e ↦ by
              subst e
              exact not_le_of_gt hlt (Pi.toLex_monotone fun p ↦ orderEmb_id_le I p)
            have hJ_gt : m + 1 ≤ (J (Fin.last m) : ℕ) := by
              by_contra hle
              exact hJ_ne (eq_castLEOrderEmb_of_last_le (hm := hm.le)
                (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)))
            have hmin_ge : m1' ≤ min (I (Fin.last m)) (J (Fin.last m)) := le_min hI_gt hJ_gt
            have hrel0 : relChar k m' (min (I (Fin.last m)) (J (Fin.last m))) = 0 := by
              by_contra hne
              have hzc := (relChar_ne_zero_iff_zeroCount_eq
                (Nat.le_trans (Nat.le_succ m) hmin_ge)).mp hne
              have hge := zeroCount_mono k hmin_ge
              rw [hzc_m1, ← hzc] at hge; change cMax + 1 ≤ cMax at hge; omega
            rw [planeCrossWeight_def, hrel0, mul_zero, zero_mul, mul_zero]
          · simp [hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Now compare `W_mat` for `(G * X, G * Y)` and `(X, Y)`!
      rw [hcross_formula (G * X) (G * Y), hcross_formula X Y]; congr 1
      have hG_low : ∀ r s : Fin (n + 1), zeroCount k r < zeroCount k s → G r s = 0 :=
        (isPlaneFrame_iff_blockSign (hm := le_rfl) hk G).mp hG.isPlaneFrame_id |>.1
      let G₀₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := G.submatrix emb0 emb0
      have hG₀₀_orth : IsGeneralizedOrthogonal (initChar hm.le k) G₀₀ :=
        isGeneralizedOrthogonal_topLeft hG hm.le fun r hr ↦ by
          have hge : zeroCount k m1' ≤ zeroCount k r := zeroCount_mono k hr
          change cMax < zeroCount k r; omega
      have hG₀₀_det2 : G₀₀.det ^ 2 = 1 := hG₀₀_orth.det_sq_eq_one (hk.initChar hm.le)
      have hG₀₀_inv_orth : IsGeneralizedOrthogonal (initChar hm.le k) G₀₀⁻¹ :=
        hG₀₀_orth.inv (hk.initChar hm.le)
      have hsub_mul : ∀ Z : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ,
          (G * Z).submatrix emb0 id = G₀₀ * Z.submatrix emb0 id := fun Z ↦ by
        ext p j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, G₀₀]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb0))]
        · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
        · intro t _ ht
          have hge : m + 1 ≤ (t : ℕ) := by
            by_contra hlt
            exact ht (Finset.mem_image.mpr ⟨⟨t, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
          have hlt_zc : zeroCount k (emb0 p) < zeroCount k t := by
            have h1 : zeroCount k (emb0 p) ≤ cMax := zeroCount_mono k (Nat.le_of_lt_succ p.isLt)
            have h2 : cMax + 1 ≤ zeroCount k t := hzc_m1 ▸ zeroCount_mono k hge
            omega
          simp [hG_low _ _ hlt_zc]
      let X₀ := X.submatrix emb0 id; let Y₀ := Y.submatrix emb0 id
      let G₁₀ : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ := G.submatrix id emb0
      let G₁₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun r s ↦ if zeroCount k r = cMax + 1 ∧ zeroCount k s = cMax + 1 then G r s else 0
      have hB₁_row : ∀ (Z : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) (r : Fin (n + 1)), r ∈ B₁ →
          ∀ j : Fin (m + 1),
          (G * Z) r j = (G₁₀ * Z.submatrix emb0 id) r j + (G₁₁ * Z) r j := fun Z r hr j ↦ by
        have hr_zc : zeroCount k r = cMax + 1 := (Finset.mem_filter.mp hr).2
        simp only [Matrix.mul_apply, G₁₀, G₁₁, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
          hr_zc, true_and]
        have h1 : (∑ p : Fin (m + 1), G r (emb0 p) * Z (emb0 p) j) =
            ∑ t : Fin (n + 1), if (t : ℕ) ≤ m then G r t * Z t j else 0 := by
          symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb0))]
          · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
            exact Finset.sum_congr rfl fun p _ ↦ by simp [emb0, Nat.le_of_lt_succ p.isLt]
          · intro t _ ht
            have hgt : ¬ (t : ℕ) ≤ m := fun hle ↦
              ht (Finset.mem_image.mpr ⟨⟨t, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, rfl⟩)
            simp [hgt]
        rw [h1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases htm : (t : ℕ) ≤ m
        · have htc : zeroCount k t ≠ cMax + 1 := by have := (hzc_le_iff t).mpr htm; omega
          simp [htm, htc]
        · by_cases htc : zeroCount k t = cMax + 1
          · simp [htm, htc]
          · have hgt : cMax + 1 < zeroCount k t := lt_of_le_of_ne
              (hzc_m1 ▸ zeroCount_mono k (Nat.succ_le_of_lt (Nat.lt_of_not_ge htm))) (Ne.symm htc)
            simp [htm, htc, hG_low _ _ (hr_zc.trans_lt hgt)]
      let Wmat : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
        X₀.det • (Y * Y₀.adjugate) - Y₀.det • (X * X₀.adjugate)
      have hG₀₀_adj : G₀₀.det • G₀₀.adjugate = G₀₀⁻¹ := by
        have hu : IsUnit G₀₀.det :=
          isUnit_iff_ne_zero.mpr (hG₀₀_orth.det_ne_zero (hk.initChar hm.le))
        calc G₀₀.det • G₀₀.adjugate = G₀₀⁻¹ * (G₀₀ * (G₀₀.det • G₀₀.adjugate)) := by
                rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
          _ = G₀₀⁻¹ * (G₀₀.det ^ 2 • 1) := by
                rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, sq]
          _ = G₀₀⁻¹ := by rw [hG₀₀_det2, one_smul, Matrix.mul_one]
      have hW_entry : ∀ q ∈ B₀, ∀ r ∈ B₁,
          ((G * X).submatrix emb0 id).det *
              (∑ s, (G * Y) r s * ((G * Y).submatrix emb0 id).adjugate s q) -
            ((G * Y).submatrix emb0 id).det *
              (∑ s, (G * X) r s * ((G * X).submatrix emb0 id).adjugate s q) =
          (G₁₁ * Wmat * G₀₀⁻¹) r q := by
        intro q _ r hr
        rw [hsub_mul X, hsub_mul Y, Matrix.det_mul, Matrix.det_mul,
          Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
        simp_rw [hB₁_row Y r hr, hB₁_row X r hr]
        change (G₀₀.det * X₀.det) * (((G₁₀ * Y₀ + G₁₁ * Y) * (Y₀.adjugate * G₀₀.adjugate)) r q) -
            (G₀₀.det * Y₀.det) * (((G₁₀ * X₀ + G₁₁ * X) * (X₀.adjugate * G₀₀.adjugate)) r q) = _
        have hmat_eq : (G₀₀.det * X₀.det) • ((G₁₀ * Y₀ + G₁₁ * Y) * (Y₀.adjugate * G₀₀.adjugate)) -
            (G₀₀.det * Y₀.det) • ((G₁₀ * X₀ + G₁₁ * X) * (X₀.adjugate * G₀₀.adjugate)) =
            G₁₁ * Wmat * G₀₀⁻¹ := by
          have hcancY : (G₁₀ * Y₀) * (Y₀.adjugate * G₀₀.adjugate) =
              Y₀.det • (G₁₀ * G₀₀.adjugate) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y₀, Matrix.mul_adjugate, Matrix.smul_mul,
              Matrix.one_mul, Matrix.mul_smul]
          have hcancX : (G₁₀ * X₀) * (X₀.adjugate * G₀₀.adjugate) =
              X₀.det • (G₁₀ * G₀₀.adjugate) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc X₀, Matrix.mul_adjugate, Matrix.smul_mul,
              Matrix.one_mul, Matrix.mul_smul]
          rw [Matrix.add_mul, Matrix.add_mul, hcancY, hcancX, smul_add, smul_add, smul_smul,
            smul_smul, show G₀₀.det * X₀.det * Y₀.det = G₀₀.det * Y₀.det * X₀.det by ring]
          simp only [add_sub_add_left_eq_sub, ← Matrix.mul_assoc, Wmat, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          have hY1 : (G₀₀.det * X₀.det) • (G₁₁ * Y * Y₀.adjugate * G₀₀.adjugate) =
              X₀.det • (G₁₁ * Y * Y₀.adjugate * G₀₀⁻¹) := by
            rw [← hG₀₀_adj, Matrix.mul_smul, smul_smul, mul_comm X₀.det G₀₀.det]
          have hX1 : (G₀₀.det * Y₀.det) • (G₁₁ * X * X₀.adjugate * G₀₀.adjugate) =
              Y₀.det • (G₁₁ * X * X₀.adjugate * G₀₀⁻¹) := by
            rw [← hG₀₀_adj, Matrix.mul_smul, smul_smul, mul_comm Y₀.det G₀₀.det]
          rw [hY1, hX1]
        exact congrFun (congrFun hmat_eq r) q
      -- Furthermore, `G₀₀⁻¹` is lower-triangular by `zeroCount`, so on `B₀` only `B₀`
      -- columns enter!
      have hG₀₀_inv_low : ∀ s q : Fin (m + 1), s ∉ B₀ → q ∈ B₀ → G₀₀⁻¹ s q = 0 := by
        intro s q hs hq
        have hq_zc : zeroCount k (emb0 q) = cMax := (Finset.mem_filter.mp hq).2
        have hs_lt : zeroCount k (emb0 s) < cMax := lt_of_le_of_ne
          (zeroCount_mono k (Nat.le_of_lt_succ s.isLt))
          fun heq ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        obtain ⟨hslt, hrel0⟩ := zeroCount_lt_iff.mp (hs_lt.trans_eq hq_zc.symm)
        rw [isGeneralizedOrthogonal_def] at hG₀₀_inv_orth
        exact hG₀₀_inv_orth.1 s q (by simpa [emb0] using hslt)
          (by rw [relChar_initChar]; exact hrel0)
      let E₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.diagonal fun r ↦ if zeroCount k r = cMax + 1 then blockSign k r else 0
      let E₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.diagonal fun q ↦ if q ∈ B₀ then blockSign k (emb0 q) else 0
      let H₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun s q ↦ if s ∈ B₀ ∧ q ∈ B₀ then G₀₀⁻¹ s q else 0
      have hgram1 : G₁₁ᵀ * E₁ * G₁₁ = E₁ := (block_gram_preserve hk hG (cMax + 1)).1
      have hgram0 : H₀ * E₀ * H₀ᵀ = E₀ := by
        have hzc_init : ∀ p : Fin (m + 1),
            zeroCount (initChar hm.le k) p = zeroCount k (emb0 p) := by
          intro p; simp only [zeroCount_def]; symm
          have heq_f : (Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (emb0 p : ℕ) ∧ k u = 0) =
              (Finset.univ.filter fun u : Fin m ↦ (u : ℕ) < (p : ℕ) ∧ initChar hm.le k u = 0).image
                (Fin.castLE hm.le) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              emb0, Fin.val_castLE, initChar_apply]
            exact ⟨fun ⟨hlt, hu0⟩ ↦ ⟨⟨u, lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩,
              ⟨hlt, hu0⟩, rfl⟩, by rintro ⟨v, ⟨hlt, hv0⟩, rfl⟩; exact ⟨hlt, hv0⟩⟩
          rw [heq_f, Finset.card_image_of_injective _ (Fin.castLE_injective _)]
        have hbs_init : ∀ p : Fin (m + 1),
            blockSign (initChar hm.le k) p = blockSign k (emb0 p) := by
          intro p; simp only [blockSign_def]; rw [relChar_initChar]; congr 1
          let bm_p : Fin (m + 1) :=
            ⟨(blockMin k (emb0 p) : ℕ), lt_of_le_of_lt (blockMin_le k (emb0 p)) p.isLt⟩
          refine le_antisymm ?_ ?_
          · rw [blockMin_def]
            refine Finset.min'_le _ bm_p ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hzc_init, show emb0 bm_p = blockMin k (emb0 p) from Fin.ext rfl,
              zeroCount_blockMin, hzc_init]
          · have hmem := Finset.min'_mem (Finset.univ.filter fun q : Fin (m + 1) ↦
              zeroCount (initChar hm.le k) q = zeroCount (initChar hm.le k) p) ⟨p, by simp⟩
            have hzc_eq : zeroCount k (emb0 (blockMin (initChar hm.le k) p)) =
                zeroCount k (emb0 p) := by
              rw [← hzc_init, ← hzc_init]; rw [blockMin_def]; simpa using hmem
            change blockMin k (emb0 p) ≤ emb0 (blockMin (initChar hm.le k) p)
            rw [blockMin_def]
            exact Finset.min'_le _ (emb0 (blockMin (initChar hm.le k) p))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc_eq⟩)
        have hpres := (block_gram_preserve (hk.initChar hm.le) hG₀₀_inv_orth cMax).2
        have hH₀ : H₀ = Matrix.of fun s q ↦
            if zeroCount (initChar hm.le k) s = cMax ∧ zeroCount (initChar hm.le k) q = cMax
            then G₀₀⁻¹ s q else 0 := by ext s q; simp [H₀, B₀, hzc_init]
        have hE₀ : E₀ = Matrix.diagonal fun q ↦
            if zeroCount (initChar hm.le k) q = cMax
            then blockSign (initChar hm.le k) q else 0 := by
          ext s q; simp [E₀, B₀, hzc_init, hbs_init, Matrix.diagonal_apply]
        rw [hH₀, hE₀]; exact hpres
      let A : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun r q ↦ if r ∈ B₁ ∧ q ∈ B₀ then Wmat r q else 0
      have hGAH : ∀ q ∈ B₀, ∀ r ∈ B₁, (G₁₁ * Wmat * G₀₀⁻¹) r q = (G₁₁ * A * H₀) r q := by
        intro q hq r hr
        simp only [Matrix.mul_apply, G₁₁, A, H₀, Matrix.of_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s ∈ B₀
        · simp only [hs, hq, and_self, ↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases ht : zeroCount k t = cMax + 1
          · have htB₁ : t ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
            simp [ht, htB₁]
          · simp [ht]
        · simp [hs, hG₀₀_inv_low s q hs hq]
      have htr_formula : ∀ M : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ,
          ∑ q ∈ B₀, ∑ r ∈ B₁, blockSign k (emb0 q) * blockSign k r * M r q ^ 2 =
            Matrix.trace (E₀ * Mᵀ * E₁ * M) := fun M ↦ by
        rw [Matrix.trace, ← Finset.sum_subset (Finset.subset_univ B₀)
          (fun q _ hq ↦ by
            rw [Matrix.diag_apply, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have h0 : (E₀ * Mᵀ * E₁) q t = 0 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun s _ ↦ ?_
              have h0' : (E₀ * Mᵀ) q s = 0 := by
                rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun u _ ↦ ?_
                have hE : E₀ q u = 0 := by
                  by_cases hqu : q = u
                  · subst hqu; simp [E₀, hq]
                  · simp [E₀, hqu]
                rw [hE, zero_mul]
              rw [h0', zero_mul]
            rw [h0, zero_mul])]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hdiag_mul : (E₀ * Mᵀ * E₁ * M) q q =
            blockSign k (emb0 q) * ∑ r : Fin (n + 1),
              (if zeroCount k r = cMax + 1 then blockSign k r else 0) * M r q * M r q := by
          rw [Matrix.mul_apply]
          have h1 : ∀ r, (E₀ * Mᵀ * E₁) q r =
              blockSign k (emb0 q) * M r q *
                (if zeroCount k r = cMax + 1 then blockSign k r else 0) :=
            fun r ↦ by
              rw [Matrix.mul_apply, Finset.sum_eq_single r]
              · rw [Matrix.mul_apply, Finset.sum_eq_single q]
                · have hE0 : E₀ q q = blockSign k (emb0 q) := by simp [E₀, hq]
                  have hE1 : E₁ r r = if zeroCount k r = cMax + 1 then blockSign k r else 0 := by
                    simp [E₁]
                  rw [hE0, hE1]; rfl
                · intro s _ hsq; have hE0 : E₀ q s = 0 := by simp [E₀, hsq.symm]
                  rw [hE0, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro t _ htr; have hE1 : E₁ t r = 0 := by simp [E₁, htr]
                rw [hE1, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [Matrix.diag_apply, hdiag_mul, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ B₁)
          (fun r _ hr ↦ by
            have hrc : zeroCount k r ≠ cMax + 1 :=
              fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hrc])]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrc : zeroCount k r = cMax + 1 := (Finset.mem_filter.mp hr).2
        simp only [hrc, ↓reduceIte]; ring
      have hlhs : ∑ q ∈ B₀, ∑ r ∈ B₁, blockSign k (emb0 q) * blockSign k r *
            (((G * X).submatrix emb0 id).det *
                (∑ s, (G * Y) r s * ((G * Y).submatrix emb0 id).adjugate s q) -
              ((G * Y).submatrix emb0 id).det *
                (∑ s, (G * X) r s * ((G * X).submatrix emb0 id).adjugate s q)) ^ 2 =
          Matrix.trace (E₀ * (G₁₁ * A * H₀)ᵀ * E₁ * (G₁₁ * A * H₀)) := by
        rw [← htr_formula]
        exact Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun r hr ↦ by
          rw [hW_entry q hq r hr, hGAH q hq r hr]
      have hrhs : ∑ q ∈ B₀, ∑ r ∈ B₁, blockSign k (emb0 q) * blockSign k r *
            (X₀.det * (∑ s, Y r s * Y₀.adjugate s q) -
              Y₀.det * (∑ s, X r s * X₀.adjugate s q)) ^ 2 =
          Matrix.trace (E₀ * Aᵀ * E₁ * A) := by
        rw [← htr_formula]
        exact Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun r hr ↦ by
          have hA : A r q = X₀.det * (∑ s, Y r s * Y₀.adjugate s q) -
              Y₀.det * (∑ s, X r s * X₀.adjugate s q) := by
            simp only [A, Matrix.of_apply, hr, hq, and_self, ↓reduceIte, Wmat, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
          rw [hA]
      rw [hlhs, hrhs]
      have hmid : E₀ * (G₁₁ * A * H₀)ᵀ * E₁ * (G₁₁ * A * H₀) =
          (E₀ * H₀ᵀ * Aᵀ * E₁ * A) * H₀ := by
        calc E₀ * (G₁₁ * A * H₀)ᵀ * E₁ * (G₁₁ * A * H₀)
            = E₀ * H₀ᵀ * Aᵀ * (G₁₁ᵀ * E₁ * G₁₁) * A * H₀ := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (E₀ * H₀ᵀ * Aᵀ * E₁ * A) * H₀ := by rw [hgram1]
      calc (E₀ * (G₁₁ * A * H₀)ᵀ * E₁ * (G₁₁ * A * H₀)).trace
          = ((E₀ * H₀ᵀ * Aᵀ * E₁ * A) * H₀).trace := by rw [hmid]
        _ = (H₀ * (E₀ * H₀ᵀ * Aᵀ * E₁ * A)).trace := Matrix.trace_mul_comm _ _
        _ = ((H₀ * E₀ * H₀ᵀ) * Aᵀ * E₁ * A).trace := by simp only [Matrix.mul_assoc]
        _ = (E₀ * Aᵀ * E₁ * A).trace := by rw [hgram0]
  · simp [planeCrossSq_def, hm]

/-- Generalized orthogonal space transformations preserve `planeCross`. -/
theorem IsGeneralizedOrthogonal.planeCross_mul {k : Fin n → ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : IsGeneralizedOrthogonal k G)
    (hk : IsCharTuple k) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCross k (G * X) (G * Y) = planeCross k X Y := by
  rw [planeCross_def, planeCross_def, hG.planeCrossSq_mul hk]


/-- Right-frame reparameterization by an internal generalized orthogonal matrix preserves
`IsPlaneFrame`. -/
theorem IsPlaneFrame.mul_right {hm : m ≤ n} {k : Fin n → ℝ}
    {X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hX : IsPlaneFrame hm k X) (hk : IsCharTuple k)
    (hR : IsGeneralizedOrthogonal (initChar hm k) R) :
    IsPlaneFrame hm k (X * R) := by
  obtain ⟨G, hG, rfl⟩ := hX.exists_isGeneralizedOrthogonal_firstCols hk
  let Rext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s ↦ if hr : (r : ℕ) < m + 1 then
      (if hs : (s : ℕ) < m + 1 then R ⟨r, hr⟩ ⟨s, hs⟩ else 0)
    else if r = s then 1 else 0
  have hRext_lt : ∀ {r s : Fin (n + 1)} (hr : (r : ℕ) < m + 1) (hs : (s : ℕ) < m + 1),
      Rext r s = R ⟨r, hr⟩ ⟨s, hs⟩ := fun hr hs ↦ by
    dsimp only [Rext]; rw [Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hr),
      dite_eq_left_of_eq_true (eq_true hs)]
  have hRext_lt_ge : ∀ {r s : Fin (n + 1)} (hr : (r : ℕ) < m + 1), ¬ (s : ℕ) < m + 1 →
      Rext r s = 0 := fun hr hs ↦ by
    dsimp only [Rext]; rw [Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hr),
      dite_eq_right_of_eq_false (eq_false hs)]
  have hRext_ge : ∀ {r s : Fin (n + 1)}, ¬ (r : ℕ) < m + 1 →
      Rext r s = if r = s then 1 else 0 := fun hr ↦ by
    dsimp only [Rext]; rw [Matrix.of_apply, dite_eq_right_of_eq_false (eq_false hr)]
  have hRext : IsGeneralizedOrthogonal k Rext := by
    rw [isGeneralizedOrthogonal_def] at hR ⊢
    refine ⟨fun r j hrj h0 ↦ ?_, fun i j ↦ ?_⟩
    · by_cases hr : (r : ℕ) < m + 1 <;> by_cases hj : (j : ℕ) < m + 1
      · rw [hRext_lt hr hj]
        exact hR.1 ⟨r, hr⟩ ⟨j, hj⟩ (Fin.lt_def.mpr hrj)
          (by rw [relChar_initChar]; exact h0)
      · exact hRext_lt_ge hr hj
      · rw [hRext_ge hr]; simp [ne_of_lt hrj]
      · rw [hRext_ge hr]; simp [ne_of_lt hrj]
    · by_cases hi : (i : ℕ) < m + 1 <;> by_cases hj : (j : ℕ) < m + 1
      · let i' : Fin (m + 1) := ⟨i, hi⟩; let j' : Fin (m + 1) := ⟨j, hj⟩
        have hcol := hR.2 i' j'
        have hij_iff : (i = j) ↔ (i' = j') := by
          simp [i', j', Fin.ext_iff]
        rw [if_congr hij_iff rfl rfl, ← hcol]
        let emb := Fin.castLE (Nat.succ_le_succ hm)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hmin : min i j = emb (min i' j') := by
            rcases le_total i' j' with h1 | h2
            · have h1' : i ≤ j := h1; rw [min_eq_left h1', min_eq_left h1]; rfl
            · have h2' : j ≤ i := h2; rw [min_eq_right h2', min_eq_right h2]; rfl
          have hle_iff : (emb r ≤ min i j) ↔ (r ≤ min i' j') := by
            rw [hmin]; exact Fin.castLE_le_castLE_iff (Nat.succ_le_succ hm)
          have hr_lt : (emb r : ℕ) < m + 1 := r.isLt
          have hRi : Rext (emb r) i = R r i' := by rw [hRext_lt hr_lt hi]; rfl
          have hRj : Rext (emb r) j = R r j' := by rw [hRext_lt hr_lt hj]; rfl
          rw [hRi, hRj, if_congr hle_iff rfl rfl]
          split_ifs with hle <;> [rw [hmin, ← relChar_initChar hm k r (min i' j')];
            rw [hmin, ← relChar_initChar hm k (min i' j') r]]
        · intro r _ hr
          have hge : ¬ (r : ℕ) < m + 1 := fun hlt ↦
            hr (Finset.mem_image.mpr ⟨⟨r, hlt⟩, Finset.mem_univ _, rfl⟩)
          have hne_ri : r ≠ i := fun e ↦ hge (e ▸ hi)
          rw [hRext_ge hge]
          simp [hne_ri]
      · have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
        simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : (r : ℕ) < m + 1
        · rw [hRext_lt_ge hr hj, mul_zero]
        · rw [hRext_ge hr]
          have hne_ri : r ≠ i := fun e ↦ hr (e ▸ hi)
          simp [hne_ri]
      · have hij : i ≠ j := fun e ↦ hi (e.symm ▸ hj)
        simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : (r : ℕ) < m + 1
        · rw [hRext_lt_ge hr hi, mul_zero, zero_mul]
        · rw [hRext_ge hr]
          have hne_rj : r ≠ j := fun e ↦ hr (e ▸ hj)
          have hRj : Rext r j = 0 := by rw [hRext_ge hr]; simp [hne_rj]
          rw [hRj, mul_zero]
      · by_cases hij : i = j
        · subst hij; rw [Finset.sum_eq_single i]
          · simp only [min_self, le_rfl, ↓reduceIte, relChar_self, hRext_ge hi, mul_one]
          · intro r _ hri
            by_cases hr : (r : ℕ) < m + 1
            · rw [hRext_lt_ge hr hi, mul_zero]
            · rw [hRext_ge hr]; simp [hri]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr : (r : ℕ) < m + 1
          · rw [hRext_lt_ge hr hi, mul_zero, zero_mul]
          · rw [hRext_ge hr, hRext_ge hr]
            by_cases hri : r = i
            · subst hri; simp [hij]
            · simp [hri]
  have hfirst : firstCols hm (G * Rext) = firstCols hm G * R := by
    ext r q; simp only [firstCols_apply, Matrix.mul_apply]
    let emb := Fin.castLE (Nat.succ_le_succ hm)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hRext_lt p.isLt q.isLt]; rfl
    · intro s _ hs
      have hge : ¬ (s : ℕ) < m + 1 := fun hlt ↦
        hs (Finset.mem_image.mpr ⟨⟨s, hlt⟩, Finset.mem_univ _, rfl⟩)
      have hne : s ≠ emb q := fun e ↦ hge (e ▸ q.isLt)
      have hs0 : Rext s (emb q) = 0 := by rw [hRext_ge hge]; simp [hne]
      rw [hs0, mul_zero]
  rw [← hfirst]
  exact (hG.mul hRext hk).isPlaneFrame_firstCols hm

/-- Right-frame reparameterization by an invertible matrix preserves `planeLocus`. -/
theorem planeLocus_mul_right_of_isUnit_det (k : Fin n → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : IsUnit R.det) : planeLocus k (X * R) = planeLocus k X := by
  ext p; simp only [mem_planeLocus_iff]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨R *ᵥ u, by simpa [Matrix.mulVec_mulVec] using hu, by simp [Matrix.mulVec_mulVec]⟩
  · rintro ⟨v, hv, rfl⟩
    have hmul : (X * R) *ᵥ (R⁻¹ *ᵥ v) = X *ᵥ v := by
      have hassoc : (X * R) *ᵥ (R⁻¹ *ᵥ v) = (X * (R * R⁻¹)) *ᵥ v := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
    exact ⟨R⁻¹ *ᵥ v, by rwa [hmul], by simp [hmul]⟩

/-- Right-frame reparameterization by internal generalized orthogonal matrices $R, S$ preserves
`|planeDot k X Y|`. -/
theorem abs_planeDot_mul_right_of_isGeneralizedOrthogonal {hm : m ≤ n} {k : Fin n → ℝ}
    (hk : IsCharTuple k) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    {R S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : IsGeneralizedOrthogonal (initChar hm k) R)
    (hS : IsGeneralizedOrthogonal (initChar hm k) S) :
    |planeDot k (X * R) (Y * S)| = |planeDot k X Y| := by
  have hR1 : |R.det| = 1 := by
    rcases sq_eq_one_iff.mp (hR.det_sq_eq_one (hk.initChar hm)) with h | h <;> simp [h]
  have hS1 : |S.det| = 1 := by
    rcases sq_eq_one_iff.mp (hS.det_sq_eq_one (hk.initChar hm)) with h | h <;> simp [h]
  rw [planeDot_mul_right, abs_mul, abs_mul, hR1, hS1, one_mul, one_mul]

/-- Right-frame reparameterization by internal generalized orthogonal matrices $R, S$ preserves
`planeCrossSq`. -/
theorem planeCrossSq_mul_right_of_isGeneralizedOrthogonal {hm : m ≤ n} {k : Fin n → ℝ}
    (hk : IsCharTuple k) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    {R S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : IsGeneralizedOrthogonal (initChar hm k) R)
    (hS : IsGeneralizedOrthogonal (initChar hm k) S) :
    planeCrossSq k (X * R) (Y * S) = planeCrossSq k X Y := by
  rw [planeCrossSq_mul_right, hR.det_sq_eq_one (hk.initChar hm),
    hS.det_sq_eq_one (hk.initChar hm), one_mul, one_mul]

/-- Right-frame reparameterization by internal generalized orthogonal matrices $R, S$ preserves
`planeCross`. -/
theorem planeCross_mul_right_of_isGeneralizedOrthogonal {hm : m ≤ n} {k : Fin n → ℝ}
    (hk : IsCharTuple k) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    {R S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : IsGeneralizedOrthogonal (initChar hm k) R)
    (hS : IsGeneralizedOrthogonal (initChar hm k) S) :
    planeCross k (X * R) (Y * S) = planeCross k X Y := by
  rw [planeCross_def, planeCross_def,
    planeCrossSq_mul_right_of_isGeneralizedOrthogonal hk X Y hR hS]

/-- Orientation-reversing frame reparameterization negating column `0` of a plane matrix $Y$. -/
def negColZero (Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  Y * Matrix.diagonal (Function.update (1 : Fin (m + 1) → ℝ) 0 (-1))

theorem negColZero_def (Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    negColZero Y = Y * Matrix.diagonal (Function.update (1 : Fin (m + 1) → ℝ) 0 (-1)) := by rfl

@[simp, grind =] theorem negColZero_apply (Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ)
    (r : Fin (n + 1)) (j : Fin (m + 1)) :
    negColZero Y r j = if j = 0 then -Y r j else Y r j := by
  rw [negColZero_def, Matrix.mul_diagonal, Function.update_apply, Pi.one_apply]
  split_ifs <;> ring

private lemma isGeneralizedOrthogonal_diag_negZero (k' : Fin m → ℝ) :
    IsGeneralizedOrthogonal k'
      (Matrix.diagonal (Function.update (1 : Fin (m + 1) → ℝ) 0 (-1))) := by
  rw [isGeneralizedOrthogonal_def]
  refine ⟨fun r j hrj _ ↦ Matrix.diagonal_apply_ne _ (ne_of_lt hrj), fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp only [min_self, le_rfl, ↓reduceIte, relChar_self, Matrix.diagonal_apply_eq, one_mul,
        Function.update_apply, Pi.one_apply]
      split_ifs <;> ring
    · intro r _ hri; simp [Matrix.diagonal_apply_ne _ hri]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri; simp [Matrix.diagonal_apply_ne _ hij]
    · simp [Matrix.diagonal_apply_ne _ hri]

private lemma det_diag_negZero :
    (Matrix.diagonal (Function.update (1 : Fin (m + 1) → ℝ) 0 (-1))).det = -1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_succ, Function.update_self]
  have hrest : (∏ i : Fin m, Function.update (1 : Fin (m + 1) → ℝ) 0 (-1) i.succ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [Fin.succ_ne_zero]
  rw [hrest, mul_one]

/-- Negating column `0` preserves `IsPlaneFrame`. -/
theorem IsPlaneFrame.negColZero {hm : m ≤ n} {k : Fin n → ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} (hY : IsPlaneFrame hm k Y) (hk : IsCharTuple k) :
    IsPlaneFrame hm k (negColZero Y) :=
  hY.mul_right hk (isGeneralizedOrthogonal_diag_negZero _)

/-- Negating column `0` preserves `planeLocus`. -/
@[simp, grind =] theorem planeLocus_negColZero (k : Fin n → ℝ)
    (Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeLocus k (negColZero Y) = planeLocus k Y :=
  planeLocus_mul_right_of_isUnit_det k Y (by rw [det_diag_negZero]; norm_num)

@[simp, grind =] theorem planeDot_negColZero_right (k : Fin n → ℝ)
    (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeDot k X (negColZero Y) = -planeDot k X Y := by
  rw [negColZero_def, ← Matrix.mul_one X, planeDot_mul_right, Matrix.mul_one,
    Matrix.det_one, one_mul, det_diag_negZero]; ring

@[simp, grind =] theorem planeCrossSq_negColZero_right (k : Fin n → ℝ)
    (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCrossSq k X (negColZero Y) = planeCrossSq k X Y := by
  rw [negColZero_def, ← Matrix.mul_one X, planeCrossSq_mul_right, Matrix.mul_one,
    Matrix.det_one, one_pow, one_mul, det_diag_negZero]; ring

@[simp, grind =] theorem planeCross_negColZero_right (k : Fin n → ℝ)
    (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    planeCross k X (negColZero Y) = planeCross k X Y := by
  rw [planeCross_def, planeCross_def, planeCrossSq_negColZero_right]

/-- When $k_{m+1} \le 0$ and `0 ≤ planeCrossSq k X Y`, either `0 < planeDot k X Y` or
`0 < planeDot k X (negColZero Y)` holds for any two plane frames $X, Y$. -/
theorem planeDot_pos_or_negColZero_pos_of_isPlaneFrame (hm : m < n) {k : Fin n → ℝ}
    (hk : IsCharTuple k) {X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ}
    (hX : IsPlaneFrame hm.le k X) (hY : IsPlaneFrame hm.le k Y)
    (hcross : 0 ≤ planeCrossSq k X Y) (hkm : k ⟨m, hm⟩ ≤ 0) :
    0 < planeDot k X Y ∨ 0 < planeDot k X (negColZero Y) := by
  have hlag := planeDot_sq_add_mul_planeCrossSq k X Y
  simp only [hm, ↓reduceDIte, hX.planeDot_self_eq_one hk, hY.planeDot_self_eq_one hk,
    mul_one] at hlag
  have hsq : 1 ≤ planeDot k X Y ^ 2 := by nlinarith
  have hne : planeDot k X Y ≠ 0 := fun h0 ↦ by rw [h0, sq, zero_mul] at hsq; linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr (by simp; linarith)
  · exact Or.inl hpos

/-- **Distance and angle realization (Equations (10)–(11))**: for $m < n$, a characteristic tuple
$k$, and plane frames $X, Y$ satisfying `0 ≤ planeCrossSq k X Y` and (when $k_{m+1} \le 0$)
`0 < planeDot k X Y`, there exists $\varphi \ge 0$ such that
$X \odot Y = C(k_{m+1}, \varphi)$ and $X \otimes Y = S(k_{m+1}, \varphi)$. -/
theorem exists_angle_of_isPlaneFrame (hm : m < n) {k : Fin n → ℝ} (hk : IsCharTuple k)
    {X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ} (hX : IsPlaneFrame hm.le k X)
    (hY : IsPlaneFrame hm.le k Y) (hcross : 0 ≤ planeCrossSq k X Y)
    (hpos : k ⟨m, hm⟩ ≤ 0 → 0 < planeDot k X Y) :
    ∃ φ : ℝ, 0 ≤ φ ∧
      planeDot k X Y = TauCeti.curvatureCosine (k ⟨m, hm⟩) φ ∧
      planeCross k X Y = TauCeti.curvatureSine (k ⟨m, hm⟩) φ := by
  set c := planeDot k X Y
  set s := planeCross k X Y
  have hs_nonneg : 0 ≤ s := by dsimp only [s]; rw [planeCross_def]; exact Real.sqrt_nonneg _
  have hlag := planeDot_sq_add_mul_planeCross_sq k hcross
  simp only [hm, ↓reduceDIte, hX.planeDot_self_eq_one hk, hY.planeDot_self_eq_one hk,
    mul_one] at hlag
  rcases isCharTuple_iff.mp hk ⟨m, hm⟩ with hkm | hkm | hkm
  · have hc_pos : 0 < c := hpos (by linarith)
    have hcs1 : c ^ 2 - s ^ 2 = 1 := by rw [hkm] at hlag; linarith
    have hc_ge1 : 1 ≤ c := by nlinarith [sq_nonneg s]
    have hsum_ge1 : 1 ≤ c + s := by linarith
    have hsum_pos : 0 < c + s := by linarith
    refine ⟨Real.log (c + s), Real.log_nonneg hsum_ge1, ?_, ?_⟩
    · rw [hkm, curvatureCosine_neg_one, Real.cosh_eq, Real.exp_log hsum_pos, Real.exp_neg,
        Real.exp_log hsum_pos]
      have hinv : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by linarith)
      rw [hinv]; ring
    · rw [hkm, curvatureSine_neg_one, Real.sinh_eq, Real.exp_log hsum_pos, Real.exp_neg,
        Real.exp_log hsum_pos]
      have hinv : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by linarith)
      rw [hinv]; ring
  · have hc_pos : 0 < c := hpos (le_of_eq hkm)
    have hc2 : c ^ 2 = 1 := by rw [hkm] at hlag; linarith
    have hc1 : c = 1 := (sq_eq_one_iff.mp hc2).resolve_right (by linarith)
    exact ⟨s, hs_nonneg, by rw [hkm, curvatureCosine_zero, hc1],
      by rw [hkm, curvatureSine_zero]⟩
  · have hcs1 : c ^ 2 + s ^ 2 = 1 := by rw [hkm] at hlag; linarith
    have hc_le1 : c ≤ 1 := by nlinarith [sq_nonneg s]
    have hc_ge_neg1 : -1 ≤ c := by nlinarith [sq_nonneg s]
    refine ⟨Real.arccos c, Real.arccos_nonneg c, ?_, ?_⟩
    · rw [hkm, curvatureCosine_one, Real.cos_arccos hc_ge_neg1 hc_le1]
    · rw [hkm, curvatureSine_one, Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith,
        Real.sqrt_sq hs_nonneg]

/-! ### Counterexamples for the missing $p = 0$ factor in printed Equations (8) and (9) -/

private def embFin2Fin3 : Fin 3 ≃ (Fin 2 ↪o Fin 3) where
  toFun
    | 0 => OrderEmbedding.ofStrictMono ![0, 1] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; decide)
    | 1 => OrderEmbedding.ofStrictMono ![0, 2] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; decide)
    | 2 => OrderEmbedding.ofStrictMono ![1, 2] (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; decide)
  invFun I := if (I 0 : ℕ) = 0 then (if (I 1 : ℕ) = 1 then 0 else 1) else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv I := by
    have hlt : (I 0 : ℕ) < (I 1 : ℕ) := I.strictMono (by decide)
    have h0 := (I 0).isLt; have h1 := (I 1).isLt
    rcases (by omega : ((I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = 1) ∨
        ((I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = 2) ∨ ((I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 2)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [ha, hb, ↓reduceIte]; ext p; fin_cases p <;> [exact ha.symm; exact hb.symm]
    · simp only [ha, hb, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      ext p; fin_cases p <;> [exact ha.symm; exact hb.symm]
    · simp only [ha, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      ext p; fin_cases p <;> [exact ha.symm; exact hb.symm]

private lemma planeMinor_embFin2Fin3 (X : Matrix (Fin 3) (Fin 2) ℝ) (i : Fin 3) :
    planeMinor X (embFin2Fin3 i) = pluckerVec2 X i := by
  fin_cases i <;>
    (rw [planeMinor_def, Matrix.det_fin_two]; simp [embFin2Fin3])

private lemma toLex_embFin2Fin3_lt_iff (i j : Fin 3) :
    toLex (embFin2Fin3 i : Fin 2 → Fin 3) < toLex (embFin2Fin3 j : Fin 2 → Fin 3) ↔ i < j := by
  fin_cases i <;> fin_cases j
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, fun q hq ↦ by
      have hq0 : q = 0 := Fin.ext (by omega); subst hq0; rfl, by decide⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, fun q hq ↦ absurd hq (Nat.not_lt_zero _), by decide⟩⟩
  · exact ⟨fun ⟨p, hp, hlt⟩ ↦ by
      exfalso; fin_cases p
      · exact absurd hlt (lt_irrefl _)
      · have := hp 0 (by decide); exact absurd hlt (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, fun q hq ↦ absurd hq (Nat.not_lt_zero _), by decide⟩⟩
  · exact ⟨fun ⟨p, hp, hlt⟩ ↦ by
      exfalso; fin_cases p
      · exact absurd hlt (by decide)
      · have := hp 0 (by decide); exact absurd this (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun ⟨p, hp, hlt⟩ ↦ by
      exfalso; fin_cases p
      · exact absurd hlt (by decide)
      · have := hp 0 (by decide); exact absurd this (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩


/-- The paper's printed Plücker weight $\prod_{p=1}^m \kappa(p, i_p)$, omitting the $p = 0$ factor
$K_{i_0}$ in printed Equation (8) (`main.tex` line 133). -/
def printedPlaneWeight (k : Fin n → ℝ) (I : Fin (m + 1) ↪o Fin (n + 1)) : ℝ :=
  ∏ p : Fin m, relChar k ⟨p.succ, Nat.lt_of_le_of_lt (orderEmb_id_le I p.succ) (I p.succ).isLt⟩
    (I p.succ)

theorem printedPlaneWeight_def (k : Fin n → ℝ) (I : Fin (m + 1) ↪o Fin (n + 1)) :
    printedPlaneWeight k I = ∏ p : Fin m,
      relChar k ⟨p.succ, Nat.lt_of_le_of_lt (orderEmb_id_le I p.succ) (I p.succ).isLt⟩
        (I p.succ) := by rfl

/-- The paper's printed plane dot product (printed Equation (8), `main.tex` line 133). -/
def printedPlaneDot (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  ∑ I : Fin (m + 1) ↪o Fin (n + 1), planeMinor X I * planeMinor Y I * printedPlaneWeight k I

theorem printedPlaneDot_def (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    printedPlaneDot k X Y =
      ∑ I : Fin (m + 1) ↪o Fin (n + 1),
        planeMinor X I * planeMinor Y I * printedPlaneWeight k I := by rfl

/-- Symbolically cancelled pair weight for the paper's printed Equation (9) (`main.tex` line 151),
indexing $p$ from $1$ to $m$. -/
def printedPlaneCrossWeight (hm : m < n) (k : Fin n → ℝ)
    (I J : Fin (m + 1) ↪o Fin (n + 1)) : ℝ :=
  if _ : 0 < m then
    (∏ p ∈ Finset.univ.filter (fun p : Fin m ↦ 0 < (p : ℕ)),
      relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
          (I p.castSucc) *
        relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
          (J p.castSucc)) *
      relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
      relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ (max (I (Fin.last m)) (J (Fin.last m)))
  else (k ⟨0, lt_of_le_of_lt (Nat.zero_le m) hm⟩)⁻¹

theorem printedPlaneCrossWeight_def (hm : m < n) (k : Fin n → ℝ)
    (I J : Fin (m + 1) ↪o Fin (n + 1)) :
    printedPlaneCrossWeight hm k I J = if _ : 0 < m then
      (∏ p ∈ Finset.univ.filter (fun p : Fin m ↦ 0 < (p : ℕ)),
        relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
            (I p.castSucc) *
          relChar k ⟨p, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans hm.le (Nat.le_succ n))⟩
            (J p.castSucc)) *
        relChar k ⟨m, Nat.lt_succ_of_le hm.le⟩ (min (I (Fin.last m)) (J (Fin.last m))) *
        relChar k ⟨m + 1, Nat.succ_lt_succ hm⟩ (max (I (Fin.last m)) (J (Fin.last m)))
    else (k ⟨0, lt_of_le_of_lt (Nat.zero_le m) hm⟩)⁻¹ := by rfl

/-- The paper's printed squared plane cross product (printed Equation (9), `main.tex` line 151). -/
def printedPlaneCrossSq (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) : ℝ := by
  classical
  exact if hm : m < n then
    ∑ I : Fin (m + 1) ↪o Fin (n + 1), ∑ J : Fin (m + 1) ↪o Fin (n + 1),
      if toLex (I : Fin (m + 1) → Fin (n + 1)) < toLex (J : Fin (m + 1) → Fin (n + 1)) then
        (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
          printedPlaneCrossWeight hm k I J
      else 0
  else 0

theorem printedPlaneCrossSq_def (k : Fin n → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    printedPlaneCrossSq k X Y = by
      classical
      exact if hm : m < n then
        ∑ I : Fin (m + 1) ↪o Fin (n + 1), ∑ J : Fin (m + 1) ↪o Fin (n + 1),
          if toLex (I : Fin (m + 1) → Fin (n + 1)) < toLex (J : Fin (m + 1) → Fin (n + 1)) then
            (planeMinor X I * planeMinor Y J - planeMinor X J * planeMinor Y I) ^ 2 *
              printedPlaneCrossWeight hm k I J
          else 0
      else 0 := by rfl

/-- Unit-rapidity hyperbolic boost in the hyperbolic plane $k = (-1, 1)$ ($n = 2$). -/
def hyperbolicBoost1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cosh 1, 0, Real.sinh 1], ![0, 1, 0], ![Real.sinh 1, 0, Real.cosh 1]]

theorem hyperbolicBoost1_def :
    hyperbolicBoost1 =
      Matrix.of ![![Real.cosh 1, 0, Real.sinh 1], ![0, 1, 0], ![Real.sinh 1, 0, Real.cosh 1]] := by
  rfl

/-- Rotated line frame at angle $1$ through the origin in the hyperbolic plane $k = (-1, 1)$. -/
def hyperbolicPlaneY₀ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, Real.cos 1], ![0, Real.sin 1]]

private lemma hyperbolicPlaneY₀_def :
    hyperbolicPlaneY₀ = Matrix.of ![![1, 0], ![0, Real.cos 1], ![0, Real.sin 1]] := by rfl

/-- `![-1, 1]` is a valid characteristic tuple for the hyperbolic plane. -/
theorem isCharTuple_hyperbolicPlane : IsCharTuple ![-1, (1 : ℝ)] := by
  rw [isCharTuple_iff]; intro i; fin_cases i <;> simp

/-- `hyperbolicBoost1` is generalized orthogonal with respect to $k = (-1, 1)$. -/
theorem isGeneralizedOrthogonal_hyperbolicBoost1 :
    IsGeneralizedOrthogonal ![-1, (1 : ℝ)] hyperbolicBoost1 := by
  rw [isGeneralizedOrthogonal_iff_of_ne_zero isCharTuple_hyperbolicPlane
    (fun u ↦ by fin_cases u <;> norm_num)]
  intro i j
  have hc : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.isValue, vecDot_def, cumChar_def, Fin.prod_univ_two, hyperbolicBoost1]
     rw [Fin.sum_univ_three]; norm_num)
  · nlinarith [hc]
  · ring
  · ring
  · nlinarith [hc]

/-- `hyperbolicPlaneY₀` is a valid line frame (`IsPlaneFrame`) in the hyperbolic plane. -/
theorem isPlaneFrame_hyperbolicPlaneY₀ :
    IsPlaneFrame (by decide : 1 ≤ 2) ![-1, (1 : ℝ)] hyperbolicPlaneY₀ := by
  rw [isPlaneFrame_def]
  refine ⟨fun r j _ h0 ↦ ?_, fun i j ↦ ?_⟩
  · exfalso; revert h0
    fin_cases r <;> fin_cases j <;> simp [relChar_def, Fin.prod_univ_two]
  · have hcs : Real.cos 1 ^ 2 + Real.sin 1 ^ 2 = 1 := Real.cos_sq_add_sin_sq 1
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.isValue, relChar_def, Fin.prod_univ_two, hyperbolicPlaneY₀]
       rw [Fin.sum_univ_three]; norm_num)
    nlinarith [hcs]

/-- Counterexample to printed Eq. (8) & Eq. (10): for the boosted line frame
`X = firstCols _ hyperbolicBoost1` in $k = (-1, 1)$, `printedPlaneDot ![-1, 1] X X ≠ 1`. -/
theorem printedPlaneDot_firstCols_hyperbolicBoost1_ne_one :
    let X := firstCols (by decide : 1 ≤ 2) hyperbolicBoost1
    printedPlaneDot ![-1, (1 : ℝ)] X X ≠ 1 := by
  intro X
  rw [printedPlaneDot_def, ← Equiv.sum_comp embFin2Fin3]
  have hX_eq : X = Matrix.of ![![Real.cosh 1, 0], ![0, 1], ![Real.sinh 1, 0]] := by
    ext r j; fin_cases r <;> fin_cases j <;> simp [X, firstCols_apply, hyperbolicBoost1]
  rw [hX_eq]
  simp only [Fin.sum_univ_three]
  rw [planeMinor_embFin2Fin3, planeMinor_embFin2Fin3, planeMinor_embFin2Fin3]
  simp only [printedPlaneWeight_def, Fin.prod_univ_one, relChar_def, Fin.prod_univ_two,
    embFin2Fin3, pluckerVec2_def]
  norm_num
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hch : 1 ≤ Real.cosh 1 := Real.one_le_cosh 1
  nlinarith

/-- Counterexample to transformation invariance of printed Eq. (8): `printedPlaneDot` is not
preserved by left-multiplication by `hyperbolicBoost1` in $k = (-1, 1)$. -/
theorem printedPlaneDot_hyperbolicBoost1_mul_ne :
    let X₀ := firstCols (by decide : 1 ≤ 2) (1 : Matrix (Fin 3) (Fin 3) ℝ)
    printedPlaneDot ![-1, (1 : ℝ)] (hyperbolicBoost1 * X₀) (hyperbolicBoost1 * X₀) ≠
      printedPlaneDot ![-1, (1 : ℝ)] X₀ X₀ := by
  intro X₀
  have hmul : hyperbolicBoost1 * X₀ = firstCols (by decide : 1 ≤ 2) hyperbolicBoost1 := by
    rw [← firstCols_mul, Matrix.mul_one]
  have hX₀_eq : X₀ = Matrix.of ![![1, (0 : ℝ)], ![0, 1], ![0, 0]] := by
    ext r j; fin_cases r <;> fin_cases j <;> simp [X₀, firstCols_apply, Matrix.one_apply]
  have hX₀ : printedPlaneDot ![-1, (1 : ℝ)] X₀ X₀ = 1 := by
    rw [hX₀_eq, printedPlaneDot_def, ← Equiv.sum_comp embFin2Fin3]
    simp only [Fin.sum_univ_three]
    rw [planeMinor_embFin2Fin3, planeMinor_embFin2Fin3, planeMinor_embFin2Fin3]
    simp only [printedPlaneWeight_def, Fin.prod_univ_one, relChar_def, Fin.prod_univ_two,
      embFin2Fin3, pluckerVec2_def]
    norm_num
  rw [hmul, hX₀]
  exact printedPlaneDot_firstCols_hyperbolicBoost1_ne_one

/-- Counterexample to transformation invariance of printed Eq. (9): `printedPlaneCrossSq` on
`firstCols _ 1` and `hyperbolicPlaneY₀` is not preserved under `hyperbolicBoost1` in
$k = (-1, 1)$. -/
theorem printedPlaneCrossSq_hyperbolicBoost1_mul_ne :
    let X₀ := firstCols (by decide : 1 ≤ 2) (1 : Matrix (Fin 3) (Fin 3) ℝ)
    printedPlaneCrossSq ![-1, (1 : ℝ)]
        (hyperbolicBoost1 * X₀) (hyperbolicBoost1 * hyperbolicPlaneY₀) ≠
      printedPlaneCrossSq ![-1, (1 : ℝ)] X₀ hyperbolicPlaneY₀ := by
  intro X₀
  have hflt : (Finset.univ.filter fun p : Fin 1 ↦ 0 < (p : ℕ)) = ∅ := by ext p; fin_cases p; simp
  have hX₀_eq : X₀ = Matrix.of ![![1, (0 : ℝ)], ![0, 1], ![0, 0]] := by
    ext r j; fin_cases r <;> fin_cases j <;> simp [X₀, firstCols_apply, Matrix.one_apply]
  rw [hX₀_eq]
  have hrhs : printedPlaneCrossSq ![-1, (1 : ℝ)] (Matrix.of ![![1, (0 : ℝ)], ![0, 1], ![0, 0]])
      hyperbolicPlaneY₀ = Real.sin 1 ^ 2 := by
    rw [printedPlaneCrossSq_def, dite_eq_left_of_eq_true (eq_true (by decide : 1 < 2)),
      ← Equiv.sum_comp embFin2Fin3]
    simp_rw [← Equiv.sum_comp embFin2Fin3, if_congr (toLex_embFin2Fin3_lt_iff _ _) rfl rfl,
      planeMinor_embFin2Fin3]
    simp only [Fin.sum_univ_three, printedPlaneCrossWeight_def,
      dite_eq_left_of_eq_true (eq_true (by decide : 0 < 1)),
      hflt, Finset.prod_empty, relChar_def, Fin.prod_univ_two, embFin2Fin3, pluckerVec2_def,
      hyperbolicPlaneY₀]
    norm_num
  have hlhs : printedPlaneCrossSq ![-1, (1 : ℝ)]
      (hyperbolicBoost1 * Matrix.of ![![1, (0 : ℝ)], ![0, 1], ![0, 0]])
      (hyperbolicBoost1 * hyperbolicPlaneY₀) =
      Real.sin 1 ^ 2 * (Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2) := by
    have hBX : hyperbolicBoost1 * Matrix.of ![![1, (0 : ℝ)], ![0, 1], ![0, 0]] =
        Matrix.of ![![Real.cosh 1, 0], ![0, 1], ![Real.sinh 1, 0]] := by
      ext r j; fin_cases r <;> fin_cases j <;>
        simp [hyperbolicBoost1, Matrix.mul_apply, Fin.sum_univ_three]
    have hBY : hyperbolicBoost1 * hyperbolicPlaneY₀ =
        Matrix.of ![![Real.cosh 1, Real.sinh 1 * Real.sin 1],
                    ![0, Real.cos 1],
                    ![Real.sinh 1, Real.cosh 1 * Real.sin 1]] := by
      ext r j; fin_cases r <;> fin_cases j <;>
        simp [hyperbolicBoost1, hyperbolicPlaneY₀, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hBX, hBY]
    rw [printedPlaneCrossSq_def, dite_eq_left_of_eq_true (eq_true (by decide : 1 < 2)),
      ← Equiv.sum_comp embFin2Fin3]
    simp_rw [← Equiv.sum_comp embFin2Fin3, if_congr (toLex_embFin2Fin3_lt_iff _ _) rfl rfl,
      planeMinor_embFin2Fin3]
    simp only [Fin.sum_univ_three, printedPlaneCrossWeight_def,
      dite_eq_left_of_eq_true (eq_true (by decide : 0 < 1)),
      hflt, Finset.prod_empty, relChar_def, Fin.prod_univ_two, embFin2Fin3, pluckerVec2_def]
    have hc : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
    have h1 : Real.cosh 1 * (Real.cosh 1 * Real.sin 1) -
        Real.sinh 1 * Real.sin 1 * Real.sinh 1 = Real.sin 1 := by
      calc Real.cosh 1 * (Real.cosh 1 * Real.sin 1) - Real.sinh 1 * Real.sin 1 * Real.sinh 1
          = Real.sin 1 * (Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2) := by ring
        _ = Real.sin 1 := by rw [hc, mul_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [h1]
    ring
  rw [hlhs, hrhs]
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hch : 1 ≤ Real.cosh 1 := Real.one_le_cosh 1
  have hgt1 : 1 < Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by nlinarith
  nlinarith [sq_pos_of_pos hsin]

/-- By contrast, repaired `planeDot` and `planeCrossSq` ARE invariant under `hyperbolicBoost1`. -/
theorem planeDot_and_planeCrossSq_hyperbolicBoost1_mul_eq :
    let X₀ := firstCols (by decide : 1 ≤ 2) (1 : Matrix (Fin 3) (Fin 3) ℝ)
    planeDot ![-1, (1 : ℝ)] (hyperbolicBoost1 * X₀) (hyperbolicBoost1 * X₀) =
        planeDot ![-1, (1 : ℝ)] X₀ X₀ ∧
      planeCrossSq ![-1, (1 : ℝ)]
          (hyperbolicBoost1 * X₀) (hyperbolicBoost1 * hyperbolicPlaneY₀) =
        planeCrossSq ![-1, (1 : ℝ)] X₀ hyperbolicPlaneY₀ :=
  ⟨isGeneralizedOrthogonal_hyperbolicBoost1.planeDot_mul isCharTuple_hyperbolicPlane _ _,
   isGeneralizedOrthogonal_hyperbolicBoost1.planeCrossSq_mul isCharTuple_hyperbolicPlane _ _⟩

end Papers.arxiv_1011_0706

end

end
