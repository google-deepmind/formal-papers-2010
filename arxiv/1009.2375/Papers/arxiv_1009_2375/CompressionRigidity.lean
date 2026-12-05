module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.TupleCompression
public import Papers.arxiv_1009_2375.OneDimLovasz

/-!
# Backward Product Rigidity of Colex Compression and Monotone Shadow Indexing

This module proves backward product rigidity for colexicographic compression
(`tupleCompression_rigidity_exists`, extending Lemma 2 `\label{compression_lemma}`) and Lemma 3
(`\label{lemma_monotone_shadow}` in its repaired monotone-closure form) for Boris Bukh's
multidimensional Kruskal–Katona theorem (`arXiv:1009.2375v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1009.2375».tupleCompression_rigidity_exists`: compression to a colex-monotone
  family with backward product rigidity when `2 ≤ r ≤ t` and
  `#(tupleShadow ℱ) = (t.choose (r - 1)) ^ d`.
- `Papers.«arxiv-1009.2375».IsTupleColexMonotone.tupleShadow`: the shadow of a colex-monotone
  `r`-uniform family is colex-monotone `(r - 1)`-uniform.
- `Papers.«arxiv-1009.2375».tupleColexRanks_tupleShadow_eq_pnatMclos`,
  `tupleColexRanks_tupleShadow_eq_pnatMclos_pnatExtr`, `pnatExtr_tupleColexRanks_tupleShadow`:
  monotone-closure and extreme-point characterizations of `ind_{r-1}(∂ ℱ)` under `KK_r` (`1 ≤ r`).

## Source correspondence & formalization notes

From `kkmultidim.tex` (`arXiv:1009.2375v2`): Lemma 2
(`\label{compression_lemma}`, `\label{compression_lemma_proof}`), Theorem 1 product rigidity
(`\label{main_theorem}`), and repaired Lemma 3 (`\label{lemma_monotone_shadow}`,
`\label{lemma_monotone_shadow_proof}`). In `kkmultidim.tex` line 167,
`\extr \ind_{r-1}(\partial \mathcal{F}) = KK_r(\extr \ind_r(\mathcal{F}))` fails for `2 ≤ r`,
`2 ≤ d` because `KK_r` is non-decreasing rather than strictly increasing; the sharp statement is
`\ind_{r-1}(\partial \mathcal{F}) = \mclos(KK_r(\extr \ind_r(\mathcal{F})))`.
-/

public section

namespace Papers.arxiv_1009_2375

open Finset
open scoped FinsetFamily

/-! ### 1. Backward Product Rigidity of Colexicographic Compression -/

section CompressionRigidity

private lemma tuplePowersetCard_johnson_connected {α : Type*} {d r : ℕ}
    (hr : 1 ≤ r) {Z : Fin d → Finset α} (F : (Fin d → Finset α) → Finset α)
    (hswap : ∀ ⦃S : Fin d → Finset α⦄ ⦃i : Fin d⦄ ⦃B : Finset α⦄,
      S ∈ tuplePowersetCard r Z → B ∈ (Z i).powersetCard r →
      (∃ U ∈ (Z i).powersetCard (r - 1), U ⊆ S i ∧ U ⊆ B) →
      F S = F (Function.update S i B))
    {S₁ S₂ : Fin d → Finset α} (hS₁ : S₁ ∈ tuplePowersetCard r Z)
    (hS₂ : S₂ ∈ tuplePowersetCard r Z) : F S₁ = F S₂ := by
  classical
  have hone_coord : ∀ ⦃S : Fin d → Finset α⦄ ⦃i : Fin d⦄ ⦃B : Finset α⦄,
      S ∈ tuplePowersetCard r Z → B ∈ (Z i).powersetCard r → F S = F (Function.update S i B) := by
    intro S i B hS hB
    have hstep : ∀ (k : ℕ) (A : Finset α), A ∈ (Z i).powersetCard r → #(A \ B) = k →
        F (Function.update S i A) = F (Function.update S i B) := by
      intro k
      induction k with
      | zero =>
        intro A hA hcard
        have hsub : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcard)
        have heq : A = B := eq_of_subset_of_card_le hsub
          (by rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2])
        rw [heq]
      | succ k ih =>
        intro A hA hcard
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(A \ B))
        obtain ⟨haA, haB⟩ := mem_sdiff.mp ha
        have hcard_eq : #A = #B := by rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
        have hBA_pos : 0 < #(B \ A) := by
          have h1 := card_sdiff_add_card_inter A B
          have h2 := card_sdiff_add_card_inter B A
          rw [inter_comm] at h2; omega
        obtain ⟨b, hb⟩ := card_pos.mp hBA_pos
        obtain ⟨hbB, hbA⟩ := mem_sdiff.mp hb
        let C : Finset α := insert b (A.erase a)
        have hb_erase : b ∉ A.erase a := mt mem_of_mem_erase hbA
        have hC_sub : C ⊆ Z i := insert_subset_iff.mpr
          ⟨(mem_powersetCard.mp hB).1 hbB, (erase_subset a A).trans (mem_powersetCard.mp hA).1⟩
        have hC_card : #C = r := by
          rw [card_insert_of_notMem hb_erase, card_erase_of_mem haA, (mem_powersetCard.mp hA).2]
          omega
        have hC_mem : C ∈ (Z i).powersetCard r := mem_powersetCard.mpr ⟨hC_sub, hC_card⟩
        have hS_upA : Function.update S i A ∈ tuplePowersetCard r Z :=
          mem_tuplePowersetCard.mpr fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa using mem_powersetCard.mp hA
            · simp [Function.update_of_ne hji, mem_tuplePowersetCard.mp hS j]
        have hU_mem : A.erase a ∈ (Z i).powersetCard (r - 1) :=
          mem_powersetCard.mpr ⟨(erase_subset a A).trans (mem_powersetCard.mp hA).1,
            by rw [card_erase_of_mem haA, (mem_powersetCard.mp hA).2]⟩
        have hstep1 : F (Function.update S i A) = F (Function.update S i C) := by
          have h := hswap hS_upA hC_mem
            ⟨A.erase a, hU_mem, by simp [erase_subset], subset_insert b _⟩
          simpa [Function.update_idem] using h
        have hCB_card : #(C \ B) = k := by
          have hCB_eq : C \ B = (A \ B).erase a := by
            ext x; simp only [C, mem_sdiff, mem_insert, mem_erase]
            refine ⟨fun ⟨h, hxB⟩ ↦ h.elim (fun heq ↦ (hxB (heq ▸ hbB)).elim)
              fun ⟨hne, hxA⟩ ↦ ⟨hne, hxA, hxB⟩,
              fun ⟨hne, hxA, hxB⟩ ↦ ⟨Or.inr ⟨hne, hxA⟩, hxB⟩⟩
          rw [hCB_eq, card_erase_of_mem ha, hcard, Nat.add_sub_cancel]
        exact hstep1.trans (ih C hC_mem hCB_card)
    have hSi_mem : S i ∈ (Z i).powersetCard r :=
      mem_powersetCard.mpr (mem_tuplePowersetCard.mp hS i)
    simpa [Function.update_eq_self] using hstep #(S i \ B) (S i) hSi_mem rfl
  have hprefix : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ T ∈ tuplePowersetCard r Z,
        (∀ j : Fin d, j.val < k → T j = S₂ j) ∧
        (∀ j : Fin d, k ≤ j.val → T j = S₁ j) ∧ F S₁ = F T := by
    intro k hk
    induction k with
    | zero => exact ⟨S₁, hS₁, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ _ ↦ rfl, rfl⟩
    | succ k ih =>
      obtain ⟨T, hT, hlt, hge, hFT⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin d := ⟨k, hk⟩
      have hS₂i₀ : S₂ i₀ ∈ (Z i₀).powersetCard r :=
        mem_powersetCard.mpr (mem_tuplePowersetCard.mp hS₂ i₀)
      have hstep := hone_coord hT hS₂i₀
      refine ⟨Function.update T i₀ (S₂ i₀), mem_tuplePowersetCard.mpr fun j ↦ ?_,
        fun j hj ↦ ?_, fun j hj ↦ ?_, hFT.trans hstep⟩
      · by_cases hji : j = i₀
        · subst hji; simpa using mem_tuplePowersetCard.mp hS₂ i₀
        · simp [Function.update_of_ne hji, mem_tuplePowersetCard.mp hT j]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · rw [Function.update_of_ne (Fin.ne_of_val_ne hj_lt.ne)]; exact hlt j hj_lt
        · have hji : j = i₀ := Fin.ext hj_eq
          subst hji; simp
      · have hne : j ≠ i₀ := Fin.ne_of_val_ne (by change (j : ℕ) ≠ k; omega)
        rw [Function.update_of_ne hne]
        exact hge j (Nat.le_of_succ_le hj)
  obtain ⟨T, -, hT_eq, -, hFT⟩ := hprefix d le_rfl
  have heq : T = S₂ := funext fun j ↦ hT_eq j j.isLt
  rwa [heq] at hFT

private lemma backward_product_rigidity_step {n d r t : ℕ} (hr : 2 ≤ r) (hrt : r ≤ t)
    (i : Fin d) {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r)
    (hshad : #(tupleShadow ℱ) = (t.choose (r - 1)) ^ d)
    {Z : Fin d → Finset (Fin n)} (hZt : ∀ j : Fin d, #(Z j) = t)
    (hcomp : coordCompress r i ℱ = tuplePowersetCard r Z) :
    ∃ Y : Fin d → Finset (Fin n), (∀ j : Fin d, #(Y j) = t) ∧ ℱ = tuplePowersetCard r Y := by
  have hr1 : 1 ≤ r := by omega
  have hZ_ge : ∀ j : Fin d, r ≤ #(Z j) := fun j ↦ (hZt j).symm ▸ hrt
  have hshad_comp : #(tupleShadow (coordCompress r i ℱ)) = (t.choose (r - 1)) ^ d := by
    rw [hcomp, card_tupleShadow_tuplePowersetCard hr1 hZ_ge]; simp [hZt]
  let baseC := (tupleShadow (coordCompress r i ℱ)).image (fun T ↦ Function.update T i ∅)
  let baseF := (tupleShadow ℱ).image (fun T ↦ Function.update T i ∅)
  have hbase_sub : baseC ⊆ baseF := image_update_empty_tupleShadow_subset i hℱ
  have hsec_eq_all : ∀ U' ∈ baseC,
      #(coordSection (tupleShadow (coordCompress r i ℱ)) i U') =
        #(coordSection (tupleShadow ℱ) i U') := by
    have hsum1 :
        ∑ U' ∈ baseC, #(coordSection (tupleShadow (coordCompress r i ℱ)) i U') =
          ∑ U' ∈ baseC, #(coordSection (tupleShadow ℱ) i U') := by
      refine le_antisymm (sum_le_sum fun U' _ ↦
        card_coordSection_tupleShadow_coordCompress_le i hℱ U') ?_
      have hsum_eq :
          ∑ U' ∈ baseC, #(coordSection (tupleShadow (coordCompress r i ℱ)) i U') =
            ∑ U' ∈ baseF, #(coordSection (tupleShadow ℱ) i U') := by
        rw [← card_eq_sum_coordSection (tupleShadow (coordCompress r i ℱ)) i,
          ← card_eq_sum_coordSection (tupleShadow ℱ) i, hshad_comp, hshad]
      rw [hsum_eq]
      exact sum_le_sum_of_subset hbase_sub
    intro U' hU'
    by_contra hne
    have hlt : #(coordSection (tupleShadow (coordCompress r i ℱ)) i U') <
        #(coordSection (tupleShadow ℱ) i U') :=
      lt_of_le_of_ne (card_coordSection_tupleShadow_coordCompress_le i hℱ U') hne
    exact (sum_lt_sum (fun V _ ↦ card_coordSection_tupleShadow_coordCompress_le i hℱ V)
      ⟨U', hU', hlt⟩).ne hsum1
  have hZ_pow_r : ∀ j : Fin d, ((Z j).powersetCard r).Nonempty := fun j ↦ by
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (hZ_ge j)
    exact ⟨A, mem_powersetCard.mpr ⟨hAsub, hAcard⟩⟩
  have hZ_pow_pred : ∀ j : Fin d, ((Z j).powersetCard (r - 1)).Nonempty := fun j ↦ by
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq ((Nat.sub_le r 1).trans (hZ_ge j))
    exact ⟨A, mem_powersetCard.mpr ⟨hAsub, hAcard⟩⟩
  have hsec_eq_of_valid : ∀ (S : Fin d → Finset (Fin n)),
      (∀ j ≠ i, S j ∈ (Z j).powersetCard r) →
      ∃ Y_S : Finset (Fin n), #Y_S = t ∧ coordSection ℱ i S = Y_S.powersetCard r ∧
        ∀ (U' : Fin d → Finset (Fin n)),
          (∀ j ≠ i, U' j ∈ ∂ ({S j} : Finset (Finset (Fin n)))) →
          coordSection (tupleShadow ℱ) i U' = Y_S.powersetCard (r - 1) := by
    intro S hS
    have hcomp_sec : coordSection (coordCompress r i ℱ) i S = (Z i).powersetCard r := by
      ext A
      rw [mem_coordSection, hcomp, mem_tuplePowersetCard, mem_powersetCard]
      constructor
      · intro h; simpa using h i
      · rintro ⟨hAZ, hAc⟩ j
        by_cases hji : j = i
        · subst hji; simpa using ⟨hAZ, hAc⟩
        · simpa [Function.update_of_ne hji] using mem_powersetCard.mp (hS j hji)
    have hcard_sec : #(coordSection ℱ i S) = t.choose r := by
      have h1 := congrArg card (coordSection_coordCompress (r := r) i ℱ S)
      rw [hcomp_sec, card_powersetCard, hZt i,
        card_colexInitSeg_of_le (card_coordSection_le_choose hℱ i S)] at h1
      exact h1.symm
    have hU'_exists : ∀ j ≠ i,
        ∃ B ∈ (Z j).powersetCard (r - 1), B ∈ ∂ ({S j} : Finset (Finset (Fin n))) := by
      intro j hj
      have hSj := mem_powersetCard.mp (hS j hj)
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hSj.2]; omega : 0 < #(S j))
      refine ⟨(S j).erase x, mem_powersetCard.mpr ⟨(erase_subset x (S j)).trans hSj.1,
        by rw [card_erase_of_mem hx, hSj.2]⟩,
        mem_shadow_iff.mpr ⟨S j, mem_singleton_self _, x, hx, rfl⟩⟩
    choose U₀ _ hU₀_shad using hU'_exists
    let U'₀ : Fin d → Finset (Fin n) := fun j ↦ if h : j = i then ∅ else U₀ j h
    have hU'_bound : ∀ (U' : Fin d → Finset (Fin n)),
        (∀ j ≠ i, U' j ∈ ∂ ({S j} : Finset (Finset (Fin n)))) →
        #(coordSection (tupleShadow ℱ) i U') = t.choose (r - 1) ∧
          ∂ (coordSection ℱ i S) ⊆ coordSection (tupleShadow ℱ) i U' := fun U' hU' ↦ by
      have hU'Z : ∀ j ≠ i, U' j ∈ (Z j).powersetCard (r - 1) := fun j hj ↦ by
        obtain ⟨_, hmem, x, hx, heq⟩ := mem_shadow_iff.mp (hU' j hj)
        rw [mem_singleton.mp hmem] at hx heq
        have hSj := mem_powersetCard.mp (hS j hj)
        exact mem_powersetCard.mpr ⟨heq ▸ (erase_subset x (S j)).trans hSj.1,
          by rw [← heq, card_erase_of_mem hx, hSj.2]⟩
      obtain ⟨B₀, hB₀⟩ := hZ_pow_pred i
      have hbase_mem : Function.update U' i ∅ ∈ baseC := by
        refine mem_image.mpr ⟨Function.update U' i B₀, ?_, funext fun j ↦
          if hji : j = i then by subst hji; simp else by simp [hji]⟩
        rw [hcomp, tupleShadow_tuplePowersetCard hr1 hZ_ge, mem_tuplePowersetCard]
        intro j
        by_cases hji : j = i
        · subst hji; simpa using mem_powersetCard.mp hB₀
        · simpa [Function.update_of_ne hji] using mem_powersetCard.mp (hU'Z j hji)
      have hshad_comp_sec :
          coordSection (tupleShadow (coordCompress r i ℱ)) i (Function.update U' i ∅) =
            (Z i).powersetCard (r - 1) := by
        ext B
        rw [mem_coordSection, hcomp, tupleShadow_tuplePowersetCard hr1 hZ_ge,
          mem_tuplePowersetCard, mem_powersetCard]
        refine ⟨fun h ↦ by simpa using h i, fun ⟨hBZ, hBc⟩ j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simpa using ⟨hBZ, hBc⟩
        · simpa [Function.update_of_ne hji] using mem_powersetCard.mp (hU'Z j hji)
      have hcard_U' : #(coordSection (tupleShadow ℱ) i U') = t.choose (r - 1) := by
        have heq := hsec_eq_all (Function.update U' i ∅) hbase_mem
        rwa [hshad_comp_sec, card_powersetCard, hZt i,
          coordSection_congr fun j hj ↦ Function.update_of_ne hj ∅ U', eq_comm] at heq
      refine ⟨hcard_U', fun B hB ↦ mem_coordSection_tupleShadow_iff.mpr ?_⟩
      refine ⟨Function.update S i ∅, Function.update_self i ∅ S, fun j hj ↦ ?_, ?_⟩
      · simpa [Function.update_of_ne hj] using hU' j hj
      · rwa [coordSection_congr fun j hj ↦ Function.update_of_ne hj ∅ S]
    obtain ⟨hcard_U'₀, hsub_U'₀⟩ := hU'_bound U'₀ fun j hj ↦ by simp [U'₀, hj, hU₀_shad j hj]
    have hℱS_sz : (coordSection ℱ i S : Set (Finset (Fin n))).Sized r := fun A hA ↦ by
      simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hA) i
    have hlov := choose_pred_le_card_shadow hr1 (by exact_mod_cast hrt : (r : ℝ) ≤ (t : ℝ))
      hℱS_sz (by rw [Ring.choose_natCast, hcard_sec])
    rw [Ring.choose_natCast] at hlov
    have hshad_eq : #(∂ (coordSection ℱ i S)) = t.choose (r - 1) :=
      le_antisymm ((card_le_card hsub_U'₀).trans_eq hcard_U'₀) (by exact_mod_cast hlov)
    obtain ⟨Y_S, hY_S_card, hℱS_pow⟩ :=
      exists_eq_powersetCard_of_card_shadow_eq hr1 hrt hℱS_sz hcard_sec hshad_eq
    refine ⟨Y_S, hY_S_card, hℱS_pow, fun U' hU' ↦ ?_⟩
    obtain ⟨hcard_U', hsub_U'⟩ := hU'_bound U' hU'
    have hpow_shad : ∂ (coordSection ℱ i S) = Y_S.powersetCard (r - 1) := by
      rw [hℱS_pow, shadow_powersetCard hr1 (hY_S_card.symm ▸ hrt)]
    have heq : ∂ (coordSection ℱ i S) = coordSection (tupleShadow ℱ) i U' :=
      eq_of_subset_of_card_le hsub_U' (by rw [hshad_eq, hcard_U'])
    rw [← heq, hpow_shad]
  let F : (Fin d → Finset (Fin n)) → Finset (Fin n) := fun S ↦ (∂ (coordSection ℱ i S)).biUnion id
  have hbiUnion_pow : ∀ (Y_S : Finset (Fin n)), #Y_S = t →
      (Y_S.powersetCard (r - 1)).biUnion id = Y_S := fun Y_S hYt ↦ by
    ext x; rw [mem_biUnion]
    refine ⟨fun ⟨B, hB, hxB⟩ ↦ (mem_powersetCard.mp hB).1 hxB, fun hxY ↦ ?_⟩
    obtain ⟨C, hCsub, hCcard⟩ :=
      exists_subset_card_eq (by rw [card_erase_of_mem hxY, hYt]; omega : r - 2 ≤ #(Y_S.erase x))
    refine ⟨insert x C, mem_powersetCard.mpr ⟨insert_subset_iff.mpr
      ⟨hxY, hCsub.trans (erase_subset _ _)⟩, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem fun hx ↦ (notMem_erase x Y_S) (hCsub hx), hCcard]; omega
  have hF_eq : ∀ {S : Fin d → Finset (Fin n)}, S ∈ tuplePowersetCard r Z →
      ∃ Y_S : Finset (Fin n), #Y_S = t ∧ coordSection ℱ i S = Y_S.powersetCard r ∧ F S = Y_S := by
    intro S hS
    obtain ⟨Y_S, hYt, hpow, _⟩ := hsec_eq_of_valid S fun j _ ↦
      mem_powersetCard.mpr (mem_tuplePowersetCard.mp hS j)
    refine ⟨Y_S, hYt, hpow, ?_⟩
    change (∂ (coordSection ℱ i S)).biUnion id = Y_S
    rw [hpow, shadow_powersetCard hr1 (hYt.symm ▸ hrt), hbiUnion_pow Y_S hYt]
  have hF_const : ∀ ⦃S₁ S₂ : Fin d → Finset (Fin n)⦄,
      S₁ ∈ tuplePowersetCard r Z → S₂ ∈ tuplePowersetCard r Z → F S₁ = F S₂ := by
    intro S₁ S₂ hS₁ hS₂
    refine tuplePowersetCard_johnson_connected (Z := Z) hr1 F (fun S j B hS hB hU ↦ ?_) hS₁ hS₂
    obtain ⟨U, hU, hUS, hUB⟩ := hU
    by_cases hji : j = i
    · subst hji
      simp only [F]
      rw [coordSection_congr (ℱ := ℱ) fun k hk ↦ (Function.update_of_ne hk B S).symm]
    · have hU_shadow_of : ∀ {A : Finset (Fin n)}, #A = r → U ⊆ A →
          U ∈ ∂ ({A} : Finset (Finset (Fin n))) := fun {A} hAr hUA ↦ by
        have hdiff : #(A \ U) = 1 := by
          rw [card_sdiff_of_subset hUA, hAr, (mem_powersetCard.mp hU).2]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hU_erase : U = A.erase x := by
          ext y; simp only [mem_erase]
          refine ⟨fun hy ↦ ⟨fun hxy ↦ (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2 (hxy ▸ hy),
              hUA hy⟩, fun ⟨hyx, hyA⟩ ↦ by_contra fun hyU ↦
              hyx (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hyA, hyU⟩))⟩
        exact mem_shadow_iff.mpr
          ⟨A, mem_singleton_self _, x, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1, hU_erase.symm⟩
      have hU_eq_S := hU_shadow_of (mem_tuplePowersetCard.mp hS j).2 hUS
      have hU_eq_B := hU_shadow_of (mem_powersetCard.mp hB).2 hUB
      have hother : ∀ k : Fin d, ∃ C ∈ ∂ ({S k} : Finset (Finset (Fin n))), True := fun k ↦ by
        have hk : 0 < #(S k) := by rw [(mem_tuplePowersetCard.mp hS k).2]; omega
        obtain ⟨x, hx⟩ := card_pos.mp hk
        exact ⟨(S k).erase x, mem_shadow_iff.mpr ⟨S k, mem_singleton_self _, x, hx, rfl⟩, trivial⟩
      choose V hV _ using hother
      let U' : Fin d → Finset (Fin n) := Function.update V j U
      have hU'S : ∀ k ≠ i, U' k ∈ ∂ ({S k} : Finset (Finset (Fin n))) := fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa [U'] using hU_eq_S
        · simpa [U', Function.update_of_ne hkj] using hV k
      have hU'B : ∀ k ≠ i, U' k ∈ ∂ ({Function.update S j B k} : Finset (Finset (Fin n))) :=
        fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa [U'] using hU_eq_B
        · simpa [U', Function.update_of_ne hkj] using hV k
      obtain ⟨Y₁, hY₁t, hpow₁, hshad₁⟩ := hsec_eq_of_valid S fun k _ ↦
        mem_powersetCard.mpr (mem_tuplePowersetCard.mp hS k)
      obtain ⟨Y₂, hY₂t, hpow₂, hshad₂⟩ := hsec_eq_of_valid (Function.update S j B) fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using hB
        · simp [Function.update_of_ne hkj, mem_tuplePowersetCard.mp hS k]
      have hY_eq : Y₁ = Y₂ := by
        have hbu := congrArg (fun 𝒜 ↦ 𝒜.biUnion id) ((hshad₁ U' hU'S).symm.trans (hshad₂ U' hU'B))
        rwa [hbiUnion_pow Y₁ hY₁t, hbiUnion_pow Y₂ hY₂t] at hbu
      have hFS_eq_Y₁ : F S = Y₁ := by
        change (∂ (coordSection ℱ i S)).biUnion id = Y₁
        rw [hpow₁, shadow_powersetCard hr1 (hY₁t.symm ▸ hrt), hbiUnion_pow Y₁ hY₁t]
      have hFSB_eq_Y₂ : F (Function.update S j B) = Y₂ := by
        change (∂ (coordSection ℱ i (Function.update S j B))).biUnion id = Y₂
        rw [hpow₂, shadow_powersetCard hr1 (hY₂t.symm ▸ hrt), hbiUnion_pow Y₂ hY₂t]
      rw [hFS_eq_Y₁, hFSB_eq_Y₂, hY_eq]
  choose S_rep hS_rep using hZ_pow_r
  have hS₀_mem : S_rep ∈ tuplePowersetCard r Z :=
    mem_tuplePowersetCard.mpr fun k ↦ mem_powersetCard.mp (hS_rep k)
  obtain ⟨Y₀, hY₀t, _, hFS₀⟩ := hF_eq hS₀_mem
  refine ⟨Function.update Z i Y₀, fun k ↦
    if hki : k = i then by subst hki; simpa using hY₀t else by simp [hki, hZt k], ?_⟩
  ext T; rw [mem_tuplePowersetCard]
  by_cases hvalid : ∀ j ≠ i, T j ∈ (Z j).powersetCard r
  · let T' := Function.update T i (S_rep i)
    have hT'_mem : T' ∈ tuplePowersetCard r Z := mem_tuplePowersetCard.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [T'] using mem_powersetCard.mp (hS_rep j)
      · simpa [T', Function.update_of_ne hji] using mem_powersetCard.mp (hvalid j hji)
    obtain ⟨YT', _, hpowT', hFT'⟩ := hF_eq hT'_mem
    have hsec_T : coordSection ℱ i T = Y₀.powersetCard r := by
      have hcongr : coordSection ℱ i T = coordSection ℱ i T' :=
        coordSection_congr fun j hj ↦ (Function.update_of_ne hj (S_rep i) T).symm
      rw [hcongr, hpowT', ← hFT', hF_const hT'_mem hS₀_mem, hFS₀]
    refine ⟨fun hT j ↦ ?_, fun hT ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji
        have hmem : T j ∈ coordSection ℱ j T := by
          rw [mem_coordSection, Function.update_eq_self]; exact hT
        rw [hsec_T, mem_powersetCard] at hmem; simpa using hmem
      · simpa [Function.update_of_ne hji] using mem_powersetCard.mp (hvalid j hji)
    · have hTi : T i ∈ Y₀.powersetCard r := mem_powersetCard.mpr (by simpa using hT i)
      rwa [← hsec_T, mem_coordSection, Function.update_eq_self] at hTi
  · have hcomp_empty : coordSection (coordCompress r i ℱ) i T = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro A hA
      rw [mem_coordSection, hcomp, mem_tuplePowersetCard] at hA
      exact hvalid fun j hj ↦ mem_powersetCard.mpr (by simpa [Function.update_of_ne hj] using hA j)
    have hcard_zero : #(coordSection ℱ i T) = 0 := by
      have h1 := congrArg card (coordSection_coordCompress (r := r) i ℱ T)
      rwa [hcomp_empty, card_empty,
        card_colexInitSeg_of_le (card_coordSection_le_choose hℱ i T), eq_comm] at h1
    refine ⟨fun hT ↦ ?_, fun hT ↦ False.elim (hvalid fun j hj ↦
        mem_powersetCard.mpr (by simpa [Function.update_of_ne hj] using hT j))⟩
    have hmem : T i ∈ coordSection ℱ i T := by
      rw [mem_coordSection, Function.update_eq_self]; exact hT
    rw [card_eq_zero.mp hcard_zero] at hmem; exact (notMem_empty _ hmem).elim

/-- Colexicographic compression with backward product rigidity: every `r`-uniform
family `ℱ ⊆ (Finset (Fin n))^d` can be compressed to a colexicographically monotone `r`-uniform
family `ℱ₀` of the same size and at most equal shadow size. Moreover, for `2 ≤ r`, if `ℱ`
attains the cube shadow bound `(t.choose (r - 1)) ^ d` and `ℱ₀` is a cube product
`∏ j, (Z j).powersetCard r` with `#(Z j) = t`, then `ℱ` itself is a product
`∏ j, (Y j).powersetCard r` with `#(Y j) = t`. -/
theorem tupleCompression_rigidity_exists {n d r : ℕ}
    (ℱ : Finset (Fin d → Finset (Fin n))) (hℱ : IsTupleSized ℱ r) :
    ∃ ℱ₀ : Finset (Fin d → Finset (Fin n)),
      IsTupleSized ℱ₀ r ∧ IsTupleColexMonotone ℱ₀ r ∧
      #ℱ₀ = #ℱ ∧ #(tupleShadow ℱ₀) ≤ #(tupleShadow ℱ) ∧
      (∀ t : ℕ, 2 ≤ r → r ≤ t → #(tupleShadow ℱ) = (t.choose (r - 1)) ^ d →
        (∃ Z : Fin d → Finset (Fin n), (∀ j, #(Z j) = t) ∧ ℱ₀ = tuplePowersetCard r Z) →
        ∃ Y : Fin d → Finset (Fin n), (∀ j, #(Y j) = t) ∧ ℱ = tuplePowersetCard r Y) := by
  classical
  have hrec : ∀ (w : ℕ) (𝒢 : Finset (Fin d → Finset (Fin n))),
      tupleWeight n r d 𝒢 = w → IsTupleSized 𝒢 r →
      ∃ ℱ₀ : Finset (Fin d → Finset (Fin n)),
        IsTupleSized ℱ₀ r ∧ IsTupleColexMonotone ℱ₀ r ∧
        #ℱ₀ = #𝒢 ∧ #(tupleShadow ℱ₀) ≤ #(tupleShadow 𝒢) ∧
        (∀ t : ℕ, 2 ≤ r → r ≤ t → #(tupleShadow 𝒢) = (t.choose (r - 1)) ^ d →
          (∃ Z : Fin d → Finset (Fin n), (∀ j, #(Z j) = t) ∧ ℱ₀ = tuplePowersetCard r Z) →
          ∃ Y : Fin d → Finset (Fin n), (∀ j, #(Y j) = t) ∧ 𝒢 = tuplePowersetCard r Y) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro 𝒢 hw h𝒢
      by_cases hmono : IsTupleColexMonotone 𝒢 r
      · exact ⟨𝒢, h𝒢, hmono, rfl, le_rfl, fun _ _ _ _ hZ ↦ hZ⟩
      · rw [isTupleColexMonotone_def] at hmono
        push Not at hmono
        obtain ⟨i, S, hS⟩ := hmono
        let 𝒢' := coordCompress r i 𝒢
        have hw_lt : tupleWeight n r d 𝒢' < w :=
          hw ▸ tupleWeight_coordCompress_lt i h𝒢 ⟨S, hS⟩
        obtain ⟨ℱ₀, hℱ₀_sz, hℱ₀_mono, hℱ₀_card, hℱ₀_shad, hℱ₀_rig⟩ :=
          ih (tupleWeight n r d 𝒢') hw_lt 𝒢' rfl (isTupleSized_coordCompress i h𝒢)
        refine ⟨ℱ₀, hℱ₀_sz, hℱ₀_mono, hℱ₀_card.trans (card_coordCompress i h𝒢),
          hℱ₀_shad.trans (card_tupleShadow_coordCompress_le i h𝒢), ?_⟩
        intro t hr2 hrt hshad hZ
        have hr1 : 1 ≤ r := by omega
        have hshad_le' : #(tupleShadow 𝒢') ≤ (t.choose (r - 1)) ^ d :=
          (card_tupleShadow_coordCompress_le i h𝒢).trans_eq hshad
        have hshad_ge' : (t.choose (r - 1)) ^ d ≤ #(tupleShadow 𝒢') := by
          obtain ⟨Z, hZt, rfl⟩ := hZ
          have hZ_ge : ∀ j, r ≤ #(Z j) := fun j ↦ (hZt j).symm ▸ hrt
          have hcard_prod : #(tupleShadow (tuplePowersetCard r Z)) = (t.choose (r - 1)) ^ d := by
            rw [card_tupleShadow_tuplePowersetCard hr1 hZ_ge]; simp [hZt]
          exact hcard_prod ▸ hℱ₀_shad
        have hshad' : #(tupleShadow 𝒢') = (t.choose (r - 1)) ^ d := le_antisymm hshad_le' hshad_ge'
        obtain ⟨Z', hZ't, h𝒢'_eq⟩ := hℱ₀_rig t hr2 hrt hshad' hZ
        exact backward_product_rigidity_step hr2 hrt i h𝒢 hshad hZ't h𝒢'_eq
  exact hrec (tupleWeight n r d ℱ) ℱ rfl hℱ

end CompressionRigidity

/-! ### 2. Shadows of Colex-Monotone Families and `KK_r` Indexing -/

section MonotoneShadowLemma

/-- If `ℱ` is colexicographically monotone of uniformity `r`, then its multidimensional shadow
`tupleShadow ℱ` is colexicographically monotone of uniformity `r - 1`. -/
theorem IsTupleColexMonotone.tupleShadow {n d r : ℕ}
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    IsTupleColexMonotone (tupleShadow ℱ) (r - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact isTupleColexMonotone_of_zero hℱ.sized.tupleShadow
  · rw [isTupleColexMonotone_def]
    intro i U'
    refine ⟨fun B hB ↦ by
        simpa using isTupleSized_iff.mp hℱ.sized.tupleShadow (mem_coordSection.mp hB) i, ?_⟩
    intro B B' hB ⟨hB'_lt, hB'_card⟩
    rw [mem_coordSection_tupleShadow_iff] at hB ⊢
    obtain ⟨S, hSi, hU'S, hBshad⟩ := hB
    rw [isTupleColexMonotone_def] at hℱ
    have hsec_is : Colex.IsInitSeg (coordSection ℱ i S) r := hℱ i S
    have hshad_is : Colex.IsInitSeg (∂ (coordSection ℱ i S)) (r - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
      simpa [Nat.add_sub_cancel] using hsec_is.shadow
    exact ⟨S, hSi, hU'S, hshad_is.2 hBshad ⟨hB'_lt, hB'_card⟩⟩

/-- For `1 ≤ r` and a colexicographically monotone family `ℱ`,
`tupleColexRanks n (r - 1) (tupleShadow ℱ)` equals the monotone closure `pnatMclos` of the
coordinatewise `kruskalKatonaPNat n r` image of `tupleColexRanks n r ℱ`. -/
theorem tupleColexRanks_tupleShadow_eq_pnatMclos {n d r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    tupleColexRanks n (r - 1) (tupleShadow ℱ) =
      pnatMclos ((tupleColexRanks n r ℱ).image fun a i ↦ kruskalKatonaPNat n r (a i)) := by
  by_cases hd : d = 0
  · subst hd
    ext b
    rw [mem_tupleColexRanks, mem_pnatMclos]
    constructor
    · rintro ⟨S', hS', -⟩
      obtain ⟨S, hS, -⟩ := mem_tupleShadow_iff.mp hS'
      refine ⟨fun i ↦ kruskalKatonaPNat n r (colexRankPNat n r (S i)),
        mem_image.mpr ⟨fun i ↦ colexRankPNat n r (S i),
          mem_tupleColexRanks.mpr ⟨S, hS, rfl⟩, rfl⟩, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨y, hy, -⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      obtain ⟨S, hS, -⟩ := mem_tupleColexRanks.mp ha
      refine ⟨S, mem_tupleShadow_iff.mpr ⟨S, hS, fun i ↦ Fin.elim0 i⟩,
        funext fun i ↦ Fin.elim0 i⟩
  · by_cases hrn : r ≤ n
    · ext b
      rw [mem_tupleColexRanks, mem_pnatMclos]
      constructor
      · rintro ⟨S', hS', rfl⟩
        obtain ⟨S, hS, hx⟩ := mem_tupleShadow_iff.mp hS'
        refine ⟨fun i ↦ kruskalKatonaPNat n r (colexRankPNat n r (S i)),
          mem_image.mpr ⟨fun i ↦ colexRankPNat n r (S i),
            mem_tupleColexRanks.mpr ⟨S, hS, rfl⟩, rfl⟩, fun i ↦ ?_⟩
        obtain ⟨x, hxmem, hS'i⟩ := hx i
        have hSi_card : #(S i) = r := isTupleSized_iff.mp hℱ.sized hS i
        have hS'i_card : #(S' i) = r - 1 := by rw [hS'i, card_erase_of_mem hxmem, hSi_card]
        have hS'i_mem : S' i ∈ ∂ (colexInitSeg n r (colexRankPNat n r (S i))) := by
          refine mem_shadow_iff.mpr ⟨S i, ?_, x, hxmem, hS'i.symm⟩
          exact (colexRankPNat_le_iff_mem_colexInitSeg hSi_card).mp le_rfl
        rw [shadow_colexInitSeg_eq hr] at hS'i_mem
        have hle := (colexRankPNat_le_iff_mem_colexInitSeg hS'i_card).mpr hS'i_mem
        exact show
            (colexRankPNat n (r - 1) (S' i) : ℕ) ≤ kruskalKatonaPNat n r (colexRankPNat n r (S i))
          from hle.trans_eq (kruskalKatonaPNat_coe hr hrn).symm
      · rintro ⟨y, hy, hby⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        obtain ⟨S, hS, rfl⟩ := mem_tupleColexRanks.mp ha
        have hb_le_ch : ∀ i : Fin d, (b i : ℕ) ≤ n.choose (r - 1) := fun i ↦ by
          have h1 : (b i : ℕ) ≤ kruskalKatonaNat n r (colexRankPNat n r (S i)) :=
            le_trans (hby i) (le_of_eq (kruskalKatonaPNat_coe hr hrn))
          have hsub : ∂ (colexInitSeg n r (colexRankPNat n r (S i))) ⊆
              (univ : Finset (Fin n)).powersetCard (r - 1) := fun B hB ↦ by
            rw [shadow_colexInitSeg_eq hr] at hB
            exact mem_powersetCard_univ.mpr (sized_colexInitSeg n (r - 1) _ hB)
          have h2 := card_le_card hsub
          rw [← kruskalKatonaNat_def, card_powersetCard, card_univ, Fintype.card_fin] at h2
          exact h1.trans h2
        have hex :
            ∀ i : Fin d, ∃ B : Finset (Fin n), #B = r - 1 ∧ colexRankPNat n (r - 1) B = b i :=
          fun i ↦ exists_colexRankPNat_eq (hb_le_ch i)
        choose S' hS'card hS'rank using hex
        refine ⟨S', ?_, funext hS'rank⟩
        have hT_exists : ∀ i : Fin d, ∃ T ∈ colexInitSeg n r (colexRankPNat n r (S i)),
            S' i ∈ ∂ ({T} : Finset (Finset (Fin n))) := fun i ↦ by
          have hS'mem :
              S' i ∈ colexInitSeg n (r - 1) (kruskalKatonaNat n r (colexRankPNat n r (S i))) := by
            rw [← colexRankPNat_le_iff_mem_colexInitSeg (hS'card i), hS'rank i,
              ← kruskalKatonaPNat_coe hr hrn]
            exact hby i
          rw [← shadow_colexInitSeg_eq hr, mem_shadow_iff] at hS'mem
          obtain ⟨T, hT, x, hx, hST⟩ := hS'mem
          exact ⟨T, hT, mem_shadow_iff.mpr ⟨T, mem_singleton_self T, x, hx, hST⟩⟩
        choose T hT_init hT_shad using hT_exists
        have hT_le : ∀ i : Fin d, colexRankPNat n r (T i) ≤ colexRankPNat n r (S i) := fun i ↦ by
          have hTr : #(T i) = r := sized_colexInitSeg n r _ (hT_init i)
          exact show (colexRankPNat n r (T i) : ℕ) ≤ colexRankPNat n r (S i) from
            (colexRankPNat_le_iff_mem_colexInitSeg hTr).mpr (hT_init i)
        have hT_in_ranks : (fun i ↦ colexRankPNat n r (T i)) ∈ tupleColexRanks n r ℱ :=
          (isPnatMonotone_def _).mp hℱ.isPnatMonotone_tupleColexRanks
            (mem_tupleColexRanks.mpr ⟨S, hS, rfl⟩) hT_le
        obtain ⟨U, hU, hUrank⟩ := mem_tupleColexRanks.mp hT_in_ranks
        have hUT : U = T := funext fun i ↦ colexRankPNat_injOn n r
          (isTupleSized_iff.mp hℱ.sized hU i) (sized_colexInitSeg n r _ (hT_init i))
          (congrArg (fun f ↦ f i) hUrank)
        rw [mem_tupleShadow_iff]
        refine ⟨U, hU, fun i ↦ ?_⟩
        have hshad := hUT ▸ hT_shad i
        obtain ⟨_, hmem, x, hx, heq⟩ := mem_shadow_iff.mp hshad
        rw [mem_singleton.mp hmem] at hx heq
        exact ⟨x, hx, heq.symm⟩
    · have hℱ_empty : ℱ = ∅ := eq_empty_of_forall_notMem fun S hS ↦ by
        let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
        have hcard : #(S i₀) = r := isTupleSized_iff.mp hℱ.sized hS i₀
        have hle : #(S i₀) ≤ n := by simpa using card_le_univ (S i₀)
        omega
      rw [hℱ_empty, tupleShadow_empty, tupleColexRanks_def, tupleColexRanks_def,
        image_empty, image_empty, image_empty, pnatMclos_def, biUnion_empty]

/-- Monotone-closure characterization of `tupleColexRanks n (r - 1) (tupleShadow ℱ)` in terms of
the extreme points `pnatExtr (tupleColexRanks n r ℱ)`. -/
theorem tupleColexRanks_tupleShadow_eq_pnatMclos_pnatExtr {n d r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    tupleColexRanks n (r - 1) (tupleShadow ℱ) =
      pnatMclos
        ((pnatExtr (tupleColexRanks n r ℱ)).image fun a i ↦ kruskalKatonaPNat n r (a i)) := by
  rw [tupleColexRanks_tupleShadow_eq_pnatMclos hr hℱ]
  ext b
  rw [mem_pnatMclos, mem_pnatMclos]
  constructor
  · rintro ⟨y, hy, hby⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have hmem_extr : a ∈ pnatMclos (pnatExtr (tupleColexRanks n r ℱ)) := by
      rwa [pnatMclos_pnatExtr_eq hℱ.isPnatMonotone_tupleColexRanks]
    obtain ⟨e, he, hae⟩ := mem_pnatMclos.mp hmem_extr
    refine ⟨fun i ↦ kruskalKatonaPNat n r (e i), mem_image.mpr ⟨e, he, rfl⟩, fun i ↦ ?_⟩
    exact (hby i).trans (kruskalKatonaPNat_mono (hae i))
  · rintro ⟨y, hy, hby⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact ⟨fun i ↦ kruskalKatonaPNat n r (e i),
      mem_image.mpr ⟨e, (mem_pnatExtr.mp he).1, rfl⟩, hby⟩

/-- Extreme-point characterization of `tupleShadow ℱ` for a colex-monotone family `ℱ`:
`extr ind_{r-1}(∂ ℱ) = extr (mclos (KK_r (extr ind_r(ℱ))))`. -/
theorem pnatExtr_tupleColexRanks_tupleShadow {n d r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    pnatExtr (tupleColexRanks n (r - 1) (tupleShadow ℱ)) =
      pnatExtr (pnatMclos ((pnatExtr (tupleColexRanks n r ℱ)).image
        fun a i ↦ kruskalKatonaPNat n r (a i))) := by
  rw [tupleColexRanks_tupleShadow_eq_pnatMclos_pnatExtr hr hℱ]

end MonotoneShadowLemma

end Papers.arxiv_1009_2375
