module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenping Ma, Shaohui Sun, "New Class of
   Optimal Frequency-Hopping Sequences by Polynomial Residue Class Rings", arXiv:1010.5291 (v1),
   https://arxiv.org/abs/1010.5291. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1010_5291.CyclotomicSequence

/-!
# Section 3 (Parts 5–8): Optimal Frequency-Hopping Sequences, Pairs, and Peng–Fan Families

This module formalizes the main optimality theorems of Section 3 (lines 371–443) of Wenping Ma and
Shaohui Sun, *"New Class of Optimal Frequency-Hopping Sequences by Polynomial Residue Class Rings"*
(`arXiv:1010.5291v1`), together with concrete joint non-vacuity witnesses.

## Main definitions and results

* `sub_mem_G_C_of_ne`, `hammingCorrelation_fhsSeq_of_ne`, `hammingCorrelation_fhsSeq_self`,
  `maxAutocorrelation_fhsSeq`, `maxAutocorrelation_fhsSeq_of_mem_G_A`,
  `seqPeriod_div_mod_traceAlphabet`, `theorem3_3_optimal_fhs`:
  **Theorem 5** ($s^{(\gamma, g)}$ is a Lempel–Greenberger optimal frequency-hopping sequence
  with parameters $((q^r - 1)/z,\, q^\rho,\, (q^{r-\rho} - 1)/z)$, lines 371–377).
* `InSameCyclotomicClass`, `two_le_of_not_inSameCyclotomicClass`,
  `hammingCorrelation_fhsSeq_of_not_inSameCyclotomicClass`,
  `maxCrosscorrelation_fhsSeq_of_not_inSameCyclotomicClass`,
  `maxPairCorrelation_fhsSeq_of_not_inSameCyclotomicClass`,
  `maxPairCorrelation_fhsSeq_of_not_inSameCyclotomicClass_of_mem_G_A`,
  `fhsAlphabetSeq_ne_of_not_inSameCyclotomicClass`, `theorem3_4_optimal_pair`:
  **Theorem 6** (for $g, g' \in G_C$ in distinct cyclotomic classes of order $z$,
  $s^{(\gamma, g)}$ and $s^{(\gamma, g')}$ form a Lempel–Greenberger optimal pair of
  frequency-hopping sequences, lines 378–420).
* `not_inSameCyclotomicClass_pow_s`, `card_fhsAlphabetFamily`,
  `familyMaxAutocorrelation_fhsAlphabetFamily`,
  `familyMaxAutocorrelation_fhsAlphabetFamily_of_mem_G_A`,
  `familyMaxCrosscorrelation_fhsAlphabetFamily`, `theorem3_5_peng_fan_optimal_family`:
  **Theorem 7** ($\Gamma$ is an $((q^r - 1)/z,\, z,\, q^\rho,\, (q^{r-\rho} - 1)/z)$ Peng–Fan
  optimal family of frequency-hopping sequences, lines 421–442).
* `section3_nonvacuity_witness_k2`, `section3_nonvacuity_witness`,
  `section3_nonvacuity_witness_rho2`: Concrete joint non-vacuity witnesses, including a
  non-classical witness with $p = 5$, $m = 1$, $k = 2$, $r = 3$, $\gamma \ne 1$, $\rho = 2 > 1$,
  $z = 2$, $n = 62$, $l = 25$, and $\lambda = 2 > 0$.
-/

public section

namespace Papers.arxiv_1010_5291

open scoped BigOperators Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {ω : (ZMod p)[X]} [Fact (Irreducible ω)]
variable {k : ℕ}

private lemma two_le_q : 2 ≤ p ^ ω.natDegree := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm : 1 ≤ ω.natDegree := (Fact.out : Irreducible ω).natDegree_pos
  calc
    2 ≤ p ^ 1 := by rw [pow_one]; exact hp
    _ ≤ p ^ ω.natDegree := Nat.pow_le_pow_right (by omega) hm

private lemma q_pos : 0 < p ^ ω.natDegree :=
  Nat.zero_lt_of_lt two_le_q

private lemma q_sub_one_pos : 0 < p ^ ω.natDegree - 1 := by
  have := two_le_q (p := p) (ω := ω)
  omega

omit [Fact (Irreducible ω)] in
private lemma q_sub_one_dvd_q_pow_sub_one (d : ℕ) :
    (p ^ ω.natDegree - 1) ∣ (p ^ (ω.natDegree * d) - 1) := by
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ ω.natDegree) 1 d

omit [Fact (Irreducible ω)] in
private lemma dvd_pow_mul_sub_one {z : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1)) (d : ℕ) :
    z ∣ (p ^ (ω.natDegree * d) - 1) :=
  hz.trans (q_sub_one_dvd_q_pow_sub_one d)

private lemma pos_of_dvd_q_sub_one {z : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1)) : 0 < z :=
  Nat.pos_of_dvd_of_pos hz q_sub_one_pos

omit [Fact p.Prime] [Fact (Irreducible ω)] in
private lemma hammingHit_eq_of_iff {F₁ F₂ : Type*} [DecidableEq F₁] [DecidableEq F₂]
    {a₁ b₁ : F₁} {a₂ b₂ : F₂} (h : a₁ = b₁ ↔ a₂ = b₂) :
    hammingHit a₁ b₁ = hammingHit a₂ b₂ := by
  by_cases h₂ : a₂ = b₂
  · rw [hammingHit_eq_one_iff.mpr (h.mpr h₂), hammingHit_eq_one_iff.mpr h₂]
  · rw [hammingHit_eq_zero_iff.mpr (mt h.mp h₂), hammingHit_eq_zero_iff.mpr h₂]

/-! ### Part 5: Theorem 5 (Optimal Single Frequency-Hopping Sequence, lines 371–377) -/

/-- The difference of two distinct elements $g_1 \ne g_2$ of $G_C$ in $GR(\Re, r)$ is again the
coercion of an element $g_3 \in G_C$. -/
theorem sub_mem_G_C_of_ne (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {g₁ g₂ : (GaloisRingExt f)ˣ} (hg₁ : g₁ ∈ G_C hk hf_monic hr)
    (hg₂ : g₂ ∈ G_C hk hf_monic hr) (hne : g₁ ≠ g₂) :
    ∃ g₃ : (GaloisRingExt f)ˣ,
      g₃ ∈ G_C hk hf_monic hr ∧
        (g₃ : GaloisRingExt f) = (g₁ : GaloisRingExt f) - (g₂ : GaloisRingExt f) := by
  obtain ⟨u₁, hu₁⟩ := exists_extCoeffFieldEmbedding_of_mem_G_C hk hf_monic hr hg₁
  obtain ⟨u₂, hu₂⟩ := exists_extCoeffFieldEmbedding_of_mem_G_C hk hf_monic hr hg₂
  have hsub_ne : (u₁ : ExtResidueField hk f) - (u₂ : ExtResidueField hk f) ≠ 0 := fun h0 =>
    hne (Units.ext (by rw [hu₁, hu₂, sub_eq_zero.mp h0]))
  let g₃ := G_C_mulEquiv_units hk hf_monic hr (Units.mk0 _ hsub_ne)
  refine ⟨g₃.1, g₃.2, ?_⟩
  rw [coe_G_C_mulEquiv_units_apply, hu₁, hu₂, ← map_sub]; rfl

/-- General Hamming correlation formula for $s^{(\gamma, g_1)}$ and $s^{(\gamma, g_2)}$ at shift
$t$ whenever $g_1 \ne g_2 \beta^t$: the periodic Hamming correlation equals
$(q^{r - \rho} - 1)/z$. -/
theorem hammingCorrelation_fhsSeq_of_ne (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g₁ g₂ : (GaloisRingExt f)ˣ} (hg₁ : g₁ ∈ G_C hk hf_monic hr)
    (hg₂ : g₂ ∈ G_C hk hf_monic hr) {t : ℕ} (hne : g₁ ≠ g₂ * (betaElem α z s) ^ t) :
    hammingCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g₁ z s) (fhsSeq hk hf_monic hr γ α g₂ z s) t =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  have hper₂ := fhsSeq_periodic hk hf_monic hr γ hα g₂ hz hs
  have hg₂t : g₂ * (betaElem α z s) ^ t ∈ G_C hk hf_monic hr :=
    Subgroup.mul_mem _ hg₂ (Subgroup.pow_mem _ (betaElem_mem_G_C hk hf_monic hr hα z s) t)
  obtain ⟨g₃, hg₃_mem, hg₃_coe⟩ := sub_mem_G_C_of_ne hk hf_monic hr hg₁ hg₂t hne
  rw [hammingCorrelation_of_periodic hper₂ t]
  have h_hit : ∀ i : ℕ,
      hammingHit (fhsSeq hk hf_monic hr γ α g₁ z s i)
        (fhsSeq hk hf_monic hr γ α g₂ z s (i + t)) =
      hammingHit (fhsSeq hk hf_monic hr γ α g₃ z s i) 0 := fun i => by
    have hdiff : fhsSeq hk hf_monic hr γ α g₁ z s i -
        fhsSeq hk hf_monic hr γ α g₂ z s (i + t) =
        fhsSeq hk hf_monic hr γ α g₃ z s i := by
      simp only [fhsSeq_apply, hg₃_coe, pow_add, Units.val_mul, Units.val_pow_eq_pow_val]
      have hring :
          γ * ((g₁ : GaloisRingExt f) -
            (g₂ : GaloisRingExt f) *
              ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ t) *
            ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i =
          γ * (g₁ : GaloisRingExt f) *
            ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i +
          (-1 : GaloisRingExt f) * (γ * (g₂ : GaloisRingExt f) *
            (((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i *
              ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ t)) := by ring
      have hneg1 : (-1 : GaloisRingExt f) =
          algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
            (coeffFieldEmbedding hk (-1 : ResidueField p ω)) := by
        rw [map_neg, map_one, map_neg, map_one]
      rw [hring, traceToBase_add, hneg1, traceToBase_coeffFieldEmbedding_mul,
        map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
    exact hammingHit_eq_of_iff (by rw [← sub_eq_zero, hdiff])
  simp_rw [h_hit, ← symbolCount_eq_sum_hammingHit]
  exact theorem3_2_zero_weight hk hf_monic hr γ hα hz hcop hs hg₃_mem

/-- Out-of-phase Hamming autocorrelation of $s^{(\gamma, g)}$ at shift $1 \le t < n$:
$H_{s^{(\gamma, g)}, s^{(\gamma, g)}}(t) = (q^{r - \rho} - 1)/z$. -/
theorem hammingCorrelation_fhsSeq_self (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < seqPeriod p ω f z) :
    hammingCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g z s) t =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  refine hammingCorrelation_fhsSeq_of_ne hk hf_monic hr γ hα hz hcop hs hg hg fun heq => ?_
  have hpow1 : (betaElem α z s) ^ t = 1 := mul_left_cancel (a := g) (by rw [← heq, mul_one])
  rw [betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs] at hpow1
  have hle := Nat.le_of_dvd (by omega) hpow1; omega

/-- For $1 < n = (q^r - 1)/z$, the maximum out-of-phase Hamming autocorrelation of
$s^{(\gamma, g)}$ is $H(s^{(\gamma, g)}) = (q^{r - \rho} - 1)/z$. -/
theorem maxAutocorrelation_fhsSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    (hn1 : 1 < seqPeriod p ω f z) {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) :
    maxAutocorrelation (seqPeriod p ω f z) (fhsSeq hk hf_monic hr γ α g z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  change (Finset.Ico 1 (seqPeriod p ω f z)).sup (fun t =>
    hammingCorrelation (seqPeriod p ω f z)
      (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g z s) t) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z
  apply le_antisymm
  · refine Finset.sup_le fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    rw [hammingCorrelation_fhsSeq_self hk hf_monic hr γ hα hz hcop hs hg ht.1 ht.2]
  · rw [← hammingCorrelation_fhsSeq_self hk hf_monic hr γ hα hz hcop hs hg le_rfl hn1]
    exact Finset.le_sup (f := fun t =>
      hammingCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g z s) t)
      (Finset.mem_Ico.mpr ⟨le_rfl, hn1⟩)

/-- Euclidean division decomposition of $n = (q^r - 1)/z$ by $q^\rho$
(Ma–Sun, Section 3, lines 375–376, 410):
$n = q^\rho \cdot (q^{r-\rho} - 1)/z + (q^\rho - 1)/z$ with $0 \le (q^\rho - 1)/z < q^\rho$. -/
theorem seqPeriod_div_mod_traceAlphabet (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {z : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1)) :
    let l := p ^ (ω.natDegree * rankNumber hk hf_monic hr γ)
    let d := (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z
    let e := (l - 1) / z
    seqPeriod p ω f z = d * l + e ∧
      e < l ∧
      seqPeriod p ω f z / l = d ∧
      seqPeriod p ω f z % l = e := by
  dsimp only
  set ρ := rankNumber hk hf_monic hr γ
  set l := p ^ (ω.natDegree * ρ)
  set d := (p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) / z
  set e := (l - 1) / z
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  have hρ_le : ρ ≤ f.natDegree := rankNumber_le_natDegree hk hf_monic hr γ
  have hd_mul : d * z = p ^ (ω.natDegree * (f.natDegree - ρ)) - 1 :=
    Nat.div_mul_cancel (dvd_pow_mul_sub_one hz (f.natDegree - ρ))
  have he_mul : e * z = l - 1 := Nat.div_mul_cancel (dvd_pow_mul_sub_one hz ρ)
  have hl_pos : 0 < l := Nat.pow_pos (Fact.out : p.Prime).pos
  have hqd_pos : 1 ≤ p ^ (ω.natDegree * (f.natDegree - ρ)) :=
    Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hn_eq : seqPeriod p ω f z = d * l + e := by
    apply Nat.eq_of_mul_eq_mul_right hz_pos
    rw [seqPeriod_mul_eq f hz, add_mul, mul_right_comm d l z, hd_mul, he_mul]
    have hpow_prod : p ^ (ω.natDegree * (f.natDegree - ρ)) * l =
        p ^ (ω.natDegree * f.natDegree) := by
      dsimp only [l]; rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hρ_le]
    have hl1 : 1 ≤ l := hl_pos
    have hprod_pos : 1 ≤ p ^ (ω.natDegree * (f.natDegree - ρ)) * l := Nat.mul_pos hqd_pos hl1
    have h1 : (p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) * l + (l - 1) =
        p ^ (ω.natDegree * (f.natDegree - ρ)) * l - 1 := by
      zify [hl1, hqd_pos, hprod_pos]; ring
    rw [h1, hpow_prod]
  have he_lt : e < l :=
    (Nat.div_le_self (l - 1) z).trans_lt (Nat.sub_lt hl_pos zero_lt_one)
  refine ⟨hn_eq, he_lt, ?_, ?_⟩
  · rw [hn_eq, mul_comm d l, Nat.mul_add_div hl_pos, Nat.div_eq_zero_iff.mpr (Or.inr he_lt),
      add_zero]
  · rw [hn_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he_lt]

private lemma div_traceAlphabet_sub_one_pos (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f) {z : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1)) :
    0 < (p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) - 1) / z := by
  have hρ1 : 1 ≤ rankNumber hk hf_monic hr (γ : GaloisRingExt f) :=
    one_le_rankNumber_of_mem_G_A hk hf_monic hr hγ
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  have hz_le :
      z ≤ p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) - 1 := by
    refine (Nat.le_of_dvd q_sub_one_pos hz).trans ?_
    have hpow : p ^ ω.natDegree ≤
        p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) := by
      rw [pow_mul]; simpa using Nat.pow_le_pow_right q_pos hρ1
    omega
  exact Nat.div_pos hz_le hz_pos

/-- For $\gamma \in G_A$, the maximum out-of-phase Hamming autocorrelation of $s^{(\gamma, g)}$ is
$H(s^{(\gamma, g)}) = (q^{r - \rho} - 1)/z$ for all $n = (q^r - 1)/z \ge 1$ (including $n = 1$,
where both sides vanish). -/
theorem maxAutocorrelation_fhsSeq_of_mem_G_A (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) :
    maxAutocorrelation (seqPeriod p ω f z) (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) /
        z := by
  by_cases hn1 : 1 < seqPeriod p ω f z
  · exact maxAutocorrelation_fhsSeq hk hf_monic hr (γ : GaloisRingExt f) hα hz hcop hs hn1 hg
  · have hn_pos : 0 < seqPeriod p ω f z := seqPeriod_pos hr hz
    have hn_eq1 : seqPeriod p ω f z = 1 := by omega
    obtain ⟨hn_eq, _, _, _⟩ :=
      seqPeriod_div_mod_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f) hz
    have hρ1 : 1 ≤ rankNumber hk hf_monic hr (γ : GaloisRingExt f) :=
      one_le_rankNumber_of_mem_G_A hk hf_monic hr hγ
    have hl_ge : 2 ≤ p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) := by
      rw [pow_mul]
      calc
        2 ≤ (p ^ ω.natDegree) ^ 1 := by rw [pow_one]; exact two_le_q
        _ ≤ (p ^ ω.natDegree) ^ (rankNumber hk hf_monic hr (γ : GaloisRingExt f)) :=
          Nat.pow_le_pow_right q_pos hρ1
    have he_pos := div_traceAlphabet_sub_one_pos hk hf_monic hr hγ hz
    have hd0 :
        (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) /
          z = 0 := by
      nlinarith
    rw [hd0, hn_eq1]
    change (Finset.Ico 1 1).sup _ = 0
    simp

/-- **Theorem 5 (Optimal Single Frequency-Hopping Sequence)** (Ma–Sun, Section 3, lines 371–377):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, $\gcd(s, q^r - 1) = 1$,
$\gamma \in G_A$, and $g \in G_C$, the sequence $s^{(\gamma, g)}$ over its $q^\rho$-ary trace
alphabet is a Lempel–Greenberger optimal frequency-hopping sequence with parameters
$((q^r - 1)/z,\, q^\rho,\, (q^{r-\rho} - 1)/z)$. -/
theorem theorem3_3_optimal_fhs (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) :
    let ρ := rankNumber hk hf_monic hr (γ : GaloisRingExt f)
    let X := fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg z s
    Function.Periodic X (seqPeriod p ω f z) ∧
      Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) =
        p ^ (ω.natDegree * ρ) ∧
      maxAutocorrelation (seqPeriod p ω f z) X =
        (p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) / z ∧
      IsLempelGreenbergerOptimal (seqPeriod p ω f z) X := by
  dsimp only
  have hauto : maxAutocorrelation (seqPeriod p ω f z)
      (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) /
        z := by
    rw [maxAutocorrelation_fhsAlphabetSeq]
    exact maxAutocorrelation_fhsSeq_of_mem_G_A hk hf_monic hr hγ hα hz hcop hs hg
  refine ⟨fhsAlphabetSeq_periodic hk hf_monic hr (γ : GaloisRingExt f) hα hg hz hs,
    card_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f), hauto, ?_⟩
  change maxAutocorrelation (seqPeriod p ω f z)
      (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg z s) =
    if seqPeriod p ω f z ≠ Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) then
      seqPeriod p ω f z / Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f))
    else 0
  rw [hauto, card_traceAlphabet]
  obtain ⟨_, _, hdiv, hmod⟩ :=
    seqPeriod_div_mod_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f) hz
  have he_pos := div_traceAlphabet_sub_one_pos hk hf_monic hr hγ hz
  have hne : seqPeriod p ω f z ≠
      p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) := fun heq => by
    have h0 : seqPeriod p ω f z %
        p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) = 0 := by
      rw [heq, Nat.mod_self]
    rw [hmod] at h0; omega
  rw [ite_eq_left_iff.mpr (fun h => (h hne).elim), hdiv]

/-! ### Part 6: Theorem 6 (Lempel–Greenberger Optimal Pair from Distinct Cyclotomic Classes,
lines 378–420) -/

/-- Two elements $g, g' \in G_C$ belong to the same cyclotomic class of order $z$ (with respect to
$\beta = \alpha^{z s}$) if $g = g' \beta^t$ for some $t \in \mathbb{N}$
(Section 3, lines 379–380, 394–395). -/
def InSameCyclotomicClass {f : (PolyResidueRing p ω k)[X]}
    (α : (GaloisRingExt f)ˣ) (z s : ℕ) (g g' : (GaloisRingExt f)ˣ) : Prop :=
  ∃ t : ℕ, g = g' * (betaElem α z s) ^ t

/-- If $g, g' \in G_C$ belong to distinct cyclotomic classes of order $z \mid (q - 1)$, then
necessarily $z \ge 2$ (when $z = 1$, $\beta = \alpha^s$ generates all of $G_C$, leaving only a
single cyclotomic class). -/
theorem two_le_of_not_inSameCyclotomicClass (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') :
    2 ≤ z := by
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  by_contra hlt
  have hz1 : z = 1 := by omega
  subst hz1
  let q : G_C hk hf_monic hr := ⟨g'⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ hg') hg⟩
  obtain ⟨⟨u, t⟩, hut⟩ := (array1Equiv hk hf_monic hr hα hz hs).surjective q
  have hu0 : (u : ℕ) = 0 := by omega
  have hval : (α ^ (s * (u : ℕ)) * (betaElem α 1 s) ^ (t : ℕ) : (GaloisRingExt f)ˣ) =
      g'⁻¹ * g := congr_arg Subtype.val hut
  rw [hu0, mul_zero, pow_zero, one_mul] at hval
  apply hnot
  refine ⟨(t : ℕ), ?_⟩
  rw [hval, mul_inv_cancel_left]

/-- If $g, g' \in G_C$ belong to distinct cyclotomic classes of order $z$, then
$H_{s^{(\gamma, g)}, s^{(\gamma, g')}}(t) = (q^{r-\rho} - 1)/z$ for every shift $t \in \mathbb{N}$
(Section 3, lines 397–398). -/
theorem hammingCorrelation_fhsSeq_of_not_inSameCyclotomicClass (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (γ : GaloisRingExt f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') (t : ℕ) :
    hammingCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s) t =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z :=
  hammingCorrelation_fhsSeq_of_ne hk hf_monic hr γ hα hz hcop hs hg hg'
    (fun heq => hnot ⟨t, heq⟩)

/-- For $g, g' \in G_C$ in distinct cyclotomic classes of order $z$, the maximum Hamming
cross-correlation is $H(s^{(\gamma, g)}, s^{(\gamma, g')}) = (q^{r-\rho} - 1)/z$
(Section 3, lines 400–401). -/
theorem maxCrosscorrelation_fhsSeq_of_not_inSameCyclotomicClass (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (γ : GaloisRingExt f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') :
    maxCrosscorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  change (Finset.range (seqPeriod p ω f z)).sup (fun t =>
    hammingCorrelation (seqPeriod p ω f z)
      (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s) t) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z
  apply le_antisymm
  · refine Finset.sup_le fun t _ => ?_
    rw [hammingCorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr γ hα hz hcop hs
      hg hg' hnot t]
  · rw [← hammingCorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr γ hα hz hcop hs
      hg hg' hnot 0]
    exact Finset.le_sup (f := fun t =>
      hammingCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s) t)
      (Finset.mem_range.mpr (seqPeriod_pos hr hz))

/-- For $g, g' \in G_C$ in distinct cyclotomic classes of order $z$ and $1 < n$, the maximum pair
correlation is $M(s^{(\gamma, g)}, s^{(\gamma, g')}) = (q^{r-\rho} - 1)/z$. -/
theorem maxPairCorrelation_fhsSeq_of_not_inSameCyclotomicClass (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (γ : GaloisRingExt f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    (hn1 : 1 < seqPeriod p ω f z)
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') :
    maxPairCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  change max (maxAutocorrelation (seqPeriod p ω f z) (fhsSeq hk hf_monic hr γ α g z s))
    (max (maxAutocorrelation (seqPeriod p ω f z) (fhsSeq hk hf_monic hr γ α g' z s))
      (maxCrosscorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s))) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z
  rw [maxAutocorrelation_fhsSeq hk hf_monic hr γ hα hz hcop hs hn1 hg,
    maxAutocorrelation_fhsSeq hk hf_monic hr γ hα hz hcop hs hn1 hg',
    maxCrosscorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr γ hα hz hcop hs
      hg hg' hnot,
    max_self, max_self]

/-- For $\gamma \in G_A$ and $g, g' \in G_C$ in distinct cyclotomic classes of order $z$, the
maximum pair correlation is $M(s^{(\gamma, g)}, s^{(\gamma, g')}) = (q^{r-\rho} - 1)/z$ for all
$n \ge 1$. -/
theorem maxPairCorrelation_fhsSeq_of_not_inSameCyclotomicClass_of_mem_G_A (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') :
    maxPairCorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g z s)
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g' z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) /
        z := by
  change max (maxAutocorrelation (seqPeriod p ω f z)
      (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g z s))
    (max (maxAutocorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g' z s))
      (maxCrosscorrelation (seqPeriod p ω f z)
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g z s)
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g' z s))) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) / z
  rw [maxAutocorrelation_fhsSeq_of_mem_G_A hk hf_monic hr hγ hα hz hcop hs hg,
    maxAutocorrelation_fhsSeq_of_mem_G_A hk hf_monic hr hγ hα hz hcop hs hg',
    maxCrosscorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr (γ : GaloisRingExt f)
      hα hz hcop hs hg hg' hnot,
    max_self, max_self]

/-- For $\gamma \in G_A$ and $g, g' \in G_C$ in distinct cyclotomic classes of order $z$, the
sequences $s^{(\gamma, g)}$ and $s^{(\gamma, g')}$ are distinct. -/
theorem fhsAlphabetSeq_ne_of_not_inSameCyclotomicClass (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') :
    fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg z s ≠
      fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg' z s := by
  intro heq
  have h0 := hammingCorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr
    (γ : GaloisRingExt f) hα hz hcop hs hg hg' hnot 0
  rw [← hammingCorrelation_fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg hg',
    heq, hammingCorrelation_self_zero] at h0
  obtain ⟨hn_eq, _, _, _⟩ :=
    seqPeriod_div_mod_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f) hz
  have hρ1 : 1 ≤ rankNumber hk hf_monic hr (γ : GaloisRingExt f) :=
    one_le_rankNumber_of_mem_G_A hk hf_monic hr hγ
  have hl_ge : 2 ≤ p ^ (ω.natDegree * rankNumber hk hf_monic hr (γ : GaloisRingExt f)) := by
    rw [pow_mul]
    calc
      2 ≤ (p ^ ω.natDegree) ^ 1 := by rw [pow_one]; exact two_le_q
      _ ≤ (p ^ ω.natDegree) ^ (rankNumber hk hf_monic hr (γ : GaloisRingExt f)) :=
        Nat.pow_le_pow_right q_pos hρ1
  have he_pos := div_traceAlphabet_sub_one_pos hk hf_monic hr hγ hz
  nlinarith

/-- **Theorem 6 (Lempel–Greenberger Optimal Pair)** (Ma–Sun, Section 3, lines 378–420):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, $\gcd(s, q^r - 1) = 1$, and
$\gamma \in G_A$, if $g, g' \in G_C$ belong to distinct cyclotomic classes of order $z$, then
$s^{(\gamma, g)}$ and $s^{(\gamma, g')}$ form a Lempel–Greenberger optimal pair of
frequency-hopping sequences (with $z \ge 2$ forced automatically by the existence of distinct
cyclotomic classes). -/
theorem theorem3_4_optimal_pair (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) (hg' : g' ∈ G_C hk hf_monic hr)
    (hnot : ¬ InSameCyclotomicClass α z s g g') :
    IsLempelGreenbergerOptimalPair (seqPeriod p ω f z)
      (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg z s)
      (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hg' z s) := by
  have hz2 : 2 ≤ z :=
    two_le_of_not_inSameCyclotomicClass hk hf_monic hr hα hz hs hg hg' hnot
  refine ⟨fhsAlphabetSeq_ne_of_not_inSameCyclotomicClass hk hf_monic hr hγ hα hz hcop hs
    hg hg' hnot, ?_⟩
  rw [maxPairCorrelation_fhsAlphabetSeq,
    maxPairCorrelation_fhsSeq_of_not_inSameCyclotomicClass_of_mem_G_A hk hf_monic hr hγ hα
      hz hcop hs hg hg' hnot,
    card_traceAlphabet]
  obtain ⟨hn_eq, _, _, _⟩ :=
    seqPeriod_div_mod_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f) hz
  set ρ := rankNumber hk hf_monic hr (γ : GaloisRingExt f)
  set l := p ^ (ω.natDegree * ρ)
  set d := (p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) / z
  set e := (l - 1) / z
  set n := seqPeriod p ω f z
  have hl_pos : 0 < l := Nat.pow_pos (Fact.out : p.Prime).pos
  have he_mul : e * z = l - 1 := Nat.div_mul_cancel (dvd_pow_mul_sub_one hz ρ)
  have hl_eq : l = e * z + 1 := by omega
  have h2e_lt : 2 * e < l := by nlinarith
  have hI_eq : (2 * n) / l = 2 * d := by
    have h2n : 2 * n = l * (2 * d) + 2 * e := by rw [hn_eq]; ring
    rw [h2n, Nat.mul_add_div hl_pos, Nat.div_eq_zero_iff.mpr (Or.inr h2e_lt), add_zero]
  rw [hI_eq]; symm; rw [Int.ceil_eq_iff]
  have hden : (0 : ℚ) < 4 * (n : ℚ) - 2 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast seqPeriod_pos hr hz
    linarith
  have hnQ : (n : ℚ) = (d : ℚ) * l + e := by exact_mod_cast hn_eq
  have hlQ : (l : ℚ) = (e : ℚ) * z + 1 := by exact_mod_cast hl_eq
  have hdQ : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have heQ : (0 : ℚ) ≤ e := Nat.cast_nonneg e
  have hz2Q : (2 : ℚ) ≤ z := by exact_mod_cast hz2
  have he_pos : 0 < e := div_traceAlphabet_sub_one_pos hk hf_monic hr hγ hz
  have he1Q : (1 : ℚ) ≤ e := by exact_mod_cast he_pos
  constructor
  · rw [lt_div_iff₀ hden]
    have hid : (4 * ((2 * d : ℕ) : ℚ) * n - (((2 * d : ℕ) : ℚ) + 1) * ((2 * d : ℕ) : ℚ) * l) -
        (((d : ℤ) - 1 : ℚ) * (4 * (n : ℚ) - 2)) =
        2 * (d : ℚ) * e * z + 4 * (d : ℚ) * e + 4 * (d : ℚ) + 4 * (e : ℚ) - 2 := by
      push_cast; rw [hnQ, hlQ]; ring
    have hpos : (0 : ℚ) <
        2 * (d : ℚ) * e * z + 4 * (d : ℚ) * e + 4 * (d : ℚ) + 4 * (e : ℚ) - 2 := by
      have : (0 : ℚ) ≤ 2 * (d : ℚ) * e * z := by positivity
      have : (0 : ℚ) ≤ 4 * (d : ℚ) * e := by positivity
      linarith
    linarith
  · rw [div_le_iff₀ hden]
    have hid : ((d : ℤ) : ℚ) * (4 * (n : ℚ) - 2) -
        (4 * ((2 * d : ℕ) : ℚ) * n - (((2 * d : ℕ) : ℚ) + 1) * ((2 * d : ℕ) : ℚ) * l) =
        2 * (d : ℚ) * e * ((z : ℚ) - 2) := by
      push_cast; rw [hnQ, hlQ]; ring
    have hnonneg : (0 : ℚ) ≤ 2 * (d : ℚ) * e * ((z : ℚ) - 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hdQ) heQ) (by linarith)
    linarith

/-! ### Part 7: Theorem 7 (Peng–Fan Optimal Family $\Gamma$, lines 421–442) -/

/-- Distinct representatives $\alpha^{s u_1}$ and $\alpha^{s u_2}$ ($0 \le u_1, u_2 < z$,
$u_1 \ne u_2$) lie in distinct cyclotomic classes of order $z$ in $G_C$. -/
theorem not_inSameCyclotomicClass_pow_s (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {u₁ u₂ : ℕ} (hu₁ : u₁ < z) (hu₂ : u₂ < z) (hne : u₁ ≠ u₂) :
    ¬ InSameCyclotomicClass α z s (α ^ (s * u₁)) (α ^ (s * u₂)) := by
  rintro ⟨t, ht⟩
  have hn_pos : 0 < seqPeriod p ω f z := seqPeriod_pos hr hz
  set n := seqPeriod p ω f z
  have hmod : (betaElem α z s) ^ t = (betaElem α z s) ^ (t % n) := by
    conv_lhs => rw [← Nat.div_add_mod t n, pow_add, pow_mul]
    rw [(betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs n).mpr dvd_rfl, one_pow, one_mul]
  rw [hmod] at ht
  let p₁ : Fin z × Fin n := (⟨u₁, hu₁⟩, ⟨0, hn_pos⟩)
  let p₂ : Fin z × Fin n := (⟨u₂, hu₂⟩, ⟨t % n, Nat.mod_lt t hn_pos⟩)
  have harr : array1Equiv hk hf_monic hr hα hz hs p₁ =
      array1Equiv hk hf_monic hr hα hz hs p₂ := by
    ext
    change ((α ^ (s * u₁) * (betaElem α z s) ^ 0 : (GaloisRingExt f)ˣ) : GaloisRingExt f) =
      ((α ^ (s * u₂) * (betaElem α z s) ^ (t % n) : (GaloisRingExt f)ˣ) : GaloisRingExt f)
    rw [pow_zero, mul_one, ht]
  exact hne (congr_arg (fun p : Fin z × Fin n => (p.1 : ℕ))
    ((array1Equiv hk hf_monic hr hα hz hs).injective harr))

/-- **Cardinality of $\Gamma$ (Equation (4), line 281)**:
For $\gamma \in G_A$, $|\Gamma| = z$. -/
theorem card_fhsAlphabetFamily (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s).card = z := by
  classical
  rw [fhsAlphabetFamily_def, Finset.card_image_of_injOn, Finset.card_range]
  intro u₁ hu₁ u₂ hu₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
  by_contra hne
  exact fhsAlphabetSeq_ne_of_not_inSameCyclotomicClass hk hf_monic hr hγ hα hz hcop hs
    (Subgroup.pow_mem _ hα.1 (s * u₁)) (Subgroup.pow_mem _ hα.1 (s * u₂))
    (not_inSameCyclotomicClass_pow_s hk hf_monic hr hα hz hs hu₁ hu₂ hne) heq

/-- For $1 < n$, the family maximum autocorrelation of $\Gamma$ is
$H_a(\Gamma) = (q^{r-\rho} - 1)/z$ (Section 3, line 439). -/
theorem familyMaxAutocorrelation_fhsAlphabetFamily (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] (γ : GaloisRingExt f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    (hn1 : 1 < seqPeriod p ω f z) :
    familyMaxAutocorrelation (seqPeriod p ω f z)
        (fhsAlphabetFamily hk hf_monic hr γ hα z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  classical
  change (fhsAlphabetFamily hk hf_monic hr γ hα z s).sup
      (maxAutocorrelation (seqPeriod p ω f z)) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z
  apply le_antisymm
  · refine Finset.sup_le fun X hX => ?_
    rw [fhsAlphabetFamily_def, Finset.mem_image] at hX
    obtain ⟨u, _, rfl⟩ := hX
    rw [maxAutocorrelation_fhsAlphabetSeq,
      maxAutocorrelation_fhsSeq hk hf_monic hr γ hα hz hcop hs hn1
        (Subgroup.pow_mem _ hα.1 (s * u))]
  · have h0_mem : fhsAlphabetSeq hk hf_monic hr γ hα (Subgroup.pow_mem _ hα.1 (s * 0)) z s ∈
        fhsAlphabetFamily hk hf_monic hr γ hα z s :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pos_of_dvd_q_sub_one hz), rfl⟩
    rw [← maxAutocorrelation_fhsSeq hk hf_monic hr γ hα hz hcop hs hn1
      (Subgroup.pow_mem _ hα.1 (s * 0)),
      ← maxAutocorrelation_fhsAlphabetSeq hk hf_monic hr γ hα (Subgroup.pow_mem _ hα.1 (s * 0))]
    exact Finset.le_sup h0_mem

/-- For $\gamma \in G_A$, the family maximum autocorrelation of $\Gamma$ is
$H_a(\Gamma) = (q^{r-\rho} - 1)/z$ for all $n \ge 1$ (Section 3, line 439). -/
theorem familyMaxAutocorrelation_fhsAlphabetFamily_of_mem_G_A (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    familyMaxAutocorrelation (seqPeriod p ω f z)
        (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) /
        z := by
  classical
  change (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s).sup
      (maxAutocorrelation (seqPeriod p ω f z)) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) / z
  apply le_antisymm
  · refine Finset.sup_le fun X hX => ?_
    rw [fhsAlphabetFamily_def, Finset.mem_image] at hX
    obtain ⟨u, _, rfl⟩ := hX
    rw [maxAutocorrelation_fhsAlphabetSeq,
      maxAutocorrelation_fhsSeq_of_mem_G_A hk hf_monic hr hγ hα hz hcop hs
        (Subgroup.pow_mem _ hα.1 (s * u))]
  · have h0_mem : fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα
        (Subgroup.pow_mem _ hα.1 (s * 0)) z s ∈
        fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pos_of_dvd_q_sub_one hz), rfl⟩
    rw [← maxAutocorrelation_fhsSeq_of_mem_G_A hk hf_monic hr hγ hα hz hcop hs
      (Subgroup.pow_mem _ hα.1 (s * 0)),
      ← maxAutocorrelation_fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα
        (Subgroup.pow_mem _ hα.1 (s * 0))]
    exact Finset.le_sup h0_mem

/-- For $2 \le z$ and $\gamma \in G_A$, the family maximum cross-correlation of $\Gamma$ is
$H_c(\Gamma) = (q^{r-\rho} - 1)/z$ (Section 3, line 439). -/
theorem familyMaxCrosscorrelation_fhsAlphabetFamily (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1)) (hz2 : 2 ≤ z)
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    familyMaxCrosscorrelation (seqPeriod p ω f z)
        (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s) =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) /
        z := by
  classical
  change (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s).offDiag.sup
      (fun P => maxCrosscorrelation (seqPeriod p ω f z) P.1 P.2) =
    (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) / z
  apply le_antisymm
  · refine Finset.sup_le fun P hP => ?_
    rcases Finset.mem_offDiag.mp hP with ⟨hP1, hP2, hne⟩
    rw [fhsAlphabetFamily_def, Finset.mem_image] at hP1 hP2
    obtain ⟨u₁, hu₁, h1⟩ := hP1; obtain ⟨u₂, hu₂, h2⟩ := hP2
    rw [Finset.mem_range] at hu₁ hu₂
    have hu_ne : u₁ ≠ u₂ := by rintro rfl; exact hne (h1.symm.trans h2)
    rw [← h1, ← h2, maxCrosscorrelation_fhsAlphabetSeq,
      maxCrosscorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr
        (γ : GaloisRingExt f) hα hz hcop hs
        (Subgroup.pow_mem _ hα.1 (s * u₁)) (Subgroup.pow_mem _ hα.1 (s * u₂))
        (not_inSameCyclotomicClass_pow_s hk hf_monic hr hα hz hs hu₁ hu₂ hu_ne)]
  · let X₀ := fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα
      (Subgroup.pow_mem _ hα.1 (s * 0)) z s
    let X₁ := fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα
      (Subgroup.pow_mem _ hα.1 (s * 1)) z s
    have h0 : 0 < z := by omega
    have h1 : 1 < z := by omega
    have hne : X₀ ≠ X₁ :=
      fhsAlphabetSeq_ne_of_not_inSameCyclotomicClass hk hf_monic hr hγ hα hz hcop hs _ _
        (not_inSameCyclotomicClass_pow_s hk hf_monic hr hα hz hs h0 h1 zero_ne_one)
    have hmem : (X₀, X₁) ∈
        (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h0, rfl⟩,
        Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr h1, rfl⟩, hne⟩
    have hval : maxCrosscorrelation (seqPeriod p ω f z) X₀ X₁ =
        (p ^ (ω.natDegree *
          (f.natDegree - rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) / z := by
      rw [maxCrosscorrelation_fhsAlphabetSeq,
        maxCrosscorrelation_fhsSeq_of_not_inSameCyclotomicClass hk hf_monic hr
          (γ : GaloisRingExt f) hα hz hcop hs
          (Subgroup.pow_mem _ hα.1 (s * 0)) (Subgroup.pow_mem _ hα.1 (s * 1))
          (not_inSameCyclotomicClass_pow_s hk hf_monic hr hα hz hs h0 h1 zero_ne_one)]
    rw [← hval]
    exact Finset.le_sup
      (f := fun P : (ℕ → TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) ×
        (ℕ → TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) =>
        maxCrosscorrelation (seqPeriod p ω f z) P.1 P.2) hmem

/-- **Theorem 7 (Peng–Fan Optimal Family $\Gamma$)** (Ma–Sun, Section 3, lines 421–442):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, $\gcd(s, q^r - 1) = 1$, and
$\gamma \in G_A$, the sequence family $\Gamma$ of Equation (4) is an
$((q^r - 1)/z,\, z,\, q^\rho,\, (q^{r-\rho} - 1)/z)$ frequency-hopping sequence family meeting the
Peng–Fan bound with equality. -/
theorem theorem3_5_peng_fan_optimal_family (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    let ρ := rankNumber hk hf_monic hr (γ : GaloisRingExt f)
    let Γ := fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s
    IsFHSFamilyParams (seqPeriod p ω f z) z (p ^ (ω.natDegree * ρ))
        ((p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) / z) Γ ∧
      IsPengFanOptimalSet (seqPeriod p ω f z) Γ := by
  classical
  dsimp only
  set ρ := rankNumber hk hf_monic hr (γ : GaloisRingExt f)
  set l := p ^ (ω.natDegree * ρ)
  set d := (p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) / z
  set n := seqPeriod p ω f z
  set Γ := fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s
  have hcard : Γ.card = z := card_fhsAlphabetFamily hk hf_monic hr hγ hα hz hcop hs
  have hauto : familyMaxAutocorrelation n Γ = d :=
    familyMaxAutocorrelation_fhsAlphabetFamily_of_mem_G_A hk hf_monic hr hγ hα hz hcop hs
  have hcross_le : familyMaxCrosscorrelation n Γ ≤ d := by
    by_cases hz2 : 2 ≤ z
    · exact le_of_eq (familyMaxCrosscorrelation_fhsAlphabetFamily hk hf_monic hr hγ hα hz hz2
        hcop hs)
    · have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
      have hz1 : z = 1 := by omega
      have hcard1 : Γ.card = 1 := by rw [hcard, hz1]
      have hoff : Γ.offDiag = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨X₁, X₂⟩ hmem
        rcases Finset.mem_offDiag.mp hmem with ⟨h1, h2, hne⟩
        obtain ⟨X, hX⟩ := Finset.card_eq_one.mp hcard1
        rw [hX, Finset.mem_singleton] at h1 h2
        exact hne (h1.trans h2.symm)
      have h0 : familyMaxCrosscorrelation n Γ = 0 := by
        change Γ.offDiag.sup _ = 0; rw [hoff]; rfl
      rw [h0]; exact Nat.zero_le d
  have hcross_term :
      (z - 1 : ℤ) * z * n * (familyMaxCrosscorrelation n Γ : ℤ) =
        (z - 1 : ℤ) * z * n * d := by
    by_cases hz2 : 2 ≤ z
    · rw [familyMaxCrosscorrelation_fhsAlphabetFamily hk hf_monic hr hγ hα hz hz2 hcop hs]
    · have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
      have hz1 : z = 1 := by omega
      rw [hz1]; simp
  refine ⟨⟨hcard, card_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f), ?_, ?_⟩, ?_⟩
  · intro X hX; dsimp only [Γ] at hX; rw [fhsAlphabetFamily_def, Finset.mem_image] at hX
    obtain ⟨u, _, rfl⟩ := hX
    exact fhsAlphabetSeq_periodic hk hf_monic hr (γ : GaloisRingExt f) hα _ hz hs
  · change max (familyMaxAutocorrelation n Γ) (familyMaxCrosscorrelation n Γ) = d
    rw [hauto, max_eq_left hcross_le]
  · change ((n - 1 : ℤ) * Γ.card * familyMaxAutocorrelation n Γ) +
        (Γ.card - 1 : ℤ) * Γ.card * n * familyMaxCrosscorrelation n Γ =
      2 * (((n * Γ.card) / Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) :
        ℕ) : ℤ) * n * Γ.card -
        ((((n * Γ.card) / Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) :
          ℕ) : ℤ) + 1) *
          (((n * Γ.card) / Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f)) :
            ℕ) : ℤ) * Fintype.card (TraceAlphabet hk hf_monic hr (γ : GaloisRingExt f))
    rw [hcard, card_traceAlphabet hk hf_monic hr (γ : GaloisRingExt f), hauto, hcross_term]
    change ((n - 1 : ℤ) * z * d) + (z - 1 : ℤ) * z * n * d =
      2 * (((n * z) / l : ℕ) : ℤ) * n * z -
        ((((n * z) / l : ℕ) : ℤ) + 1) * (((n * z) / l : ℕ) : ℤ) * l
    have hρ_le : ρ ≤ f.natDegree := rankNumber_le_natDegree hk hf_monic hr (γ : GaloisRingExt f)
    have hd_mul : d * z = p ^ (ω.natDegree * (f.natDegree - ρ)) - 1 :=
      Nat.div_mul_cancel (dvd_pow_mul_sub_one hz (f.natDegree - ρ))
    have hnz_eq : n * z = (d * z) * l + (l - 1) := by
      rw [seqPeriod_mul_eq f hz, hd_mul]
      have hpow_prod : p ^ (ω.natDegree * (f.natDegree - ρ)) * l =
          p ^ (ω.natDegree * f.natDegree) := by
        dsimp only [l]; rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hρ_le]
      have hl1 : 1 ≤ l := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have hqd_pos : 1 ≤ p ^ (ω.natDegree * (f.natDegree - ρ)) :=
        Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have hprod_pos : 1 ≤ p ^ (ω.natDegree * (f.natDegree - ρ)) * l := Nat.mul_pos hqd_pos hl1
      have h1 : (p ^ (ω.natDegree * (f.natDegree - ρ)) - 1) * l + (l - 1) =
          p ^ (ω.natDegree * (f.natDegree - ρ)) * l - 1 := by
        zify [hl1, hqd_pos, hprod_pos]; ring
      rw [h1, hpow_prod]
    have hl_pos : 0 < l := Nat.pow_pos (Fact.out : p.Prime).pos
    have hI : (n * z) / l = d * z := by
      have hlt : l - 1 < l := Nat.sub_lt hl_pos zero_lt_one
      rw [hnz_eq, mul_comm (d * z) l, Nat.mul_add_div hl_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hlt), add_zero]
    rw [hI]
    have hnzZ : ((n : ℤ) * z) = ((d : ℤ) * z) * l + ((l : ℤ) - 1) := by
      have h1 : (n * z : ℤ) = ((d * z) * l + (l - 1) : ℕ) := by exact_mod_cast hnz_eq
      have hl1 : 1 ≤ l := hl_pos
      push_cast [Nat.cast_sub hl1] at h1; exact h1
    push_cast
    linear_combination -((d : ℤ) * z) * hnzZ

/-! ### Part 8: Concrete Joint Non-Vacuity Witnesses -/

omit [Fact p.Prime] [Fact (Irreducible ω)] in
private lemma zmod7_sq_add_one_ne_zero (c : ZMod 7) : (c ^ 2 + 1 : ZMod 7) ≠ 0 := by
  revert c; decide

omit [Fact p.Prime] [Fact (Irreducible ω)] in
private lemma zmod5_cube_add_id_add_one_ne_zero (c : ZMod 5) :
    (c ^ 3 + c + 1 : ZMod 5) ≠ 0 := by
  revert c; decide

omit [Fact p.Prime] [Fact (Irreducible ω)] in
private lemma witness_ring_setup (p : ℕ) [Fact p.Prime] :
    ∃ (_ : Fact (Irreducible (Polynomial.X : (ZMod p)[X]))),
      (Polynomial.X : (ZMod p)[X]).natDegree = 1 ∧
        Nontrivial (PolyResidueRing p (Polynomial.X : (ZMod p)[X]) 2) := by
  have hω : Fact (Irreducible (Polynomial.X : (ZMod p)[X])) := ⟨Polynomial.irreducible_X⟩
  exact ⟨hω, Polynomial.natDegree_X,
    nontrivial_polyResidueRing (p := p) (ω := Polynomial.X) (by decide)⟩

omit [Fact p.Prime] [Fact (Irreducible ω)] in
/-- **Joint Non-Vacuity Witness for Section 3 with $k = 2 > 1$ (Theorems 3–7)**:
Concrete instantiation over the non-field polynomial residue ring
$\Re = (\mathbb{Z}/5\mathbb{Z})[\xi]/(\xi^2)$ ($p = 5$, $\omega(\xi) = \xi$, $m = 1$, $k = 2 > 1$),
$f(x) = x \in \Re[x]$ ($r = 1$), $z = 2 \ge 2$, $s = 1$, $\gamma = 1 \in G_A$ ($\rho = 1$), and
$n = 2 > 1$, simultaneously satisfying all hypotheses of Theorems 3–7. -/
theorem section3_nonvacuity_witness_k2 :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ω : (ZMod p)[X]) (_ : Fact (Irreducible ω))
      (k : ℕ) (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
      (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) (_ : Fact (IsBasicIrreducible hk f))
      (γ : (GaloisRingExt f)ˣ) (_ : γ ∈ G_A hk f)
      (α : (GaloisRingExt f)ˣ) (hα : IsPrimitiveG_C hk hf_monic hr α)
      (z s : ℕ),
      1 < k ∧
      z ∣ (p ^ ω.natDegree - 1) ∧
      2 ≤ z ∧
      Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z ∧
      Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1) ∧
      1 < seqPeriod p ω f z ∧
      (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s).card = z ∧
      IsPengFanOptimalSet (seqPeriod p ω f z)
        (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s) := by
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hω, hω_deg, _⟩ := witness_ring_setup 5
  have hk : 1 ≤ (2 : ℕ) := by decide
  let f : (PolyResidueRing 5 (Polynomial.X : (ZMod 5)[X]) 2)[X] := Polynomial.X
  have hf_monic : f.Monic := Polynomial.monic_X
  have hf_deg : f.natDegree = 1 := Polynomial.natDegree_X
  have hr : 1 ≤ f.natDegree := by rw [hf_deg]
  have hf_irr : Fact (IsBasicIrreducible hk f) := by
    refine ⟨?_⟩
    change Irreducible (polyReductionHom hk f)
    rw [polyReductionHom_apply]; dsimp only [f]; rw [Polynomial.map_X]
    exact Polynomial.irreducible_X
  obtain ⟨α, hα⟩ := exists_isPrimitiveG_C hk hf_monic hr
  have h_period : seqPeriod 5 (Polynomial.X : (ZMod 5)[X]) f 2 = 2 := by
    rw [seqPeriod_def, hω_deg, hf_deg]; decide
  have hz : 2 ∣ (5 ^ (Polynomial.X : (ZMod 5)[X]).natDegree - 1) := by rw [hω_deg]; decide
  have hz2 : 2 ≤ 2 := le_rfl
  have hcop : Nat.Coprime
      ((5 ^ ((Polynomial.X : (ZMod 5)[X]).natDegree * f.natDegree) - 1) /
        (5 ^ (Polynomial.X : (ZMod 5)[X]).natDegree - 1)) 2 := by
    rw [hω_deg, hf_deg]; decide
  have hs : Nat.Coprime 1
      (5 ^ ((Polynomial.X : (ZMod 5)[X]).natDegree * f.natDegree) - 1) := Nat.coprime_one_left _
  have hn1 : 1 < seqPeriod 5 (Polynomial.X : (ZMod 5)[X]) f 2 := by rw [h_period]; decide
  have hγ : (1 : (GaloisRingExt f)ˣ) ∈ G_A hk f := Subgroup.one_mem _
  refine ⟨5, hp, Polynomial.X, hω, 2, hk, f, hf_monic, hr, hf_irr, 1, hγ, α, hα, 2, 1,
    by decide, hz, hz2, hcop, hs, hn1,
    card_fhsAlphabetFamily hk hf_monic hr hγ hα hz hcop hs,
    (theorem3_5_peng_fan_optimal_family hk hf_monic hr hγ hα hz hcop hs).2⟩

omit [Fact p.Prime] [Fact (Irreducible ω)] in
/-- **Joint Non-Vacuity Witness for Section 3 with $k > 1$, $r > \rho \ge 1$, and $\lambda > 0$
(Theorems 3–7)**:
Concrete instantiation over the non-field polynomial residue ring
$\Re = (\mathbb{Z}/7\mathbb{Z})[\xi]/(\xi^2)$ ($p = 7$,
$\omega(\xi) = \xi \in (\mathbb{Z}/7\mathbb{Z})[\xi]$, $m = 1$, $q = 7$, $k = 2 > 1$), with Galois
ring extension $GR(\Re, 2) = \Re[x]/(x^2 + 1)$ ($f(x) = x^2 + 1 \in \Re[x]$, $r = 2 > 1$),
$z = 3 \ge 2$, $s = 1$, $\gamma = 1 \in G_A$ ($\rho = 1 < r = 2$), $n = (7^2 - 1)/3 = 16 > 1$, and
positive correlation $\lambda = (7^{2-1} - 1)/3 = 2 > 0$, simultaneously satisfying all hypotheses
of Theorems 3–7 and yielding a $(16, 3, 7, 2)$ Peng–Fan optimal family $\Gamma$. -/
theorem section3_nonvacuity_witness :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ω : (ZMod p)[X]) (_ : Fact (Irreducible ω))
      (k : ℕ) (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
      (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) (_ : Fact (IsBasicIrreducible hk f))
      (γ : (GaloisRingExt f)ˣ) (_ : γ ∈ G_A hk f)
      (α : (GaloisRingExt f)ˣ) (hα : IsPrimitiveG_C hk hf_monic hr α)
      (z s : ℕ),
      1 < k ∧
      rankNumber hk hf_monic hr (γ : GaloisRingExt f) < f.natDegree ∧
      z ∣ (p ^ ω.natDegree - 1) ∧
      2 ≤ z ∧
      Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z ∧
      Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1) ∧
      1 < seqPeriod p ω f z ∧
      0 < (p ^ (ω.natDegree * (f.natDegree -
        rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) / z ∧
      (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s).card = z ∧
      IsPengFanOptimalSet (seqPeriod p ω f z)
        (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s) := by
  let p : ℕ := 7
  have hp : Fact p.Prime := ⟨by decide⟩
  obtain ⟨hω, hω_deg, _⟩ := witness_ring_setup p
  let ω : (ZMod p)[X] := Polynomial.X
  let k : ℕ := 2
  have hk : 1 ≤ k := by decide
  let f : (PolyResidueRing p ω k)[X] := Polynomial.X ^ 2 + 1
  have hf_monic : f.Monic := Polynomial.monic_X_pow_add_C 1 (by decide)
  have hf_deg : f.natDegree = 2 := Polynomial.natDegree_X_pow_add_C (n := 2) (r := 1)
  have hr : 1 ≤ f.natDegree := by rw [hf_deg]; decide
  have hf_irr : Fact (IsBasicIrreducible hk f) := by
    refine ⟨?_⟩
    change Irreducible (polyReductionHom hk f)
    have hmap : polyReductionHom hk f = (Polynomial.X ^ 2 + 1 : (ResidueField p ω)[X]) := by
      rw [polyReductionHom_apply]; dsimp only [f]; simp
    rw [hmap]
    have hdeg_g : (Polynomial.X ^ 2 + 1 : (ResidueField p ω)[X]).natDegree = 2 :=
      Polynomial.natDegree_X_pow_add_C (n := 2) (r := 1)
    have hmon_g : (Polynomial.X ^ 2 + 1 : (ResidueField p ω)[X]).Monic :=
      Polynomial.monic_X_pow_add_C 1 (by decide)
    have hsurj : Function.Surjective (algebraMap (ZMod p) (ResidueField p ω)) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨RingHom.injective _, by rw [card_residueField, hω_deg, ZMod.card, pow_one]⟩).2
    have hno_root : ∀ x : ResidueField p ω,
        Polynomial.eval x (Polynomial.X ^ 2 + 1 : (ResidueField p ω)[X]) ≠ 0 := fun x hx => by
      obtain ⟨c, rfl⟩ := hsurj x
      apply zmod7_sq_add_one_ne_zero c
      apply (RingHom.injective (algebraMap (ZMod p) (ResidueField p ω)))
      simpa using hx
    refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ (by omega), fun a b hab => ?_⟩
    by_contra! hnot
    rcases hnot with ⟨ha_nu, hb_nu⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact hmon_g.ne_zero (by rw [hab, zero_mul])
    have hb0 : b ≠ 0 := by rintro rfl; exact hmon_g.ne_zero (by rw [hab, mul_zero])
    have hdeg_pos : ∀ {q : (ResidueField p ω)[X]}, q ≠ 0 → ¬IsUnit q → 1 ≤ q.natDegree :=
      fun {q} hq0 hqu => Nat.one_le_iff_ne_zero.mpr fun h0 => hqu (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.isUnit_C]
        exact Ne.isUnit fun hc => hq0
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    have had : 1 ≤ a.natDegree := hdeg_pos ha0 ha_nu
    have hbd : 1 ≤ b.natDegree := hdeg_pos hb0 hb_nu
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg_g]
    have ha1 : a.natDegree = 1 := by omega
    have ha_lc : a.coeff 1 ≠ 0 := by rw [← ha1]; exact a.leadingCoeff_ne_zero.mpr ha0
    have ha_eval : Polynomial.eval (-(a.coeff 0) * (a.coeff 1)⁻¹) a = 0 := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)]
      simp [mul_comm (a.coeff 1), ha_lc]
    exact hno_root (-(a.coeff 0) * (a.coeff 1)⁻¹)
      (by rw [hab, Polynomial.eval_mul, ha_eval, zero_mul])
  obtain ⟨α, hα⟩ := exists_isPrimitiveG_C hk hf_monic hr
  have hγ : (1 : (GaloisRingExt f)ˣ) ∈ G_A hk f := Subgroup.one_mem _
  have hρ_le : rankNumber hk hf_monic hr ((1 : (GaloisRingExt f)ˣ) : GaloisRingExt f) ≤ 1 := by
    rw [rankNumber_eq_finrank_span]
    have h1 : ((1 : (GaloisRingExt f)ˣ) : GaloisRingExt f) =
        galoisRingFromCoords hk hf_monic hr (fun j : Fin k => if j = 0 then 1 else 0) := by
      rw [galoisRingFromCoords_apply]
      simp [apply_ite (extCoeffFieldEmbedding hk hf_monic hr)]
    have hle : Submodule.span (ResidueField p ω)
        (Set.range (galoisRingCoords hk hf_monic hr ((1 : (GaloisRingExt f)ˣ) : GaloisRingExt f))) ≤
        Submodule.span (ResidueField p ω) ({(1 : ExtResidueField hk f)} : Set _) := by
      rw [h1, galoisRingCoords_galoisRingFromCoords, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = 0 <;> simp [hj]
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card ({(1 : ExtResidueField hk f)} : Set _)).trans (by simp))
  have hρ_eq : rankNumber hk hf_monic hr ((1 : (GaloisRingExt f)ˣ) : GaloisRingExt f) = 1 :=
    le_antisymm hρ_le (one_le_rankNumber_of_mem_G_A hk hf_monic hr hγ)
  have hz : 3 ∣ (p ^ ω.natDegree - 1) := by rw [hω_deg]; decide
  have hz2 : 2 ≤ 3 := by decide
  have hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) 3 := by
    rw [hω_deg, hf_deg]; decide
  have hs : Nat.Coprime 1 (p ^ (ω.natDegree * f.natDegree) - 1) := Nat.coprime_one_left _
  have hn1 : 1 < seqPeriod p ω f 3 := by rw [seqPeriod_def, hω_deg, hf_deg]; decide
  refine ⟨p, hp, ω, hω, k, hk, f, hf_monic, hr, hf_irr, 1, hγ, α, hα, 3, 1,
    by decide, by rw [hρ_eq, hf_deg]; decide, hz, hz2, hcop, hs, hn1,
    by rw [hω_deg, hf_deg, hρ_eq]; decide,
    card_fhsAlphabetFamily hk hf_monic hr hγ hα hz hcop hs,
    (theorem3_5_peng_fan_optimal_family hk hf_monic hr hγ hα hz hcop hs).2⟩

omit [Fact p.Prime] [Fact (Irreducible ω)] in
/-- **Joint Non-Vacuity Witness in the Non-Classical $\rho > 1$ Regime (Theorems 5–7)**:
Concrete instantiation over $\Re = (\mathbb{Z}/5\mathbb{Z})[\xi]/(\xi^2)$ ($p = 5$, $\omega = \xi$,
$m = 1$, $q = 5$, $k = 2 > 1$) with $GR(\Re, 3) = \Re[x]/(x^3 + x + 1)$ ($r = 3$),
$\gamma = 1 + \omega \cdot \tau_E(\theta) \in G_A \setminus \{1\}$ (where $\theta$ is a root of
$x^3 + x + 1$ in $GF(5^3)$) having rank number $\rho = 2 > 1$ strictly below $r = 3$, $z = 2$,
$s = 1$, period $n = (5^3 - 1)/2 = 62$, alphabet size $l = 5^2 = 25$, and positive correlation
$\lambda = (5^{3 - 2} - 1)/2 = 2 > 0$, simultaneously witnessing Theorems 5, 6, and 7 beyond
the classical $\rho = 1$ finite-field case (Section 4, lines 446–453). -/
theorem section3_nonvacuity_witness_rho2 :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ω : (ZMod p)[X]) (_ : Fact (Irreducible ω))
      (k : ℕ) (hk : 1 ≤ k) (f : (PolyResidueRing p ω k)[X])
      (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) (_ : Fact (IsBasicIrreducible hk f))
      (γ : (GaloisRingExt f)ˣ) (_ : γ ∈ G_A hk f)
      (α : (GaloisRingExt f)ˣ) (hα : IsPrimitiveG_C hk hf_monic hr α)
      (z s : ℕ),
      1 < k ∧
      γ ≠ 1 ∧
      rankNumber hk hf_monic hr (γ : GaloisRingExt f) = 2 ∧
      1 < rankNumber hk hf_monic hr (γ : GaloisRingExt f) ∧
      rankNumber hk hf_monic hr (γ : GaloisRingExt f) < f.natDegree ∧
      z ∣ (p ^ ω.natDegree - 1) ∧
      2 ≤ z ∧
      Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z ∧
      Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1) ∧
      seqPeriod p ω f z = 62 ∧
      (p ^ (ω.natDegree * (f.natDegree -
        rankNumber hk hf_monic hr (γ : GaloisRingExt f))) - 1) / z = 2 ∧
      IsLempelGreenbergerOptimal (seqPeriod p ω f z)
        (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα (Subgroup.one_mem _) z s) ∧
      IsLempelGreenbergerOptimalPair (seqPeriod p ω f z)
        (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα (Subgroup.one_mem _) z s)
        (fhsAlphabetSeq hk hf_monic hr (γ : GaloisRingExt f) hα hα.1 z s) ∧
      IsPengFanOptimalSet (seqPeriod p ω f z)
        (fhsAlphabetFamily hk hf_monic hr (γ : GaloisRingExt f) hα z s) := by
  let p : ℕ := 5
  have hp : Fact p.Prime := ⟨by decide⟩
  obtain ⟨hω, hω_deg, _⟩ := witness_ring_setup p
  let ω : (ZMod p)[X] := Polynomial.X
  let k : ℕ := 2
  have hk : 1 ≤ k := by decide
  let f : (PolyResidueRing p ω k)[X] := Polynomial.X ^ 3 + Polynomial.X + 1
  have hdeg_X1 : (Polynomial.X + (1 : (PolyResidueRing p ω k)[X])).natDegree < 3 := by
    have h1 : (Polynomial.X + (1 : (PolyResidueRing p ω k)[X])).natDegree ≤ 1 := by
      simp
    omega
  have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.X + 1) := by dsimp only [f]; ring
  have hf_monic : f.Monic := by
    rw [hf_eq]
    exact (Polynomial.monic_X_pow 3).add_of_left
      (by rw [Polynomial.degree_X_pow]; exact (Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast hdeg_X1)))
  have hf_deg : f.natDegree = 3 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hdeg_X1), Polynomial.natDegree_X_pow]
  have hr : 1 ≤ f.natDegree := by rw [hf_deg]; decide
  have hmap : polyReductionHom hk f =
      (Polynomial.X ^ 3 + Polynomial.X + 1 : (ResidueField p ω)[X]) := by
    rw [polyReductionHom_apply]; dsimp only [f]; simp
  have hsurj : Function.Surjective (algebraMap (ZMod p) (ResidueField p ω)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨RingHom.injective _, by rw [card_residueField, hω_deg, ZMod.card, pow_one]⟩).2
  have hno_root : ∀ x : ResidueField p ω,
      Polynomial.eval x (Polynomial.X ^ 3 + Polynomial.X + 1 : (ResidueField p ω)[X]) ≠ 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := hsurj x
    apply zmod5_cube_add_id_add_one_ne_zero c
    apply RingHom.injective (algebraMap (ZMod p) (ResidueField p ω))
    simpa using hx
  have hf_irr : Fact (IsBasicIrreducible hk f) := by
    refine ⟨?_⟩
    change Irreducible (polyReductionHom hk f)
    rw [hmap]
    have hdeg_g1 : (Polynomial.X + (1 : (ResidueField p ω)[X])).natDegree < 3 := by
      have h1 : (Polynomial.X + (1 : (ResidueField p ω)[X])).natDegree ≤ 1 := by
        simp
      omega
    have hg_eq : (Polynomial.X ^ 3 + Polynomial.X + 1 : (ResidueField p ω)[X]) =
        Polynomial.X ^ 3 + (Polynomial.X + 1) := by ring
    have hdeg_g : (Polynomial.X ^ 3 + Polynomial.X + 1 : (ResidueField p ω)[X]).natDegree = 3 := by
      rw [hg_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hdeg_g1), Polynomial.natDegree_X_pow]
    have hmon_g : (Polynomial.X ^ 3 + Polynomial.X + 1 : (ResidueField p ω)[X]).Monic := by
      rw [hg_eq]
      exact (Polynomial.monic_X_pow 3).add_of_left
        (by rw [Polynomial.degree_X_pow]; exact (Polynomial.degree_le_natDegree.trans_lt
          (by exact_mod_cast hdeg_g1)))
    refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ (by omega), fun a b hab => ?_⟩
    by_contra! hnot
    rcases hnot with ⟨ha_nu, hb_nu⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact hmon_g.ne_zero (by rw [hab, zero_mul])
    have hb0 : b ≠ 0 := by rintro rfl; exact hmon_g.ne_zero (by rw [hab, mul_zero])
    have hdeg_pos : ∀ {q : (ResidueField p ω)[X]}, q ≠ 0 → ¬IsUnit q → 1 ≤ q.natDegree :=
      fun {q} hq0 hqu => Nat.one_le_iff_ne_zero.mpr fun h0 => hqu (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.isUnit_C]
        exact Ne.isUnit fun hc => hq0
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    have had : 1 ≤ a.natDegree := hdeg_pos ha0 ha_nu
    have hbd : 1 ≤ b.natDegree := hdeg_pos hb0 hb_nu
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg_g]
    have hlin : ∀ {q : (ResidueField p ω)[X]}, q ≠ 0 → q.natDegree = 1 →
        ∃ r : ResidueField p ω, Polynomial.eval r q = 0 := fun {q} hq0 hq1 => by
      have hlc : q.coeff 1 ≠ 0 := by rw [← hq1]; exact q.leadingCoeff_ne_zero.mpr hq0
      refine ⟨-(q.coeff 0) * (q.coeff 1)⁻¹, ?_⟩
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq1)]
      simp [mul_comm (q.coeff 1), hlc]
    by_cases ha1 : a.natDegree = 1
    · obtain ⟨r, hr_eval⟩ := hlin ha0 ha1
      exact hno_root r (by rw [hab, Polynomial.eval_mul, hr_eval, zero_mul])
    · have hb1 : b.natDegree = 1 := by omega
      obtain ⟨r, hr_eval⟩ := hlin hb0 hb1
      exact hno_root r (by rw [hab, Polynomial.eval_mul, hr_eval, mul_zero])
  obtain ⟨α, hα⟩ := exists_isPrimitiveG_C hk hf_monic hr
  let θ : ExtResidueField hk f := AdjoinRoot.root (polyReductionHom hk f)
  let cvec : Fin k → ExtResidueField hk f := fun j => if j.1 = 0 then 1 else θ
  let γ_val : GaloisRingExt f := galoisRingFromCoords hk hf_monic hr cvec
  have hγ_coords : galoisRingCoords hk hf_monic hr γ_val = cvec :=
    galoisRingCoords_galoisRingFromCoords hk hf_monic hr cvec
  have hγ_res : extResidueHom hk f γ_val = 1 := by
    rw [← galoisRingCoords_zero_eq_extResidueHom hk hf_monic hr, hγ_coords]
    rfl
  have hγ_unit : IsUnit γ_val :=
    (isUnit_iff_extResidueHom_ne_zero hk γ_val).mpr (by rw [hγ_res]; exact one_ne_zero)
  let γ : (GaloisRingExt f)ˣ := hγ_unit.unit
  have hγ_val_eq : (γ : GaloisRingExt f) = γ_val := rfl
  have hγ_mem : γ ∈ G_A hk f := by
    rw [mem_G_A_iff_coords_zero hk hf_monic hr, hγ_val_eq, hγ_coords]; rfl
  have hθ_root : Polynomial.eval₂ (algebraMap (ResidueField p ω) (ExtResidueField hk f)) θ
      (Polynomial.X ^ 3 + Polynomial.X + 1) = 0 := by
    calc
      Polynomial.eval₂ (algebraMap (ResidueField p ω) (ExtResidueField hk f)) θ
          (Polynomial.X ^ 3 + Polynomial.X + 1)
        = Polynomial.eval₂ (algebraMap (ResidueField p ω) (ExtResidueField hk f)) θ
            (polyReductionHom hk f) := by congr 1; exact hmap.symm
      _ = 0 := AdjoinRoot.eval₂_root _
  have hθ_ne : θ ≠ 0 := by
    intro h0
    have h1 := hθ_root
    rw [h0] at h1
    simp at h1
  have hγ_ne : γ ≠ 1 := by
    intro heq
    have h1 := congr_arg (fun u : (GaloisRingExt f)ˣ =>
      galoisRingCoords hk hf_monic hr (u : GaloisRingExt f) ⟨1, by decide⟩) heq
    rw [hγ_val_eq, hγ_coords, Units.val_one, galoisRingCoords_one] at h1
    exact hθ_ne h1
  have hli : LinearIndependent (ResidueField p ω) cvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g ⟨0, by decide⟩ • (1 : ExtResidueField hk f) + g ⟨1, by decide⟩ • θ = 0 := by
      have hg2 : ∑ i : Fin 2, g i • cvec i = 0 := hg
      rw [Fin.sum_univ_two] at hg2
      simpa [cvec] using hg2
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      by_contra h1
      have hθ_eq : θ = algebraMap (ResidueField p ω) (ExtResidueField hk f)
          (-(g ⟨0, by decide⟩) * (g ⟨1, by decide⟩)⁻¹) := by
        have hmul : algebraMap (ResidueField p ω) (ExtResidueField hk f) (g ⟨1, by decide⟩) * θ =
            algebraMap (ResidueField p ω) (ExtResidueField hk f) (-(g ⟨0, by decide⟩)) := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_right hsum
        have hinv : algebraMap (ResidueField p ω) (ExtResidueField hk f) (g ⟨1, by decide⟩) ≠ 0 :=
          (map_ne_zero _).mpr h1
        apply mul_left_cancel₀ hinv
        rw [hmul, ← map_mul, mul_left_comm, mul_inv_cancel₀ h1, mul_one]
      have hroot := hθ_root
      rw [hθ_eq] at hroot
      exact hno_root (-(g ⟨0, by decide⟩) * (g ⟨1, by decide⟩)⁻¹)
        ((RingHom.injective (algebraMap (ResidueField p ω) (ExtResidueField hk f)))
          (by simpa [Polynomial.eval_add, Polynomial.eval_pow] using hroot))
    have hg0 : g ⟨0, by decide⟩ = 0 := by
      rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hsum
      exact (RingHom.injective (algebraMap (ResidueField p ω) (ExtResidueField hk f)))
        (by simpa using hsum)
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hρ_eq : rankNumber hk hf_monic hr (γ : GaloisRingExt f) = 2 := by
    rw [rankNumber_eq_finrank_span, hγ_val_eq, hγ_coords, finrank_span_eq_card hli,
      Fintype.card_fin]
  have hz : 2 ∣ (p ^ ω.natDegree - 1) := by rw [hω_deg]; decide
  have hz2 : 2 ≤ 2 := le_rfl
  have hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) 2 := by
    rw [hω_deg, hf_deg]; decide
  have hs : Nat.Coprime 1 (p ^ (ω.natDegree * f.natDegree) - 1) := Nat.coprime_one_left _
  have hnot_cls : ¬ InSameCyclotomicClass α 2 1 1 α := by
    have h0 := not_inSameCyclotomicClass_pow_s hk hf_monic hr hα hz hs (u₁ := 0) (u₂ := 1)
      (by decide) (by decide) zero_ne_one
    simpa only [mul_zero, pow_zero, mul_one, pow_one] using h0
  refine ⟨p, hp, ω, hω, k, hk, f, hf_monic, hr, hf_irr, γ, hγ_mem, α, hα, 2, 1,
    by decide, hγ_ne, hρ_eq, by rw [hρ_eq]; decide, by rw [hρ_eq, hf_deg]; decide,
    hz, hz2, hcop, hs,
    by rw [seqPeriod_def, hω_deg, hf_deg]; decide,
    by rw [hω_deg, hf_deg, hρ_eq]; decide,
    (theorem3_3_optimal_fhs hk hf_monic hr hγ_mem hα hz hcop hs (Subgroup.one_mem _)).2.2.2,
    theorem3_4_optimal_pair hk hf_monic hr hγ_mem hα hz hcop hs (Subgroup.one_mem _) hα.1 hnot_cls,
    (theorem3_5_peng_fan_optimal_family hk hf_monic hr hγ_mem hα hz hcop hs).2⟩

end Papers.arxiv_1010_5291

