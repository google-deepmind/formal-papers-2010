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

public import Papers.arxiv_1010_5291.FrequencyHoppingBounds
public import Papers.arxiv_1010_5291.PolynomialResidueRing
public import Papers.arxiv_1010_5291.MSequenceTheory

/-!
# Section 3 (Parts 1–4): Cyclotomic Frequency-Hopping Sequences, Projective Cyclic Equivalence,
and Zero Weight

This module formalizes the first half of Section 3 (lines 259–370) of Wenping Ma and Shaohui Sun,
*"New Class of Optimal Frequency-Hopping Sequences by Polynomial Residue Class Rings"*
(`arXiv:1010.5291v1`).

## Main definitions and results

* `seqPeriod`, `betaElem`, `orderOf_betaElem`, `minimal_exp_betaElem_pow_eq_one`,
  `linearIndependent_extResidueHom_betaElem_pow`, `linearIndependent_betaElem_pow`: Section 3
  period parameter $n = (q^r - 1)/z$, element $\beta = \alpha^{z s} \in G_C$ of multiplicative
  order $n$, minimal degree $r$ such that $\beta^{q^d - 1} = 1$, and $F$-linear independence of
  $1, \beta, \dots, \beta^{r-1}$ (lines 260–271).
* `fhsSeq`, `fhsSeq_periodic`, `TraceAlphabet`, `card_traceAlphabet`, `fhsAlphabetSeq`,
  `fhsAlphabetFamily`: The frequency-hopping sequence
  $s^{(\gamma, g)}_i = \mathrm{Tr}^r_1(\gamma g \beta^i)$ of period $n$, its $q^\rho$-ary trace
  alphabet valuation, and the sequence family $\Gamma$ of Equation (4) (lines 272–282).
* `IsProjCyclicallyEquiv`, `isProjCyclicallyEquiv_iff_exists_G_PRC_mul_betaElem_pow`,
  `gcd_seqPeriod_eq`, `exists_G_PRC_mul_betaElem_pow`, `theorem3_1_projCyclicallyEquiv`:
  **Definition 7**, Equation (6) equivalence, and **Theorem 3** (every two sequences
  $s^{(\gamma, g)}$ and $s^{(\gamma, g')}$ with $g, g' \in G_C$ are projectively cyclically
  equivalent, lines 283–335).
* `array1Equiv`, `theorem3_2_zero_weight`, `theorem3_2_zero_weight_mul`: **Theorem 4** (zero
  weight $W_{0^k}(s^{(\gamma, g)}) = (q^{r-\rho} - 1)/z$ over one period $n$, lines 336–370).
-/

@[expose] public section

namespace Papers.arxiv_1010_5291

open scoped BigOperators Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {ω : (ZMod p)[X]} [Fact (Irreducible ω)]
variable {k : ℕ}

/-! ### Part 1: Section 3 Parameters, $\beta = \alpha^{z s}$, Order $n$, and Minimal Degree $r$
(lines 260–271) -/

variable (p ω) in
/-- The sequence period $n = (q^r - 1)/z$, where $q = p^m = p^{\deg(\omega)}$ and $r = \deg(f)$
(Section 3, line 261). -/
noncomputable def seqPeriod (f : (PolyResidueRing p ω k)[X]) (z : ℕ) : ℕ :=
  (p ^ (ω.natDegree * f.natDegree) - 1) / z

omit [Fact (Irreducible ω)] in
theorem seqPeriod_def (f : (PolyResidueRing p ω k)[X]) (z : ℕ) :
    seqPeriod p ω f z = (p ^ (ω.natDegree * f.natDegree) - 1) / z := by
  rfl

/-- The element $\beta = \alpha^{z s} \in GR^\times(\Re, r)$ (Section 3, line 267). -/
noncomputable def betaElem {f : (PolyResidueRing p ω k)[X]} (α : (GaloisRingExt f)ˣ) (z s : ℕ) :
    (GaloisRingExt f)ˣ :=
  α ^ (z * s)

/-- `Fintype` instance on the cyclic subgroup $G_C \le GR^\times(\Re, r)$ via
`G_C_mulEquiv_units`. -/
noncomputable scoped instance fintypeG_C (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)] :
    Fintype (G_C hk hf_monic hr) :=
  Fintype.ofEquiv (ExtResidueField hk f)ˣ (G_C_mulEquiv_units hk hf_monic hr).toEquiv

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

omit [Fact (Irreducible ω)] in
/-- Since $z \mid (q - 1) \mid (q^r - 1)$, the period $n = (q^r - 1)/z$ satisfies
$n \cdot z = q^r - 1$ (Section 3, line 261). -/
theorem seqPeriod_mul_eq (f : (PolyResidueRing p ω k)[X]) {z : ℕ}
    (hz : z ∣ (p ^ ω.natDegree - 1)) :
    seqPeriod p ω f z * z = p ^ (ω.natDegree * f.natDegree) - 1 :=
  Nat.div_mul_cancel (dvd_pow_mul_sub_one hz f.natDegree)

theorem seqPeriod_pos {f : (PolyResidueRing p ω k)[X]} (hr : 1 ≤ f.natDegree) {z : ℕ}
    (hz : z ∣ (p ^ ω.natDegree - 1)) :
    0 < seqPeriod p ω f z := by
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  have hz_le : z ≤ p ^ (ω.natDegree * f.natDegree) - 1 := by
    refine Nat.le_of_dvd ?_ (dvd_pow_mul_sub_one hz f.natDegree)
    have hq : 2 ≤ p ^ (ω.natDegree * f.natDegree) := by
      rw [pow_mul]
      calc
        2 ≤ (p ^ ω.natDegree) ^ 1 := by rw [pow_one]; exact two_le_q
        _ ≤ (p ^ ω.natDegree) ^ f.natDegree :=
          Nat.pow_le_pow_right q_pos hr
    omega
  exact Nat.div_pos hz_le hz_pos

/-- For a primitive generator $\alpha$ of $G_C$ and $\gcd(s, q^r - 1) = 1$, $\alpha^s$ has
multiplicative order $q^r - 1$. -/
theorem orderOf_alpha_pow_s (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {s : ℕ} (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    orderOf (α ^ s) = p ^ (ω.natDegree * f.natDegree) - 1 := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, pow_mul, ← hα.2, pow_orderOf_eq_one,
      one_pow]
  · have hdvd : orderOf α ∣ s * orderOf (α ^ s) :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact pow_orderOf_eq_one (α ^ s))
    rw [hα.2] at hdvd
    exact hs.symm.dvd_of_dvd_mul_left hdvd

/-- A power $(\beta)^d = (\alpha^{z s})^d$ equals $1$ if and only if the period
$n = (q^r - 1)/z$ divides $d$. -/
theorem betaElem_pow_eq_one_iff (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) (d : ℕ) :
    (betaElem α z s) ^ d = 1 ↔ seqPeriod p ω f z ∣ d := by
  rw [betaElem, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hα.2, ← seqPeriod_mul_eq f hz]
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  have hmul : z * s * d = (s * d) * z := by ring
  rw [hmul, mul_dvd_mul_iff_right hz_pos.ne']
  have hs_n : Nat.Coprime s (seqPeriod p ω f z) := by
    rw [← seqPeriod_mul_eq f hz] at hs
    exact hs.coprime_mul_right_right
  exact ⟨hs_n.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h s⟩

/-- The element $\beta = \alpha^{z s}$ has multiplicative order $n = (q^r - 1)/z$
(Section 3, lines 267, 319). -/
theorem orderOf_betaElem (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    orderOf (betaElem α z s) = seqPeriod p ω f z := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs]
  · rw [← betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs]
    exact pow_orderOf_eq_one (betaElem α z s)

theorem betaElem_mem_G_C (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α) (z s : ℕ) :
    betaElem α z s ∈ G_C hk hf_monic hr :=
  Subgroup.pow_mem _ hα.1 (z * s)

/-- **Minimal Degree Property of $\beta = \alpha^{z s}$** (Ma–Sun, Section 3, lines 267–270):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, and $\gcd(s, q^r - 1) = 1$,
$\beta^{q^r - 1} = 1$ and the minimal positive integer $d \ge 1$ satisfying
$\beta^{q^d - 1} = 1$ is $r = \deg(f)$. -/
theorem minimal_exp_betaElem_pow_eq_one (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    (betaElem α z s) ^ (p ^ (ω.natDegree * f.natDegree) - 1) = 1 ∧
      ∀ d : ℕ, 1 ≤ d → (betaElem α z s) ^ (p ^ (ω.natDegree * d) - 1) = 1 →
        f.natDegree ≤ d := by
  refine ⟨?_, fun d hd hpow => ?_⟩
  · rw [betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs, ← seqPeriod_mul_eq f hz]
    exact dvd_mul_right _ _
  · rw [betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs] at hpow
    have hq1_pos : 0 < p ^ ω.natDegree - 1 := q_sub_one_pos
    have hm1 : seqPeriod p ω f z * z ∣ (p ^ (ω.natDegree * d) - 1) * z :=
      mul_dvd_mul_right hpow z
    rw [seqPeriod_mul_eq f hz] at hm1
    have hR : ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) *
        (p ^ ω.natDegree - 1) = p ^ (ω.natDegree * f.natDegree) - 1 :=
      Nat.div_mul_cancel (q_sub_one_dvd_q_pow_sub_one f.natDegree)
    have hD : ((p ^ (ω.natDegree * d) - 1) / (p ^ ω.natDegree - 1)) *
        (p ^ ω.natDegree - 1) = p ^ (ω.natDegree * d) - 1 :=
      Nat.div_mul_cancel (q_sub_one_dvd_q_pow_sub_one d)
    have hm2 : ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) *
        (p ^ ω.natDegree - 1) ∣
        (((p ^ (ω.natDegree * d) - 1) / (p ^ ω.natDegree - 1)) * z) * (p ^ ω.natDegree - 1) := by
      rw [hR, mul_right_comm, hD]
      exact hm1
    rw [mul_dvd_mul_iff_right hq1_pos.ne'] at hm2
    have hm3 : ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) ∣
        ((p ^ (ω.natDegree * d) - 1) / (p ^ ω.natDegree - 1)) :=
      hcop.dvd_of_dvd_mul_right hm2
    have hm4 : p ^ (ω.natDegree * f.natDegree) - 1 ∣ p ^ (ω.natDegree * d) - 1 := by
      rw [← hR, ← hD]
      exact mul_dvd_mul_right hm3 (p ^ ω.natDegree - 1)
    have hqd_pos : 0 < p ^ (ω.natDegree * d) - 1 := by
      have h2 : 2 ≤ p ^ (ω.natDegree * d) := by
        rw [pow_mul]
        calc
          2 ≤ (p ^ ω.natDegree) ^ 1 := by rw [pow_one]; exact two_le_q
          _ ≤ (p ^ ω.natDegree) ^ d := Nat.pow_le_pow_right q_pos hd
      omega
    have hle := Nat.le_of_dvd hqd_pos hm4
    have hpow_le : (p ^ ω.natDegree) ^ f.natDegree ≤ (p ^ ω.natDegree) ^ d := by
      rw [← pow_mul, ← pow_mul]
      omega
    exact (Nat.pow_le_pow_iff_right (by linarith [two_le_q (p := p) (ω := ω)])).mp hpow_le

/-- **Linear Independence of $1, \bar{\beta}, \ldots, \bar{\beta}^{r-1}$ in $GF(p^{mr})$**
(Ma–Sun, Section 3, lines 267–270):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, and $\gcd(s, q^r - 1) = 1$,
the powers $1, \bar{\beta}, \ldots, \bar{\beta}^{r-1}$ of $\bar{\beta} = \mu_E(\beta)$ are
$F$-linearly independent (hence form an $F$-basis of $GF(p^{mr})$). -/
theorem linearIndependent_extResidueHom_betaElem_pow (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {α : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) {z s : ℕ}
    (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    LinearIndependent (ResidueField p ω)
      (fun i : Fin f.natDegree =>
        (extResidueHom hk f ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f)) ^
          (i : ℕ)) := by
  let F := ResidueField p ω
  let E := ExtResidueField hk f
  let b : E := extResidueHom hk f ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f)
  have hb_int : IsIntegral F b := Algebra.IsIntegral.isIntegral b
  let K : Subalgebra F E := Algebra.adjoin F {b}
  let hpb := Algebra.adjoin.powerBasis' hb_int
  let d : ℕ := (minpoly F b).natDegree
  have hd_pos : 1 ≤ d := (minpoly.irreducible hb_int).natDegree_pos
  have hK_dim : Module.finrank F K = d := by
    rw [PowerBasis.finrank hpb, Algebra.adjoin.powerBasis'_dim]
  have hK_card : Nat.card K = p ^ (ω.natDegree * d) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hK_dim, Nat.card_eq_fintype_card,
      card_residueField, ← pow_mul]
  have hK_field : IsField K :=
    Finite.isField_of_domain K
  let : Field K := hK_field.toField
  let bK : K := ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩
  have hbK_ne : bK ≠ 0 := by
    intro h0
    have hb0 : b = 0 := congr_arg Subtype.val h0
    have hu : IsUnit ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) := Units.isUnit _
    exact (isUnit_iff_extResidueHom_ne_zero hk _).mp hu hb0
  have hbK_pow : bK ^ (p ^ (ω.natDegree * d) - 1) = 1 := by
    let : Fintype K := Fintype.ofFinite K
    have hcard_u : Nat.card Kˣ = p ^ (ω.natDegree * d) - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
    have h1 := pow_card_eq_one (x := Units.mk0 bK hbK_ne)
    rw [← Nat.card_eq_fintype_card, hcard_u] at h1
    exact congr_arg Units.val h1
  have hb_pow : b ^ (p ^ (ω.natDegree * d) - 1) = 1 := congr_arg Subtype.val hbK_pow
  have hβ_pow : (betaElem α z s) ^ (p ^ (ω.natDegree * d) - 1) = 1 := by
    let u := (G_C_mulEquiv_units hk hf_monic hr).symm
      ⟨betaElem α z s, betaElem_mem_G_C hk hf_monic hr hα z s⟩
    have hu : ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) =
        extCoeffFieldEmbedding hk hf_monic hr (u : E) := by
      have h1 := (G_C_mulEquiv_units hk hf_monic hr).apply_symm_apply
        ⟨betaElem α z s, betaElem_mem_G_C hk hf_monic hr hα z s⟩
      rw [← coe_G_C_mulEquiv_units_apply hk hf_monic hr u, h1]
    have hbu : b = (u : E) := by
      change extResidueHom hk f _ = _
      rw [hu, extResidueHom_extCoeffFieldEmbedding]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu, ← map_pow, ← hbu, hb_pow, map_one, Units.val_one]
  have hr_le_d : f.natDegree ≤ d :=
    (minimal_exp_betaElem_pow_eq_one hk hf_monic hr hα hz hcop hs).2 d hd_pos hβ_pow
  have hli : LinearIndependent F (fun i : Fin d => b ^ (i : ℕ)) := by
    have hbasis := hpb.basis.linearIndependent
    have hmap := hbasis.map' K.val.toLinearMap (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
    have hdim : hpb.dim = d := Algebra.adjoin.powerBasis'_dim hb_int
    have hfun : (fun i : Fin d => b ^ (i : ℕ)) =
        (K.val.toLinearMap ∘ hpb.basis) ∘ (finCongr hdim.symm) := by
      ext i
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
        PowerBasis.basis_eq_pow, finCongr_apply, Fin.val_cast, SubmonoidClass.coe_pow]
      have hgen : (hpb.gen : E) = b := by
        dsimp only [hpb]
        rw [Algebra.adjoin.powerBasis'_gen]
      rw [hgen]
    rw [hfun]
    exact hmap.comp (finCongr hdim.symm) (finCongr hdim.symm).injective
  exact hli.comp (Fin.castLE hr_le_d) (Fin.castLE_injective hr_le_d)

/-- **Linear Independence of $1, \beta, \ldots, \beta^{r-1}$ over $F \simeq \{G_{PRC}, 0\}$**
(Ma–Sun, Section 3, lines 269–270):
No nontrivial linear combination $\sum_{i=0}^{r-1} \tau(c_i) \beta^i$ with $c_i \in F$ vanishes
in $GR(\Re, r)$. -/
theorem linearIndependent_betaElem_pow (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α) {z s : ℕ}
    (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    (c : Fin f.natDegree → ResidueField p ω)
    (hc : ∑ i : Fin f.natDegree,
      algebraMap (PolyResidueRing p ω k) (GaloisRingExt f) (coeffFieldEmbedding hk (c i)) *
        ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ (i : ℕ) = 0) :
    ∀ i : Fin f.natDegree, c i = 0 := by
  have hli := linearIndependent_extResidueHom_betaElem_pow hk hf_monic hr hα hz hcop hs
  have h0 := congr_arg (extResidueHom hk f) hc
  rw [map_sum, map_zero] at h0
  have hsmul : ∑ i : Fin f.natDegree,
      c i • (extResidueHom hk f ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f)) ^
        (i : ℕ) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← extCoeffFieldEmbedding_algebraMap hk hf_monic hr,
      extResidueHom_extCoeffFieldEmbedding, Algebra.smul_def]
  exact Fintype.linearIndependent_iff.mp hli c hsmul

/-! ### Part 2: Sequence $s^{(\gamma, g)}_i$, Periodicity, Alphabet Valuation, and Family $\Gamma$
(lines 272–282) -/

/-- The frequency-hopping sequence $s^{(\gamma, g)}_i = \mathrm{Tr}^r_1(\gamma g \beta^i)$ over
$\Re$, where $\beta = \alpha^{z s}$ (Section 3, lines 272–274). -/
noncomputable def fhsSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) (α g : (GaloisRingExt f)ˣ) (z s : ℕ) (i : ℕ) :
    PolyResidueRing p ω k :=
  traceToBase hk hf_monic hr
    (γ * (g : GaloisRingExt f) * ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i)

theorem fhsSeq_apply (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) (α g : (GaloisRingExt f)ˣ) (z s : ℕ) (i : ℕ) :
    fhsSeq hk hf_monic hr γ α g z s i =
      traceToBase hk hf_monic hr
        (γ * (g : GaloisRingExt f) *
          ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i) := by
  rfl

/-- The sequence $s^{(\gamma, g)}$ is periodic with period $n = (q^r - 1)/z$
(Section 3, lines 274–276). -/
theorem fhsSeq_periodic (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    (g : (GaloisRingExt f)ˣ) {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    Function.Periodic (fhsSeq hk hf_monic hr γ α g z s) (seqPeriod p ω f z) := by
  intro i
  unfold fhsSeq
  have h1 : (betaElem α z s) ^ (seqPeriod p ω f z) = 1 :=
    (betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs _).mpr dvd_rfl
  rw [pow_add, ← Units.val_pow_eq_pow_val (betaElem α z s) (seqPeriod p ω f z), h1,
    Units.val_one, mul_one]

/-- The $q^\rho$-ary trace-image alphabet of $s^{(\gamma, g)}$, defined as the subtype of
`linearTraceImage hk hf_monic hr γ` (Section 2 Definition 6 & Section 3 lines 373, 406). -/
abbrev TraceAlphabet (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) : Type :=
  { x : PolyResidueRing p ω k // x ∈ linearTraceImage hk hf_monic hr γ }

/-- The trace alphabet of $\gamma$ has cardinality $q^\rho = p^{\deg(\omega) \cdot \kappa(\gamma)}$
(Definition 6, lines 255–256, and Section 3, lines 373, 406). -/
theorem card_traceAlphabet (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) :
    Fintype.card (TraceAlphabet hk hf_monic hr γ) =
      p ^ (ω.natDegree * rankNumber hk hf_monic hr γ) := by
  rw [Fintype.card_coe, card_linearTraceImage]

/-- Every element $g \in G_C$ has coercion to $GR(\Re, r)$ in the image of
$\tau_E = \text{extCoeffFieldEmbedding}$. -/
theorem exists_extCoeffFieldEmbedding_of_mem_G_C (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) :
    ∃ u : (ExtResidueField hk f)ˣ,
      (g : GaloisRingExt f) =
        extCoeffFieldEmbedding hk hf_monic hr (u : ExtResidueField hk f) := by
  let u := (G_C_mulEquiv_units hk hf_monic hr).symm ⟨g, hg⟩
  refine ⟨u, ?_⟩
  have hu : G_C_mulEquiv_units hk hf_monic hr u = ⟨g, hg⟩ :=
    (G_C_mulEquiv_units hk hf_monic hr).apply_symm_apply ⟨g, hg⟩
  rw [← coe_G_C_mulEquiv_units_apply hk hf_monic hr u, hu]

/-- For $g \in G_C$ and $\alpha \in G_C$, every term $s^{(\gamma, g)}_i$ lies in
`linearTraceImage hk hf_monic hr γ`. -/
theorem fhsSeq_mem_linearTraceImage (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) (hg : g ∈ G_C hk hf_monic hr)
    (z s i : ℕ) :
    fhsSeq hk hf_monic hr γ α g z s i ∈ linearTraceImage hk hf_monic hr γ := by
  have hmem : g * (betaElem α z s) ^ i ∈ G_C hk hf_monic hr :=
    Subgroup.mul_mem _ hg (Subgroup.pow_mem _ (betaElem_mem_G_C hk hf_monic hr hα z s) i)
  obtain ⟨u, hu⟩ := exists_extCoeffFieldEmbedding_of_mem_G_C hk hf_monic hr hmem
  change fhsSeq hk hf_monic hr γ α g z s i ∈
    Finset.univ.image (fun x : ExtResidueField hk f =>
      traceToBase hk hf_monic hr (γ * extCoeffFieldEmbedding hk hf_monic hr x))
  rw [Finset.mem_image]
  refine ⟨(u : ExtResidueField hk f), Finset.mem_univ _, ?_⟩
  rw [fhsSeq, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu]

/-- The sequence $s^{(\gamma, g)}$ viewed as a sequence over its $q^\rho$-ary trace alphabet
`TraceAlphabet hk hf_monic hr γ`. -/
noncomputable def fhsAlphabetSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) (hg : g ∈ G_C hk hf_monic hr)
    (z s : ℕ) (i : ℕ) : TraceAlphabet hk hf_monic hr γ :=
  ⟨fhsSeq hk hf_monic hr γ α g z s i,
    fhsSeq_mem_linearTraceImage hk hf_monic hr γ hα hg z s i⟩

theorem fhsAlphabetSeq_periodic (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) (hg : g ∈ G_C hk hf_monic hr)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    Function.Periodic (fhsAlphabetSeq hk hf_monic hr γ hα hg z s) (seqPeriod p ω f z) := by
  intro i
  ext
  exact fhsSeq_periodic hk hf_monic hr γ hα g hz hs i

@[simp]
theorem hammingCorrelation_fhsAlphabetSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g₁ g₂ : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α)
    (hg₁ : g₁ ∈ G_C hk hf_monic hr) (hg₂ : g₂ ∈ G_C hk hf_monic hr)
    (ν z s t : ℕ) :
    hammingCorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg₁ z s)
      (fhsAlphabetSeq hk hf_monic hr γ hα hg₂ z s) t =
      hammingCorrelation ν (fhsSeq hk hf_monic hr γ α g₁ z s)
        (fhsSeq hk hf_monic hr γ α g₂ z s) t := by
  rw [hammingCorrelation_eq_card_filter, hammingCorrelation_eq_card_filter]
  unfold fhsAlphabetSeq
  simp [Subtype.ext_iff]

@[simp]
theorem maxAutocorrelation_fhsAlphabetSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) (hg : g ∈ G_C hk hf_monic hr)
    (ν z s : ℕ) :
    maxAutocorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg z s) =
      maxAutocorrelation ν (fhsSeq hk hf_monic hr γ α g z s) := by
  change (Finset.Ico 1 ν).sup (fun t => hammingCorrelation ν
    (fhsAlphabetSeq hk hf_monic hr γ hα hg z s)
    (fhsAlphabetSeq hk hf_monic hr γ hα hg z s) t) =
    (Finset.Ico 1 ν).sup (fun t => hammingCorrelation ν
      (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g z s) t)
  simp

@[simp]
theorem maxCrosscorrelation_fhsAlphabetSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g₁ g₂ : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α)
    (hg₁ : g₁ ∈ G_C hk hf_monic hr) (hg₂ : g₂ ∈ G_C hk hf_monic hr)
    (ν z s : ℕ) :
    maxCrosscorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg₁ z s)
      (fhsAlphabetSeq hk hf_monic hr γ hα hg₂ z s) =
      maxCrosscorrelation ν (fhsSeq hk hf_monic hr γ α g₁ z s)
        (fhsSeq hk hf_monic hr γ α g₂ z s) := by
  change (Finset.range ν).sup (fun t => hammingCorrelation ν
    (fhsAlphabetSeq hk hf_monic hr γ hα hg₁ z s)
    (fhsAlphabetSeq hk hf_monic hr γ hα hg₂ z s) t) =
    (Finset.range ν).sup (fun t => hammingCorrelation ν
      (fhsSeq hk hf_monic hr γ α g₁ z s) (fhsSeq hk hf_monic hr γ α g₂ z s) t)
  simp

@[simp]
theorem maxPairCorrelation_fhsAlphabetSeq (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α g₁ g₂ : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α)
    (hg₁ : g₁ ∈ G_C hk hf_monic hr) (hg₂ : g₂ ∈ G_C hk hf_monic hr)
    (ν z s : ℕ) :
    maxPairCorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg₁ z s)
      (fhsAlphabetSeq hk hf_monic hr γ hα hg₂ z s) =
      maxPairCorrelation ν (fhsSeq hk hf_monic hr γ α g₁ z s)
        (fhsSeq hk hf_monic hr γ α g₂ z s) := by
  change max (maxAutocorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg₁ z s))
    (max (maxAutocorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg₂ z s))
      (maxCrosscorrelation ν (fhsAlphabetSeq hk hf_monic hr γ hα hg₁ z s)
        (fhsAlphabetSeq hk hf_monic hr γ hα hg₂ z s))) =
    max (maxAutocorrelation ν (fhsSeq hk hf_monic hr γ α g₁ z s))
      (max (maxAutocorrelation ν (fhsSeq hk hf_monic hr γ α g₂ z s))
        (maxCrosscorrelation ν (fhsSeq hk hf_monic hr γ α g₁ z s)
          (fhsSeq hk hf_monic hr γ α g₂ z s)))
  simp

/-- **Equation (4)** (Ma–Sun, Section 3, lines 278–280):
The sequence family $\Gamma = \{s^{(\gamma, \alpha^{s u})} : 0 \le u < z\}$ valued in the
$q^\rho$-ary trace alphabet `TraceAlphabet hk hf_monic hr γ`. -/
noncomputable def fhsAlphabetFamily (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) (z s : ℕ) :
    Finset (ℕ → TraceAlphabet hk hf_monic hr γ) :=
  let _ : DecidableEq (ℕ → TraceAlphabet hk hf_monic hr γ) := Classical.typeDecidableEq _
  (Finset.range z).image (fun u =>
    fhsAlphabetSeq hk hf_monic hr γ hα (Subgroup.pow_mem _ hα.1 (s * u)) z s)

theorem fhsAlphabetFamily_def (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ}
    (hα : IsPrimitiveG_C hk hf_monic hr α) (z s : ℕ) :
    let _ : DecidableEq (ℕ → TraceAlphabet hk hf_monic hr γ) := Classical.typeDecidableEq _
    fhsAlphabetFamily hk hf_monic hr γ hα z s =
      (Finset.range z).image (fun u =>
        fhsAlphabetSeq hk hf_monic hr γ hα (Subgroup.pow_mem _ hα.1 (s * u)) z s) := by
  rfl

/-! ### Part 3: Definition 7 & Theorem 3 (Projective Cyclic Equivalence, lines 283–335) -/

/-- **Definition 7 (Equation (5))** (Ma–Sun, Section 3, lines 283–290):
Two sequences $S_1, S_2 : \mathbb{N} \to \Re$ are *projectively cyclically equivalent* if there
exist a shift $t \in \mathbb{N}$ and a scalar unit $\lambda \in G_{PRC}$ such that
$S_1(i) = \lambda S_2(i + t)$ for all $i \in \mathbb{N}$. -/
def IsProjCyclicallyEquiv (hk : 1 ≤ k) (S₁ S₂ : ℕ → PolyResidueRing p ω k) : Prop :=
  ∃ (t : ℕ) (lam : (PolyResidueRing p ω k)ˣ),
    lam ∈ G_PRC hk ∧ ∀ i : ℕ, S₁ i = (lam : PolyResidueRing p ω k) * S₂ (i + t)

/-- **Lines 323–329 ($e = \gcd(n, q - 1) = (q - 1)/z$)**:
Under $z \mid (q - 1)$ and $\gcd((q^r - 1)/(q - 1), z) = 1$,
$\gcd(n, q - 1) = (q - 1)/z$. -/
theorem gcd_seqPeriod_eq (f : (PolyResidueRing p ω k)[X]) {z : ℕ}
    (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z) :
    Nat.gcd (seqPeriod p ω f z) (p ^ ω.natDegree - 1) = (p ^ ω.natDegree - 1) / z := by
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  set q1 := p ^ ω.natDegree - 1
  set R := (p ^ (ω.natDegree * f.natDegree) - 1) / q1
  set e := q1 / z
  have he : z * e = q1 := Nat.mul_div_cancel' hz
  have hR : R * q1 = p ^ (ω.natDegree * f.natDegree) - 1 :=
    Nat.div_mul_cancel (q_sub_one_dvd_q_pow_sub_one f.natDegree)
  have hn : seqPeriod p ω f z = R * e := by
    apply Nat.eq_of_mul_eq_mul_right hz_pos
    rw [seqPeriod_mul_eq f hz, ← hR, ← he]
    ring
  rw [hn, ← he, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

/-- Every $c \in F^\times$ lifts to a unit $\lambda \in G_{PRC}$ whose coercion to $\Re$ is
$\tau(c) = \text{coeffFieldEmbedding } hk\ c$. -/
theorem exists_mem_G_PRC_coe_eq_coeffFieldEmbedding (hk : 1 ≤ k)
    (c : (ResidueField p ω)ˣ) :
    ∃ lam : (PolyResidueRing p ω k)ˣ,
      lam ∈ G_PRC hk ∧
        (lam : PolyResidueRing p ω k) = coeffFieldEmbedding hk (c : ResidueField p ω) :=
  ⟨Units.map (coeffFieldEmbedding hk).toMonoidHom c, ⟨c, rfl⟩, rfl⟩

/-- **Equation (6) & Group Surjectivity ($N_1 = 1$)** (Ma–Sun, Section 3, lines 302–334):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, and $\gcd(s, q^r - 1) = 1$,
every element $h \in G_C$ can be written as $\lambda \cdot \beta^t$ for some $c \in F^\times$
(corresponding to $\lambda \in G_{PRC}$) and $0 \le t < n = (q^r - 1)/z$. -/
theorem exists_G_PRC_mul_betaElem_pow (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr)
    (hg' : g' ∈ G_C hk hf_monic hr) :
    ∃ (c : (ResidueField p ω)ˣ) (t : Fin (seqPeriod p ω f z)),
      (g : GaloisRingExt f) =
        algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
          (coeffFieldEmbedding hk (c : ResidueField p ω)) *
          (g' : GaloisRingExt f) *
          ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ (t : ℕ) := by
  set q1 := p ^ ω.natDegree - 1
  set R := (p ^ (ω.natDegree * f.natDegree) - 1) / q1
  set e := q1 / z
  set n := seqPeriod p ω f z
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  have hq1_pos : 0 < q1 := q_sub_one_pos
  have he_mul : z * e = q1 := Nat.mul_div_cancel' hz
  have he_pos : 0 < e := Nat.pos_of_mul_pos_left (he_mul.symm ▸ hq1_pos)
  have hR_mul : R * q1 = p ^ (ω.natDegree * f.natDegree) - 1 :=
    Nat.div_mul_cancel (q_sub_one_dvd_q_pow_sub_one f.natDegree)
  have hn_eq : n = R * e := by
    apply Nat.eq_of_mul_eq_mul_right hz_pos
    rw [seqPeriod_mul_eq f hz, ← hR_mul, ← he_mul]
    ring
  have hR_pos : 0 < R := by
    have hn_pos : 0 < n := seqPeriod_pos hr hz
    rw [hn_eq] at hn_pos
    exact Nat.pos_of_mul_pos_right hn_pos
  let ι : (ResidueField p ω)ˣ →* G_C hk hf_monic hr :=
    (G_C_mulEquiv_units hk hf_monic hr).toMonoidHom.comp
      (Units.map (algebraMap (ResidueField p ω) (ExtResidueField hk f)).toMonoidHom)
  have hι_inj : Function.Injective ι := by
    refine (G_C_mulEquiv_units hk hf_monic hr).injective.comp ?_
    intro c₁ c₂ hc
    ext
    exact (algebraMap (ResidueField p ω) (ExtResidueField hk f)).injective
      (congr_arg Units.val hc)
  have hι_pow : ∀ c : (ResidueField p ω)ˣ, (ι c) ^ q1 = 1 := by
    intro c
    rw [← map_pow]
    have hc : c ^ q1 = 1 := by
      have hcard : Fintype.card (ResidueField p ω)ˣ = q1 := by
        rw [Fintype.card_units, card_residueField]
      rw [← hcard, pow_card_eq_one]
    rw [hc, map_one]
  let β_G : G_C hk hf_monic hr := ⟨betaElem α z s, betaElem_mem_G_C hk hf_monic hr hα z s⟩
  let Φ : (ResidueField p ω)ˣ × Fin n → G_C hk hf_monic hr :=
    fun p => ι p.1 * β_G ^ (p.2 : ℕ)
  let Ψ : (ResidueField p ω)ˣ × Fin n → G_C hk hf_monic hr × Fin e :=
    fun p => (Φ p, ⟨(p.2 : ℕ) / R,
      (Nat.div_lt_iff_lt_mul hR_pos).mpr (by rw [mul_comm, ← hn_eq]; exact p.2.2)⟩)
  have h_mod_eq : ∀ {t₁ t₂ : ℕ}, β_G ^ t₁ * (β_G ^ t₂)⁻¹ ∈ MonoidHom.range ι →
      t₁ % R = t₂ % R := by
    rintro t₁ t₂ ⟨c, hc⟩
    have h1 : (β_G ^ t₁ * (β_G ^ t₂)⁻¹) ^ q1 = 1 := by
      rw [← hc, hι_pow]
    rw [mul_pow, inv_pow, mul_inv_eq_one, ← pow_mul, ← pow_mul] at h1
    have h1_val : (betaElem α z s) ^ (t₁ * q1) = (betaElem α z s) ^ (t₂ * q1) :=
      congr_arg Subtype.val h1
    have hdvd_diff : ∀ {a b : ℕ}, a ≤ b →
        (betaElem α z s) ^ (a * q1) = (betaElem α z s) ^ (b * q1) → R ∣ (b - a) := by
      intro a b hab heq
      have hsub : (betaElem α z s) ^ ((b - a) * q1) = 1 := by
        apply mul_left_cancel (a := (betaElem α z s) ^ (a * q1))
        rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hab, heq, mul_one]
      rw [betaElem_pow_eq_one_iff hk hf_monic hr hα hz hs] at hsub
      have hsub' : (R * e) ∣ ((b - a) * z) * e := by
        rw [← hn_eq, mul_assoc, he_mul]
        exact hsub
      rw [mul_dvd_mul_iff_right he_pos.ne'] at hsub'
      exact hcop.dvd_of_dvd_mul_right hsub'
    rcases le_total t₁ t₂ with hle | hle
    · obtain ⟨m, hm⟩ := hdvd_diff hle h1_val
      have ht₂ : t₂ = t₁ + R * m := by omega
      rw [ht₂, Nat.add_mul_mod_self_left]
    · obtain ⟨m, hm⟩ := hdvd_diff hle h1_val.symm
      have ht₁ : t₁ = t₂ + R * m := by omega
      rw [ht₁, Nat.add_mul_mod_self_left]
  have hΨ_bij : Function.Bijective Ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h_eq
      have hΦ_eq : ι c₁ * β_G ^ (t₁ : ℕ) = ι c₂ * β_G ^ (t₂ : ℕ) :=
        congr_arg Prod.fst h_eq
      have hdiv_eq : (t₁ : ℕ) / R = (t₂ : ℕ) / R :=
        congr_arg (fun p => (p.2 : ℕ)) h_eq
      have hmem_range : β_G ^ (t₁ : ℕ) * (β_G ^ (t₂ : ℕ))⁻¹ ∈ MonoidHom.range ι := by
        refine ⟨c₁⁻¹ * c₂, ?_⟩
        rw [map_mul, map_inv]
        calc
          (ι c₁)⁻¹ * ι c₂
            = (ι c₁)⁻¹ * (ι c₂ * β_G ^ (t₂ : ℕ)) * (β_G ^ (t₂ : ℕ))⁻¹ := by group
          _ = (ι c₁)⁻¹ * (ι c₁ * β_G ^ (t₁ : ℕ)) * (β_G ^ (t₂ : ℕ))⁻¹ := by rw [← hΦ_eq]
          _ = β_G ^ (t₁ : ℕ) * (β_G ^ (t₂ : ℕ))⁻¹ := by group
      have hmod := h_mod_eq hmem_range
      have ht_val : (t₁ : ℕ) = (t₂ : ℕ) := by
        rw [← Nat.div_add_mod (t₁ : ℕ) R, ← Nat.div_add_mod (t₂ : ℕ) R, hdiv_eq, hmod]
      have ht : t₁ = t₂ := Fin.ext ht_val
      subst ht
      have hc : c₁ = c₂ := hι_inj (mul_right_cancel hΦ_eq)
      subst hc
      rfl
    · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_units, card_residueField,
        Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        card_G_C hk hf_monic hr]
      change q1 * n = (p ^ (ω.natDegree * f.natDegree) - 1) * e
      rw [← seqPeriod_mul_eq f hz, ← he_mul]
      ring
  let target : G_C hk hf_monic hr := ⟨g * g'⁻¹, Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hg')⟩
  obtain ⟨⟨c, t⟩, hct⟩ := hΨ_bij.2 (target, ⟨0, he_pos⟩)
  have hΦ_ct : ι c * β_G ^ (t : ℕ) = target := congr_arg Prod.fst hct
  refine ⟨c, t, ?_⟩
  have h_units : (ι c).1 * (betaElem α z s) ^ (t : ℕ) = g * g'⁻¹ :=
    congr_arg Subtype.val hΦ_ct
  have hg_eq : g = (ι c).1 * g' * (betaElem α z s) ^ (t : ℕ) := by
    rw [mul_right_comm ((ι c).1) g', h_units, inv_mul_cancel_right]
  have h_coe := congr_arg (fun u : (GaloisRingExt f)ˣ => (u : GaloisRingExt f)) hg_eq
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h_coe
  have hι_coe : ((ι c).1 : GaloisRingExt f) =
      algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
        (coeffFieldEmbedding hk (c : ResidueField p ω)) := by
    change (((G_C_mulEquiv_units hk hf_monic hr
      (Units.map (algebraMap (ResidueField p ω) (ExtResidueField hk f)).toMonoidHom c) :
      G_C hk hf_monic hr) : (GaloisRingExt f)ˣ) : GaloisRingExt f) = _
    rw [coe_G_C_mulEquiv_units_apply, Units.coe_map]
    exact extCoeffFieldEmbedding_algebraMap hk hf_monic hr (c : ResidueField p ω)
  rwa [hι_coe] at h_coe

/-- **Theorem 3** (Ma–Sun, Section 3, lines 293–335):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, and $\gcd(s, q^r - 1) = 1$,
for any $g, g' \in G_C$ (and in particular any two sequences in $\Gamma$), the sequences
$s^{(\gamma, g)}$ and $s^{(\gamma, g')}$ are projectively cyclically equivalent. -/
theorem theorem3_1_projCyclicallyEquiv (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr)
    (hg' : g' ∈ G_C hk hf_monic hr) :
    IsProjCyclicallyEquiv hk
      (fhsSeq hk hf_monic hr γ α g z s) (fhsSeq hk hf_monic hr γ α g' z s) := by
  obtain ⟨c, t, h_eq⟩ := exists_G_PRC_mul_betaElem_pow hk hf_monic hr hα hz hcop hs hg hg'
  obtain ⟨lam, hlam_mem, hlam_coe⟩ := exists_mem_G_PRC_coe_eq_coeffFieldEmbedding hk c
  refine ⟨(t : ℕ), lam, hlam_mem, fun i => ?_⟩
  unfold fhsSeq
  rw [h_eq, hlam_coe, pow_add]
  have hmul :
      γ * (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
        (coeffFieldEmbedding hk (c : ResidueField p ω)) * (g' : GaloisRingExt f) *
        ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ (t : ℕ)) *
        ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i =
      algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
        (coeffFieldEmbedding hk (c : ResidueField p ω)) *
        (γ * (g' : GaloisRingExt f) *
          (((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i *
            ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ (t : ℕ))) := by ring
  rw [hmul, traceToBase_coeffFieldEmbedding_mul]

/-- **Equation (6) (Exact Characterization of Projective Cyclic Equivalence)**
(Ma–Sun, Section 3, lines 298–302):
For $\gamma \in G_A$ and $g, g' \in G_C$, the sequences $s^{(\gamma, g)}$ and $s^{(\gamma, g')}$
are projectively cyclically equivalent if and only if $g = \lambda g' \beta^t$ for some
$\lambda \in G_{PRC}$ and $t \in \mathbb{N}$. -/
theorem isProjCyclicallyEquiv_iff_exists_G_PRC_mul_betaElem_pow (hk : 1 ≤ k)
    {f : (PolyResidueRing p ω k)[X]} (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree)
    [Fact (IsBasicIrreducible hk f)] {γ : (GaloisRingExt f)ˣ} (hγ : γ ∈ G_A hk f)
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α) {z s : ℕ}
    (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g g' : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr)
    (hg' : g' ∈ G_C hk hf_monic hr) :
    IsProjCyclicallyEquiv hk
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g z s)
        (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g' z s) ↔
      ∃ (c : (ResidueField p ω)ˣ) (t : ℕ),
        (g : GaloisRingExt f) =
          algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
            (coeffFieldEmbedding hk (c : ResidueField p ω)) *
            (g' : GaloisRingExt f) *
            ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ t := by
  constructor
  · rintro ⟨t, lam, hlam, hseq⟩
    obtain ⟨c, rfl⟩ := MonoidHom.mem_range.mp hlam
    refine ⟨c, t, ?_⟩
    let F := ResidueField p ω
    let E := ExtResidueField hk f
    let b : E := extResidueHom hk f ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f)
    let diff : E :=
      extResidueHom hk f (g : GaloisRingExt f) -
        algebraMap F E (c : F) * extResidueHom hk f (g' : GaloisRingExt f) * b ^ t
    have hγ0 : extResidueHom hk f (γ : GaloisRingExt f) = 1 := by
      rw [← galoisRingCoords_zero_eq_extResidueHom hk hf_monic hr]
      exact (mem_G_A_iff_coords_zero hk hf_monic hr γ).mp hγ
    have htr_pow : ∀ i : Fin f.natDegree, Algebra.trace F E (diff * b ^ (i : ℕ)) = 0 := by
      intro i
      have hi := congr_arg (fun a => polyResidueCoords hk a ⟨0, hk⟩) (hseq (i : ℕ))
      rw [polyResidueCoords_zero_eq_residueHom, polyResidueCoords_zero_eq_residueHom] at hi
      have hLHS : residueHom hk (fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g z s (i : ℕ)) =
          Algebra.trace F E (extResidueHom hk f (g : GaloisRingExt f) * b ^ (i : ℕ)) := by
        rw [← polyResidueCoords_zero_eq_residueHom hk, fhsSeq_apply, polyResidueCoords_traceToBase,
          galoisRingCoords_zero_eq_extResidueHom, map_mul (extResidueHom hk f),
          map_mul (extResidueHom hk f), map_pow (extResidueHom hk f), hγ0, one_mul]
      have hRHS : residueHom hk
          (((Units.map (coeffFieldEmbedding hk).toMonoidHom c : (PolyResidueRing p ω k)ˣ) :
            PolyResidueRing p ω k) *
            fhsSeq hk hf_monic hr (γ : GaloisRingExt f) α g' z s ((i : ℕ) + t)) =
          Algebra.trace F E
            ((algebraMap F E (c : F) * extResidueHom hk f (g' : GaloisRingExt f) * b ^ t) *
              b ^ (i : ℕ)) := by
        have hlam_res : residueHom hk
            ((Units.map (coeffFieldEmbedding hk).toMonoidHom c : (PolyResidueRing p ω k)ˣ) :
              PolyResidueRing p ω k) = (c : F) := by
          rw [Units.coe_map]; exact residueHom_coeffFieldEmbedding hk (c : F)
        rw [map_mul (residueHom hk), hlam_res,
          ← polyResidueCoords_zero_eq_residueHom hk, fhsSeq_apply, polyResidueCoords_traceToBase,
          galoisRingCoords_zero_eq_extResidueHom, map_mul (extResidueHom hk f),
          map_mul (extResidueHom hk f), map_pow (extResidueHom hk f), hγ0, one_mul,
          ← smul_eq_mul (c : F), ← LinearMap.map_smul, Algebra.smul_def, pow_add]
        congr 1; ring
      rw [hLHS, hRHS] at hi
      rw [show diff * b ^ (i : ℕ) =
        extResidueHom hk f (g : GaloisRingExt f) * b ^ (i : ℕ) -
          (algebraMap F E (c : F) * extResidueHom hk f (g' : GaloisRingExt f) * b ^ t) *
            b ^ (i : ℕ) by dsimp only [diff]; ring, map_sub, hi, sub_self]
    have hli := linearIndependent_extResidueHom_betaElem_pow hk hf_monic hr hα hz hcop hs
    have hspan : Submodule.span F (Set.range (fun i : Fin f.natDegree => b ^ (i : ℕ))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_extResidueField hk hf_monic]
    have hdiff0 : diff = 0 := by
      apply (traceForm_nondegenerate F E).1 diff
      intro x
      have hx : x ∈ Submodule.span F (Set.range (fun i : Fin f.natDegree => b ^ (i : ℕ))) := by
        rw [hspan]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨coeffs, rfl⟩ := hx
      rw [Algebra.traceForm_apply, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_smul_comm, LinearMap.map_smul, htr_pow i, smul_zero]
    have hbar_eq : extResidueHom hk f (g : GaloisRingExt f) =
        algebraMap F E (c : F) * extResidueHom hk f (g' : GaloisRingExt f) * b ^ t :=
      sub_eq_zero.mp hdiff0
    obtain ⟨ug, hug⟩ := exists_extCoeffFieldEmbedding_of_mem_G_C hk hf_monic hr hg
    obtain ⟨ug', hug'⟩ := exists_extCoeffFieldEmbedding_of_mem_G_C hk hf_monic hr hg'
    obtain ⟨uβ, huβ⟩ := exists_extCoeffFieldEmbedding_of_mem_G_C hk hf_monic hr
      (betaElem_mem_G_C hk hf_monic hr hα z s)
    have hres_g : extResidueHom hk f (g : GaloisRingExt f) = (ug : E) := by
      rw [hug, extResidueHom_extCoeffFieldEmbedding]
    have hres_g' : extResidueHom hk f (g' : GaloisRingExt f) = (ug' : E) := by
      rw [hug', extResidueHom_extCoeffFieldEmbedding]
    have hres_β : b = (uβ : E) := by
      change extResidueHom hk f _ = _
      rw [huβ, extResidueHom_extCoeffFieldEmbedding]
    rw [hug, ← hres_g, hbar_eq, map_mul, map_mul, map_pow, extCoeffFieldEmbedding_algebraMap,
      hres_g', ← hug', hres_β, ← huβ]
  · rintro ⟨c, t, h_eq⟩
    obtain ⟨lam, hlam_mem, hlam_coe⟩ := exists_mem_G_PRC_coe_eq_coeffFieldEmbedding hk c
    refine ⟨t, lam, hlam_mem, fun i => ?_⟩
    unfold fhsSeq
    rw [h_eq, hlam_coe, pow_add]
    have hmul :
        (γ : GaloisRingExt f) * (algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
          (coeffFieldEmbedding hk (c : ResidueField p ω)) * (g' : GaloisRingExt f) *
          ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ t) *
          ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i =
        algebraMap (PolyResidueRing p ω k) (GaloisRingExt f)
          (coeffFieldEmbedding hk (c : ResidueField p ω)) *
          ((γ : GaloisRingExt f) * (g' : GaloisRingExt f) *
            (((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ i *
              ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ t)) := by ring
    rw [hmul, traceToBase_coeffFieldEmbedding_mul]

/-! ### Part 4: Theorem 4 (Zero Weight in One Period, lines 336–370) -/

omit [Fact p.Prime] [Fact (Irreducible ω)] in
private lemma hammingHit_eq_of_iff {F₁ F₂ : Type*} [DecidableEq F₁] [DecidableEq F₂]
    {a₁ b₁ : F₁} {a₂ b₂ : F₂} (h : a₁ = b₁ ↔ a₂ = b₂) :
    hammingHit a₁ b₁ = hammingHit a₂ b₂ := by
  by_cases h₂ : a₂ = b₂
  · rw [hammingHit_eq_one_iff.mpr (h.mpr h₂), hammingHit_eq_one_iff.mpr h₂]
  · rw [hammingHit_eq_zero_iff.mpr (mt h.mp h₂), hammingHit_eq_zero_iff.mpr h₂]

/-- Projectively cyclically equivalent periodic sequences of period $\nu > 0$ have identical
zero weights $W_{0^k}$ in one period (Section 3, lines 366–368). -/
theorem periodWeight_zero_eq_of_isProjCyclicallyEquiv (hk : 1 ≤ k) {ν : ℕ} (hν : 0 < ν)
    {S₁ S₂ : ℕ → PolyResidueRing p ω k} (hper : Function.Periodic S₂ ν)
    (heq : IsProjCyclicallyEquiv hk S₁ S₂) :
    periodWeight ν S₁ 0 = periodWeight ν S₂ 0 := by
  obtain ⟨t, lam, _, hS⟩ := heq
  have h_iff : ∀ i : ℕ, S₁ i = 0 ↔ S₂ ((i + t) % ν) = 0 := by
    intro i
    rw [hS i, Units.mul_right_eq_zero]
    have hmod : S₂ ((i + t) % ν) = S₂ (i + t) := by
      conv_rhs => rw [← Nat.div_add_mod (i + t) ν, mul_comm, add_comm]
      exact (hper.nat_mul ((i + t) / ν) ((i + t) % ν)).symm
    rw [hmod]
  change symbolCount ν S₁ 0 = symbolCount ν S₂ 0
  simp only [symbolCount_eq_sum_hammingHit]
  have h1 : ∀ i : ℕ, hammingHit (S₁ i) 0 = hammingHit (S₂ ((i + t) % ν)) 0 :=
    fun i => hammingHit_eq_of_iff (h_iff i)
  simp_rw [h1]
  refine Finset.sum_nbij' (fun i => (i + t) % ν) (fun j => (j + (ν - t % ν)) % ν)
    ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hν)
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hν)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.mod_add_mod]
    have h2 : i + t + (ν - t % ν) = i + ν * (t / ν + 1) := by
      have := Nat.div_add_mod t ν; have := Nat.mod_lt t hν
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.mod_add_mod]
    have h2 : j + (ν - t % ν) + t = j + ν * (t / ν + 1) := by
      have := Nat.div_add_mod t ν; have := Nat.mod_lt t hν
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · intro j _
    rfl

/-- **Array 1 Bijection** (Ma–Sun, Section 3, lines 339–355):
The $z \times n$ array $(u, j) \mapsto \alpha^{s u} \beta^j$ is a bijection from
$\mathrm{Fin}\ z \times \mathrm{Fin}\ n$ onto $G_C$. -/
noncomputable def array1Equiv (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1)) :
    Fin z × Fin (seqPeriod p ω f z) ≃ G_C hk hf_monic hr :=
  Equiv.ofBijective
    (fun p => ⟨α ^ (s * (p.1 : ℕ)) * (betaElem α z s) ^ (p.2 : ℕ),
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hα.1 _)
        (Subgroup.pow_mem _ (betaElem_mem_G_C hk hf_monic hr hα z s) _)⟩) (by
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h_eq
    have hval : (α ^ s) ^ ((u₁ : ℕ) + z * (j₁ : ℕ)) = (α ^ s) ^ ((u₂ : ℕ) + z * (j₂ : ℕ)) := by
      have h1 := congr_arg Subtype.val h_eq
      dsimp only [betaElem] at h1
      calc
        (α ^ s) ^ ((u₁ : ℕ) + z * (j₁ : ℕ))
          = α ^ (s * (u₁ : ℕ)) * (α ^ (z * s)) ^ (j₁ : ℕ) := by
            rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm z s, mul_assoc]
        _ = α ^ (s * (u₂ : ℕ)) * (α ^ (z * s)) ^ (j₂ : ℕ) := h1
        _ = (α ^ s) ^ ((u₂ : ℕ) + z * (j₂ : ℕ)) := by
            rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm z s, mul_assoc]
    have hlt : ∀ (u : Fin z) (j : Fin (seqPeriod p ω f z)),
        (u : ℕ) + z * (j : ℕ) < orderOf (α ^ s) := fun u j => by
      rw [orderOf_alpha_pow_s hk hf_monic hr hα hs, ← seqPeriod_mul_eq f hz]
      have hu : (u : ℕ) < z := u.2; have hj : (j : ℕ) + 1 ≤ seqPeriod p ω f z := j.2; nlinarith
    have hexp : (u₁ : ℕ) + z * (j₁ : ℕ) = (u₂ : ℕ) + z * (j₂ : ℕ) :=
      pow_injOn_Iio_orderOf (hlt u₁ j₁) (hlt u₂ j₂) hval
    have hu_eq : (u₁ : ℕ) = (u₂ : ℕ) := by
      have hmod := congr_arg (· % z) hexp
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt u₁.2, Nat.mod_eq_of_lt u₂.2] at hmod
    have hj_eq : (j₁ : ℕ) = (j₂ : ℕ) := by
      rw [hu_eq] at hexp; exact Nat.eq_of_mul_eq_mul_left hz_pos (Nat.add_left_cancel hexp)
    exact Prod.ext (Fin.ext hu_eq) (Fin.ext hj_eq)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_G_C hk hf_monic hr, mul_comm, seqPeriod_mul_eq f hz])

/-- **Theorem 4 (Zero Weight in One Period)** (Ma–Sun, Section 3, lines 336–370):
Under $z \mid (q - 1)$, $\gcd((q^r - 1)/(q - 1), z) = 1$, and $\gcd(s, q^r - 1) = 1$,
for every $g \in G_C$, the number of zeros of $s^{(\gamma, g)}$ in one period
$n = (q^r - 1)/z$ is $W_{0^k}(s^{(\gamma, g)}) = (q^{r - \rho} - 1)/z$. -/
theorem theorem3_2_zero_weight (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) :
    periodWeight (seqPeriod p ω f z) (fhsSeq hk hf_monic hr γ α g z s) 0 =
      (p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1) / z := by
  have hz_pos : 0 < z := pos_of_dvd_q_sub_one hz
  have hn_pos : 0 < seqPeriod p ω f z := seqPeriod_pos hr hz
  set n := seqPeriod p ω f z
  have hrow_eq : ∀ u : Fin z,
      periodWeight n (fhsSeq hk hf_monic hr γ α (α ^ (s * (u : ℕ))) z s) 0 =
        periodWeight n (fhsSeq hk hf_monic hr γ α g z s) 0 := fun u =>
    periodWeight_zero_eq_of_isProjCyclicallyEquiv hk hn_pos
      (fhsSeq_periodic hk hf_monic hr γ hα g hz hs)
      (theorem3_1_projCyclicallyEquiv hk hf_monic hr γ hα hz hcop hs
        (Subgroup.pow_mem _ hα.1 _) hg)
  have hsum_rows :
      ((Finset.univ : Finset (Fin z × Fin n)).filter (fun p =>
        fhsSeq hk hf_monic hr γ α (α ^ (s * (p.1 : ℕ))) z s (p.2 : ℕ) = 0)).card =
      z * periodWeight n (fhsSeq hk hf_monic hr γ α g z s) 0 := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    have hinner : ∀ u : Fin z,
        (∑ j : Fin n, if fhsSeq hk hf_monic hr γ α (α ^ (s * (u : ℕ))) z s (j : ℕ) = 0
          then 1 else 0) =
        periodWeight n (fhsSeq hk hf_monic hr γ α g z s) 0 := fun u => by
      rw [← hrow_eq u]
      change (∑ j : Fin n, if fhsSeq hk hf_monic hr γ α (α ^ (s * (u : ℕ))) z s (j : ℕ) = 0
        then 1 else 0) =
        ((Finset.range n).filter (fun i =>
          fhsSeq hk hf_monic hr γ α (α ^ (s * (u : ℕ))) z s i = 0)).card
      rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let e1 := array1Equiv hk hf_monic hr hα hz hs
  let e2 := (G_C_mulEquiv_units hk hf_monic hr).toEquiv.symm
  let e3 := (primitivePowEquiv hα).symm
  let E : Fin z × Fin n ≃ Fin (p ^ (ω.natDegree * f.natDegree) - 1) := (e1.trans e2).trans e3
  have hE_eq : ∀ p : Fin z × Fin n,
      fhsSeq hk hf_monic hr γ α (α ^ (s * (p.1 : ℕ))) z s (p.2 : ℕ) =
        mSequence hk hf_monic hr γ α (E p : ℕ) := fun p => by
    unfold fhsSeq
    change traceToBase hk hf_monic hr
      (γ * ((α ^ (s * (p.1 : ℕ)) : (GaloisRingExt f)ˣ) : GaloisRingExt f) *
        ((betaElem α z s : (GaloisRingExt f)ˣ) : GaloisRingExt f) ^ (p.2 : ℕ)) =
      traceToBase hk hf_monic hr (γ * ((α ^ (E p : ℕ) : (GaloisRingExt f)ˣ) : GaloisRingExt f))
    congr 1; rw [mul_assoc]; congr 1
    change (((e1 p : G_C hk hf_monic hr) : (GaloisRingExt f)ˣ) : GaloisRingExt f) =
      ((α ^ (E p : ℕ) : (GaloisRingExt f)ˣ) : GaloisRingExt f)
    have h1 : primitivePowEquiv hα (E p) = e2 (e1 p) :=
      (primitivePowEquiv hα).apply_symm_apply (e2 (e1 p))
    have h2 : G_C_mulEquiv_units hk hf_monic hr (e2 (e1 p)) = e1 p :=
      (G_C_mulEquiv_units hk hf_monic hr).apply_symm_apply (e1 p)
    rw [← extCoeffFieldEmbedding_primitiveResidueUnit_pow hα (E p : ℕ),
      ← primitivePowEquiv_apply, h1, ← coe_G_C_mulEquiv_units_apply hk hf_monic hr (e2 (e1 p)), h2]
  have hcard_E :
      ((Finset.univ : Finset (Fin z × Fin n)).filter (fun p =>
        fhsSeq hk hf_monic hr γ α (α ^ (s * (p.1 : ℕ))) z s (p.2 : ℕ) = 0)).card =
      periodWeight (p ^ (ω.natDegree * f.natDegree) - 1) (mSequence hk hf_monic hr γ α) 0 := by
    change ((Finset.univ : Finset (Fin z × Fin n)).filter (fun p =>
        fhsSeq hk hf_monic hr γ α (α ^ (s * (p.1 : ℕ))) z s (p.2 : ℕ) = 0)).card =
      ((Finset.range (p ^ (ω.natDegree * f.natDegree) - 1)).filter (fun i =>
        mSequence hk hf_monic hr γ α i = 0)).card
    rw [Finset.card_filter, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun i =>
        if mSequence hk hf_monic hr γ α i = 0 then 1 else 0)]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      (Equiv.sum_comp E (fun i : Fin (p ^ (ω.natDegree * f.natDegree) - 1) =>
        if mSequence hk hf_monic hr γ α (i : ℕ) = 0 then (1 : ℕ) else 0))
    simp [hE_eq p]
  rw [hcard_E, theorem2_2_periodWeight_zero hk hf_monic hr hα γ] at hsum_rows
  rw [hsum_rows, Nat.mul_div_right _ hz_pos]

/-- Exact divisibility companion to Theorem 4:
$z \cdot W_{0^k}(s^{(\gamma, g)}) = q^{r - \rho} - 1$ (ruling out any remainder in integer
division). -/
theorem theorem3_2_zero_weight_mul (hk : 1 ≤ k) {f : (PolyResidueRing p ω k)[X]}
    (hf_monic : f.Monic) (hr : 1 ≤ f.natDegree) [Fact (IsBasicIrreducible hk f)]
    (γ : GaloisRingExt f) {α : (GaloisRingExt f)ˣ} (hα : IsPrimitiveG_C hk hf_monic hr α)
    {z s : ℕ} (hz : z ∣ (p ^ ω.natDegree - 1))
    (hcop : Nat.Coprime ((p ^ (ω.natDegree * f.natDegree) - 1) / (p ^ ω.natDegree - 1)) z)
    (hs : Nat.Coprime s (p ^ (ω.natDegree * f.natDegree) - 1))
    {g : (GaloisRingExt f)ˣ} (hg : g ∈ G_C hk hf_monic hr) :
    z * periodWeight (seqPeriod p ω f z) (fhsSeq hk hf_monic hr γ α g z s) 0 =
      p ^ (ω.natDegree * (f.natDegree - rankNumber hk hf_monic hr γ)) - 1 := by
  rw [theorem3_2_zero_weight hk hf_monic hr γ hα hz hcop hs hg]
  exact Nat.mul_div_cancel' (hz.trans (q_sub_one_dvd_q_pow_sub_one _))

end Papers.arxiv_1010_5291

