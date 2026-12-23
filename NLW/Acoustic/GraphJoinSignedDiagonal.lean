module

public import NLW.Acoustic.GraphJoinSignedExtraction
public import NLW.Scalar.HighSeparatedPhysicalTransport

import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.FiniteAnnulusBalance
import all NLW.Scalar.HighCrossEvolution
import Mathlib.Tactic.FinCases

/-! # Diagonal currents for the metric signed fields -/

public section

noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate ComplexOrder Topology FourierTransform InnerProductSpace Matrix ENNReal NNReal

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "L²" => MeasureTheory.Lp ℂ 2 (volume : Measure Space)

/-- The evaluated scalar test of either signed state is the corresponding
linear combination of the four original Weyl polarizations. -/
theorem graph_join_signed_diagonal_evaluated_pairing
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r c : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {q : WeylTestAmbient → ℝ}
    (hc : 0 < c) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ closedBall 0 r)
    (hq : ContDiff ℝ ∞ q) (hρ : Measurable ρ) (hρb : ∀ x, |ρ x| ≤ 1)
    {p : T → WeylPhaseAmbient} {H N : T → ℝ}
    (hp : Measurable p) (hpA : ∀ t, p t ∈ weylPhaseTorus)
    (hH : Measurable H) (hH₀ : ∀ t, 0 ≤ H t)
    (hN : Measurable N) (hN₀ : ∀ t, 0 < N t)
    {X Y : T × Space → ℂ} (hXm : Measurable X) (hYm : Measurable Y)
    (hX : MemLp X 2 (τ.prod volume)) (hY : MemLp Y 2 (τ.prod volume)) :
    let A := evaluatedWeylPairing τ B χ ρ q p H N
    A ((fun x ↦ highSignPlus (X x) (Y x))) = A (weylLpPolarization X Y 3) / 4 ∧
      A ((fun x ↦ highSignMinus (X x) (Y x))) = (A X + A Y) / 2 - A (weylLpPolarization X Y 3) / 4 := by
  intro A
  let a := evaluatedWeylJointAmplitude B χ ρ q p H N
  obtain ⟨ham, W, hW, hbound⟩ := exists_evaluatedWeylJointAmplitude_envelope
    isCompact_weylPhaseTorus (isCompact_closedBall (0 : Space) r)
    hc hell hB hχ hχK hq hρ hρb hp hpA hH hH₀ hN hN₀
  have h := integral_pair_polarization_of_memLp (τ := τ) ham hW hbound hXm hYm
  have hax := memLp_weyl_joint_order_zero (τ := τ) ham hW hbound hXm hX
  have hay := memLp_weyl_joint_order_zero (τ := τ) ham hW hbound hYm hY
  have hp' := h (1 / 2 : ℂ) (Complex.I / 2) hX hY hax hay
  have hm' := h (1 / 2 : ℂ) (-Complex.I / 2) hX hY hax hay
  have hpEq : (conj (1 / 2 : ℂ) • X + conj (Complex.I / 2) • Y) = (fun x ↦ highSignPlus (X x) (Y x)) := by
    funext x
    simp only [highSignPlus, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  have hmEq : (conj (1 / 2 : ℂ) • X + conj (-Complex.I / 2) • Y) = (fun x ↦ highSignMinus (X x) (Y x)) := by
    funext x
    simp only [highSignMinus, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      map_div₀, map_one, map_ofNat, map_neg, Complex.conj_I, neg_neg]
    ring
  change A _ = ∑ j, weylPolarizationWeights (1 / 2) (Complex.I / 2) j *
    A (weylLpPolarization X Y j) at hp'
  change A _ = ∑ j, weylPolarizationWeights (1 / 2) (-Complex.I / 2) j *
    A (weylLpPolarization X Y j) at hm'
  rw [hpEq] at hp'
  rw [hmEq] at hm'
  constructor
  · convert hp' using 1
    norm_num [Fin.sum_univ_succ, weylPolarizationWeights, weylLpPolarization,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    ring
  · convert hm' using 1
    norm_num [Fin.sum_univ_succ, weylPolarizationWeights, weylLpPolarization,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    ring


/-- The real diagonal current obtained from the signed slice rate before
an upper frequency truncation. Each generator has its own physical pairing.
The potential acts on the sum of both signed fields. -/
theorem graph_join_uncut_diagonal_current_of_signed_rate
    {μ : Measure Space} [SFinite μ] {a₀ a b b₀ B : ℝ} {χ : ℝ → ℝ}
    {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    {u v f L : FT → ℂ} {ν : Measure Space} {F D P : ℝ → Space → Space → ℂ}
    (hB : 0 ≤ B) (hχc : Continuous χ) (hχ₀ : χ 0 = 1)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχz : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hq : ∀ t ∉ Ioo a b, q t = 0) (hqt : ∀ t ∉ Ioo a b, qt t = 0)
    (hum : Measurable u) (hfm : Measurable f)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hdu : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (heu : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u (s, x)) t = f (t, x))
    (other : Bool)
    (hfr : ∀ p : FT, f p = highCrossRadianRate ν (F p.1) (D p.1) (P p.1) other
      (fun x ↦ u (p.1, x)) (fun x ↦ v (p.1, x)) (fun x ↦ L (p.1, x)) p.2)
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hqreal : ∀ t z x, conj (q t (-z) x) = q t z x) :
    let σ := μ.prod MFT
    let F₁ := fun p : FT ↦ weylFourierOp ν (F p.1) (fun x ↦ u (p.1, x)) p.2
    let D₁ := fun p : FT ↦ weylFourierOp ν (D p.1) (fun x ↦ u (p.1, x)) p.2
    let P₁ := fun p : FT ↦ weylFourierOp ν (P p.1) (fun x ↦ u (p.1, x) + v (p.1, x)) p.2
    let K := highPhysicalMidpointKernel id q
    let T := highPhysicalMidpointKernel id qt u u
    Integrable T σ → Integrable (K F₁ u) σ → Integrable (K D₁ u) σ →
    Integrable (K P₁ u) σ → Integrable (K L u) σ → Integrable (K u f) σ →
    (∫ p, T p ∂σ).re + 2 * (∫ p, K D₁ u p ∂σ).im -
      (if other then 1 else -1) * (2 * (∫ p, K F₁ u p ∂σ).im) -
      (if other then 1 else -1) * (2 * (∫ p, K P₁ u p ∂σ).im) +
      2 * (∫ p, K L u p ∂σ).re = 0 := by
  intro σ F₁ D₁ P₁ K T hT hF hD hP hL hOut
  let e : ℂ := if other then Complex.I else -Complex.I
  let R (p : Space × FT) := e * ((K F₁ u) p + (K P₁ u) p) - Complex.I * (K D₁ u) p + (K L u) p
  have hR : K f u = R := by
    funext p
    change q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • p.1) * f (p.2.1, p.2.2 - p.1) *
      conj (u p.2) = _
    rw [hfr]
    simp only [R, K, e, highPhysicalMidpointKernel, highCrossRadianRate, F₁, D₁, P₁, id_eq]
    ring
  have hIn : Integrable (K f u) σ := hR ▸
    ((((hF.add hP).const_mul e).sub (hD.const_mul Complex.I)).add hL)
  have hz := integral_high_physical_midpoint_current_eq_zero hB hχc hχ₀ hχ hχz hab ha hb
    hA hAs hOp hOpt hq hqt hum hum hfm hfm hu hu hf hf hdu hdu heu heu hT hIn hOut
  have hconj := integral_high_physical_midpoint_conj_swap hμ hqreal hIn hOut
  change conj (∫ p, K f u p ∂σ) = _ at hconj
  change (∫ p, T p ∂σ) + (∫ p, K f u p ∂σ) + (∫ p, K u f p ∂σ) = 0 at hz
  rw [← hconj] at hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
  rw [hR] at hre
  have hInt : (∫ p, R p ∂σ) =
      e * ((∫ p, K F₁ u p ∂σ) + (∫ p, K P₁ u p ∂σ)) -
      Complex.I * (∫ p, K D₁ u p ∂σ) + ∫ p, K L u p ∂σ := by
    change (∫ p, ((fun p ↦ e * ((K F₁ u + K P₁ u) p)) - (fun p ↦ Complex.I * K D₁ u p)) p + K L u p ∂σ) = _
    rw [integral_add (((hF.add hP).const_mul e).sub (hD.const_mul Complex.I)) hL]
    have hs := integral_sub ((hF.add hP).const_mul e) (hD.const_mul Complex.I)
    rw [integral_const_mul, integral_const_mul] at hs
    have ha := integral_add hF hP
    exact congrArg (fun z : ℂ ↦ z + ∫ p, K L u p ∂σ) (hs.trans (by
      change e * (∫ p, ((K F₁ u) + (K P₁ u)) p ∂σ) - _ = _
      exact congrArg (fun z : ℂ ↦ e * z - Complex.I * ∫ p, K D₁ u p ∂σ) ha))
  rw [hInt] at hre
  cases other <;> simp [e, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re] at hre ⊢ <;> linarith only [hre]

/-- The extracted signed measures are limits of the actual signed-mode
scalar Weyl pairings, for every smooth compact-chart probe. -/
theorem tendsto_graph_join_signed_diagonal_evaluated
    {r c : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {q : WeylTestAmbient → ℝ}
    (hc : 0 < c) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ closedBall 0 r)
    (hq : ContDiff ℝ ∞ q) (hρ : Measurable ρ) (hρb : ∀ x, |ρ x| ≤ 1)
    {p : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 ≤ H n t)
    (hN : ∀ n, Measurable (N n)) (hN₀ : ∀ n t, 0 < N n t)
    {X Y : ℕ → FT → ℂ} (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX : ∀ n, MemLp (X n) 2 MFT) (hY : ∀ n, MemLp (Y n) 2 MFT)
    {S : Set WeylTestAmbient} (hS : IsCompact S)
    (μ : Fin 4 → Measure S) (mPlus mMinus : Measure S) [∀ j, IsFiniteMeasure (μ j)]
    [IsFiniteMeasure mPlus] [IsFiniteMeasure mMinus]
    (hplus : mPlus = (1 / 4 : ℝ≥0) • μ 3)
    (hsum : mPlus + mMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hlim : ∀ j, Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
      (p n) (H n) (N n) (weylLpPolarization (X n) (Y n) j)) atTop (𝓝 (∫ x : S, q x ∂μ j))) :
    (Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
      (p n) (H n) (N n) (fun x ↦ highSignPlus (X n x) (Y n x))) atTop (𝓝 (∫ x : S, q x ∂mPlus))) ∧
    (Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
      (p n) (H n) (N n) (fun x ↦ highSignMinus (X n x) (Y n x))) atTop (𝓝 (∫ x : S, q x ∂mMinus))) := by
  let A n := evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (p n) (H n) (N n)
  let s (m : Measure S) := ∫ x : S, q x ∂m
  have hmode n := graph_join_signed_diagonal_evaluated_pairing (τ := (volume : Measure ℝ))
    hc hell hB hχ hχK hq hρ hρb (hp n) (hpA n) (hH n) (hH₀ n) (hN n) (hN₀ n)
    (hXm n) (hYm n) (hX n) (hY n)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hi (m : Measure S) [IsFiniteMeasure m] : Integrable (fun x : S ↦ q x) m :=
    (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPlus : s mPlus = s (μ 3) / 4 := by
    simp only [s, hplus, integral_smul_nnreal_measure, NNReal.smul_def,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]
    ring
  have hMinus : s mMinus = (s (μ 0) + s (μ 1)) / 2 - s (μ 3) / 4 := by
    have h := congrArg s hsum
    change (∫ x : S, q x ∂(mPlus + mMinus)) = (∫ x : S, q x ∂((1 / 2 : ℝ≥0) • (μ 0 + μ 1))) at h
    rw [integral_add_measure (hi mPlus) (hi mMinus), integral_smul_nnreal_measure,
      integral_add_measure (hi (μ 0)) (hi (μ 1))] at h
    change s mPlus + s mMinus = _ at h
    rw [hPlus] at h
    simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      smul_eq_mul] at h
    linarith only [h]
  constructor
  · change Tendsto _ atTop (𝓝 (s mPlus))
    rw [hPlus]
    exact ((hlim 3).div_const 4).congr fun n ↦ (hmode n).1.symm
  · change Tendsto _ atTop (𝓝 (s mMinus))
    rw [hMinus]
    refine ((((hlim 0).add (hlim 1)).div_const 2).sub ((hlim 3).div_const 4)).congr fun n ↦ ?_
    exact (hmode n).2.symm

/-- The forcing coming directly from the physical residual tends to zero
in any uniformly shift-bounded diagonal current. The moving high cutoff
is a contraction on the unitary angular residual. -/
theorem tendsto_graph_join_signed_diagonal_physical_residual
    {μ : Measure Space} [SFinite μ] {q : ℕ → ℝ → Space → Space → ℂ} {W : Space → ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hW : Integrable W μ) (hbound : ∀ n t z x, ‖q n t z x‖ ≤ W z)
    (r : ℕ → ScalarCoordinates 3 → ℂ) (hr : ∀ n, ContDiff ℝ ∞ (r n))
    (hrc : ∀ n, HasCompactSupport (r n))
    (hr₀ : Tendsto (fun n ↦ scalarL2Norm (r n)) atTop (𝓝 0))
    {χ : ℝ → ℝ} (hχm : Measurable χ) (hχ : ∀ s, χ s ∈ Icc (0 : ℝ) 1)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, Measurable (H n))
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n))
    (hu : ∀ n, MemLp (u n) 2 MFT) {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 MFT ≤ C) :
    let f (n : ℕ) (z : FT) :=
      carrierP χ (H n z.1) z.2 • physicalCarrierAngularProfile (r n) z
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q n) (f n) (u n) p
      ∂(μ.prod MFT)) atTop (𝓝 0) := by
  intro f
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  let v := fun n ↦ physicalCarrierAngularProfile (r n)
  have hvm (n : ℕ) : Measurable (v n) := by
    have h := measurable_scalarSpatialFourier (hr n).continuous
    exact (h.comp adjointAngularCoordinates.symm.measurable).const_smul _
  have hf (n : ℕ) : Measurable (f n) :=
    (hχm.comp ((hH n).comp measurable_fst |>.mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))).smul (hvm n)
  have hv₂ (n : ℕ) : MemLp (v n) 2 MFT ∧ lpNorm (v n) 2 MFT = scalarL2Norm (r n) := by
    have e := physicalCarrierAngularProfile_weight (r n) (fun _ _ ↦ 1)
    simp only [one_smul, hν] at e
    refine ⟨e.1.mpr (hν ▸ memLp_scalarSpatialFourier_test (hr n) (hrc n)), ?_⟩
    exact e.2.trans (by rw [← hν]; exact carrier_plancherel_lpNorm (hr n) (hrc n))
  have hF (n : ℕ) : MemLp (f n) 2 MFT ∧ lpNorm (f n) 2 MFT ≤ scalarL2Norm (r n) := by
    have h := memLp_and_lpNorm_le_of_bound (C := 1)
      (hf n).aestronglyMeasurable (hv₂ n).1 zero_le_one (fun z ↦ by
        have hb := hχ (H n z.1 * J z.2)
        change ‖χ (H n z.1 * J z.2) • v n z‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg hb.1, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hb.2)
    exact ⟨h.1, by simpa only [one_mul, (hv₂ n).2] using h.2⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_
    (by simpa only [zero_mul, mul_zero] using (hr₀.const_mul (∫ z, W z ∂μ)).mul_const C)
  intro n
  have hW₀ : ∀ z, 0 ≤ W z := fun z ↦ (norm_nonneg _).trans (hbound n 0 z 0)
  have hWi : 0 ≤ ∫ z, W z ∂μ := integral_nonneg hW₀
  refine (norm_integral_high_physical_midpoint_le measurable_id (hq n) hW (hbound n)
    (hf n) (hum n) (hF n).1 (hu n)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF n).2 hWi) (hC n)
    lpNorm_nonneg (mul_nonneg hWi (scalarL2Norm_nonneg _))

/-- The imaginary diagonal pairing with a Hermitian generator equals a
single ordered Poisson pairing and the two second-order remainders.
The symbol sign agrees with the physical midpoint convention. -/
theorem graph_join_diagonal_ordered_poisson
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    (q F : ℝ → Space → Space → ℂ) (u : FT → ℂ)
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hq : ∀ t z x, conj (q t (-z) x) = q t z x)
    (hF : ∀ t z x, conj (F t (-z) x) = F t z x) :
    let M := τ.prod (volume : Measure Space)
    let σ := (μ.prod ν).prod M
    let D (p : FT) := weylFourierOp ν (F p.1) (fun x ↦ u (p.1, x)) p.2
    let T (p : FT) := weylFourierOp μ (q p.1) (fun x ↦ u (p.1, x)) p.2
    let K (b : ℝ → Space × Space → Space → ℂ) :=
      highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) b u u
    let K₁ := K (fun t z x ↦ weylComposeAmplitude (q t) (F t) z.1 z.2 x)
    let K₂ := K (fun t z x ↦ weylComposeAmplitude (F t) (q t) z.2 z.1 x)
    let R₁ := K (fun t ↦ weylPairRemainderAmplitude (q t) (F t))
    let R₂ := K (fun t z x ↦ weylPairRemainderAmplitude (F t) (q t) z.swap x)
    let P := K (fun t ↦ weylPairPoissonAmplitude (q t) (F t))
    Integrable (highPhysicalMidpointKernel id q D u) (μ.prod M) →
    Integrable (highPhysicalMidpointKernel id q u D) (μ.prod M) →
    Integrable (highPhysicalMidpointKernel id F T u) (ν.prod M) →
    Integrable K₁ σ → Integrable K₂ σ →
    Integrable P σ → Integrable R₁ σ → Integrable R₂ σ →
    2 * (∫ p, highPhysicalMidpointKernel id q D u p ∂(μ.prod M)).im =
      -(∫ p, P p ∂σ).re + (∫ p, R₁ p ∂σ).im - (∫ p, R₂ p ∂σ).im := by
  intro M σ D T K K₁ K₂ R₁ R₂ P hD hD' hT hK₁ hK₂ hP hR₁ hR₂
  have hconj := integral_high_physical_midpoint_conj_swap hμ hq hD hD'
  have he₁ := integral_high_physical_input_ordered (q := q) (F := F) hD hK₁
  have he₂ := integral_high_physical_output_ordered (q := q) hν hF hD' hT hK₂
  have hComm : (∫ p, K₁ p ∂σ) - (∫ p, K₂ p ∂σ) =
      (∫ p, P p ∂σ) / Complex.I + (∫ p, R₁ p ∂σ) - (∫ p, R₂ p ∂σ) := by
    have hpt (p : (Space × Space) × FT) :
        K₁ p - K₂ p = P p / Complex.I + R₁ p - R₂ p := by
      let t := p.2.1
      let z := p.1
      let x := p.2.2 - (1 / 2 : ℝ) • (z.1 + z.2)
      have ht := (weyl_pair_taylor_sub_swap (q t) (F t) z x).2
      simp only [K₁, K₂, K, P, R₁, R₂, highPhysicalMidpointKernel]
      change _ * u _ * conj (u _) - _ * u _ * conj (u _) =
        _ * u _ * conj (u _) / Complex.I + _ * u _ * conj (u _) - _ * u _ * conj (u _)
      have hpSym := (eq_div_iff Complex.I_ne_zero).mp ht
      rw [show weylPairPoissonAmplitude (q p.2.1) (F p.2.1) p.1
        (p.2.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) =
        weylPairPoissonAmplitude (q t) (F t) z x from rfl, hpSym.symm]
      simp only [weylPairRemainderAmplitude, t, z, x, Prod.fst_swap, Prod.snd_swap]
      field_simp [Complex.I_ne_zero]
      ring
    rw [← integral_sub hK₁ hK₂]
    have hInt : Integrable (fun p ↦ P p / Complex.I) σ := hP.div_const _
    have h := integral_congr_ae (Filter.Eventually.of_forall hpt : ∀ᵐ p ∂σ,
      K₁ p - K₂ p = P p / Complex.I + R₁ p - R₂ p)
    change _ = _ at h
    refine h.trans ((integral_sub (hInt.add hR₁) hR₂).trans ?_)
    apply congrArg (fun z : ℂ ↦ z - ∫ p, R₂ p ∂σ)
    exact (integral_add hInt hR₁).trans (congrArg (fun z : ℂ ↦ z + ∫ p, R₁ p ∂σ) (integral_div _ _))
  have hIm := congrArg Complex.im hComm
  rw [← he₁, ← he₂, ← hconj] at hIm
  simp only [Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.div_I, Complex.neg_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at hIm
  linarith only [hIm]

/-- The diagonal probes of the compact extraction are exactly the
physical radian midpoint pairings, including both unitary factors and the
shift Jacobian. -/
theorem graph_join_diagonal_evaluated_eq_unitary_radian_midpoint
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : WeylTestAmbient → ℝ) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (u : T × Space → ℂ) :
    let c : ℝ := 2 * Real.pi
    let j : ℝ := ((2 * Real.pi) ^ (3 : ℕ))⁻¹
    let f (t : T) (ξ : Space) := compactWeylTestWithDirection B
      (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun x ↦ (Q x : ℂ)) (p t) (H t) (N t) (c⁻¹ • ξ)
    let v (t : T) (ξ : Space) := Real.sqrt j • u (t, c⁻¹ • ξ)
    evaluatedWeylPairing τ B χ ρ Q p H N u =
      (∫ x : T × Space, (∫ z : Space, j •
        (angularFourier (f x.1 (x.2 - (1 / 2 : ℝ) • z)) z * v x.1 (x.2 - z))) *
        conj (v x.1 x.2) ∂(τ.prod volume)).re := by
  intro c j f v
  let e := (MeasurableEquiv.refl T).prodCongr (adjointAngularFrequency (n := 3))
  let R (x : T × Space) := (∫ z : Space, j •
    (angularFourier (f x.1 (x.2 - (1 / 2 : ℝ) • z)) z * v x.1 (x.2 - z))) *
    conj (v x.1 x.2)
  have hj : 0 < j := inv_pos.mpr (pow_pos Real.two_pi_pos _)
  have hc : c ≠ 0 := Real.two_pi_pos.ne'
  have hm : (τ.prod (volume : Measure Space)).map e = ENNReal.ofReal j • (τ.prod volume) := by
    change (τ.prod (volume : Measure Space)).map (Prod.map id (adjointAngularFrequency (n := 3))) = _
    rw [← Measure.map_prod_map τ volume measurable_id adjointAngularFrequency.measurable,
      Measure.map_id, map_angularFrequency_volume, Measure.prod_smul_right]
    rfl
  have hcomp (x : T × Space) : R (e x) = (j : ℂ) *
      ((∫ z : Space, j • (angularFourier (f x.1 (c • x.2 - (1 / 2 : ℝ) • z)) z *
        u (x.1, c⁻¹ • (c • x.2 - z)))) * conj (u x)) := by
    change (∫ z : Space, j •
      (angularFourier (f x.1 (c • x.2 - (1 / 2 : ℝ) • z)) z * v x.1 (c • x.2 - z))) *
      conj (v x.1 (c • x.2)) = _
    simp only [v, inv_smul_smul₀ hc, Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hinter (z : Space) :
        (j : ℂ) * (angularFourier (f x.1 (c • x.2 - (1 / 2 : ℝ) • z)) z *
          ((Real.sqrt j : ℂ) * u (x.1, c⁻¹ • (c • x.2 - z)))) =
        (Real.sqrt j : ℂ) * ((j : ℂ) *
          (angularFourier (f x.1 (c • x.2 - (1 / 2 : ℝ) • z)) z *
            u (x.1, c⁻¹ • (c • x.2 - z)))) := by ring
    simp_rw [hinter, integral_const_mul]
    have hj' : (Real.sqrt j : ℂ) * (Real.sqrt j : ℂ) = (j : ℂ) := by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hj.le]
    rw [← hj']
    ring
  have hI : (∫ x, R (e x) ∂(τ.prod volume)) = (j : ℂ) * ∫ x, R x ∂(τ.prod volume) := by
    rw [← e.measurableEmbedding.integral_map, hm, integral_smul_measure,
      ENNReal.toReal_ofReal hj.le, Complex.real_smul]
  simp_rw [hcomp] at hI
  rw [integral_const_mul] at hI
  have hI' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hj.ne') hI
  rw [evaluatedWeylPairing_eq_radian_midpoint]
  exact congrArg Complex.re hI'

/-- The two second-order diagonal commutator errors vanish on the
frequency-escaping states of the extraction. The amplitude bound is the
order-zero by order-one Weyl remainder estimate. -/
theorem tendsto_graph_join_diagonal_poisson_remainder
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q F : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → FT → ℂ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hF : ∀ n t, WeylAmplitudeBounds (F n t) 1) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n t, ((hq n t).C₂ * (hF n t).C₀ + (hq n t).C₀ * (hF n t).C₂) / 8 +
      (hq n t).C₁ * (hF n t).C₁ / 4 ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies (τ.prod volume) u) :
    let R (reverse : Bool) (n : ℕ) (t : ℝ) (z : Space × Space) (ξ : Space) :=
      if reverse then weylPairRemainderAmplitude (F n t) (q n t) z.swap ξ
      else weylPairRemainderAmplitude (q n t) (F n t) z ξ
    (∀ reverse n, Measurable (fun p : ℝ × (Space × Space) × Space ↦
      R reverse n p.1 p.2.1 p.2.2)) →
    ∀ reverse, Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel
      (fun z : Space × Space ↦ z.1 + z.2) (R reverse n) (u n) (u n) p
      ∂((μ.prod ν).prod (τ.prod volume))) atTop (𝓝 0) := by
  intro R hRm reverse
  let L (z : Space) := 2 * J z
  let W (z : Space × Space) := C * (L z.1 ^ (6 : ℕ) * L z.2 ^ (6 : ℕ))
  have hLm : Measurable L := lipschitzWith_japaneseBracket.continuous.measurable.const_mul _
  have hL (z : Space) : 0 ≤ L z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  have hW (z : Space × Space) : 0 ≤ W z :=
    mul_nonneg hC (mul_nonneg (pow_nonneg (hL _) _) (pow_nonneg (hL _) _))
  have hWm : Measurable W := measurable_const.mul
    (((hLm.comp measurable_fst).pow_const _).mul ((hLm.comp measurable_snd).pow_const _))
  have hs (z : Space × Space) : L (z.1 + z.2) ≤ L z.1 * L z.2 := by
    have h := japaneseBracket_add_le_mul z.1 z.2
    dsimp only [L]
    linarith only [h]
  have hWi : Integrable (fun z : Space × Space ↦ W z * L (z.1 + z.2)) (μ.prod ν) := by
    apply ((hμ.mul_prod hν).const_mul C).mono'
      (hWm.mul (hLm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    change ‖W z * L (z.1 + z.2)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hW z) (hL _))]
    exact (mul_le_mul_of_nonneg_left (hs z) (hW z)).trans_eq (by dsimp only [W, L]; ring)
  have hR (n t z ξ) : ‖R reverse n t z ξ‖ ≤ W z * J ξ ^ (-1 : ℝ) := by
    have ha := norm_weyl_pair_remainder_amplitude_le (hq n t) (hF n t)
      (by norm_num) (by norm_num) z ξ
    have hb := norm_weyl_pair_remainder_amplitude_le (hF n t) (hq n t)
      (by norm_num) (by norm_num) z.swap ξ
    have hc : ((hF n t).C₂ * (hq n t).C₀ + (hF n t).C₀ * (hq n t).C₂) / 8 +
        (hF n t).C₁ * (hq n t).C₁ / 4 ≤ C := by
      simpa only [mul_comm (hF n t).C₂, mul_comm (hF n t).C₀, mul_comm (hF n t).C₁,
        add_comm ((hq n t).C₀ * (hF n t).C₂)] using hbound n t
    have h₀ := mul_nonneg (pow_nonneg (hL z.1) 6) (pow_nonneg (hL z.2) 6)
    have hξ := Real.rpow_nonneg (japaneseBracket_pos ξ).le (-1 : ℝ)
    cases reverse
    · simp only [R, Bool.false_eq_true, ite_false]
      refine ha.trans ?_
      norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound n t) h₀) hξ
    · simp only [R, ite_eq_left rfl]
      refine hb.trans ?_
      norm_num [Prod.fst_swap, Prod.snd_swap, mul_comm ((2 * J z.2) ^ (6 : ℕ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc h₀) hξ
  obtain ⟨D, hD⟩ := hu.2.1
  exact tendsto_integral_high_physical_midpoint_neg_one (measurable_fst.add measurable_snd)
    (hRm reverse) hWi hR hum hum true hu hu.1 hD

/-- The logarithmic scale used in the extracted probes has exact derivative
`δ` on the support half-line for sufficiently late members of the sequence.
Its relative rate is uniformly small on that entire half-line. -/
theorem graph_join_signed_diagonal_log_rate
    {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n)
    (hk₀ : Tendsto k atTop (𝓝 0)) :
    let N (n : ℕ) (t : ℝ) := max 1 (Real.log (1 / carrierScale (k n) δ t))
    (∀ᶠ n in atTop, ∀ t ≥ 0,
      HasDerivAt (N n) δ t ∧
      |deriv (N n) t / N n t| ≤ δ / Real.log (1 / k n)) ∧
    Tendsto (fun n ↦ δ / Real.log (1 / k n)) atTop (𝓝 0) := by
  intro N
  have ht : Tendsto k atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk₀, .of_forall hk⟩
  have hlog : Tendsto (fun n ↦ Real.log (1 / k n)) atTop atTop := by
    have hj := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)
    change Tendsto (fun n ↦ Real.log ((k n)⁻¹)) atTop atTop at hj
    simpa only [one_div] using hj
  have hformula (n : ℕ) (t : ℝ) :
      Real.log (1 / carrierScale (k n) δ t) = Real.log (1 / k n) + δ * t := by
    simp only [carrierScale, one_div, Real.log_inv,
      Real.log_mul (hk n).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  constructor
  · filter_upwards [hlog.eventually_gt_atTop 1] with n hn
    intro t ht
    have he₀ : 1 < Real.log (1 / k n) + δ * t := by
      exact hn.trans_le (le_add_of_nonneg_right (mul_nonneg hδ ht))
    have he : N n =ᶠ[𝓝 t] fun s ↦ Real.log (1 / k n) + δ * s := by
      have hc : Continuous (fun s : ℝ ↦ Real.log (1 / k n) + δ * s) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he₀)] with s hs
      exact (congrArg (max 1) (hformula n s)).trans (max_eq_right hs.le)
    have hd : HasDerivAt (N n) δ t :=
      by simpa only [mul_one] using
        (((hasDerivAt_id t).const_mul δ).const_add (Real.log (1 / k n))).congr_of_eventuallyEq he
    refine ⟨hd, ?_⟩
    have hN₀ : Real.log (1 / k n) ≤ N n t := by
      unfold N
      rw [hformula]
      exact (le_add_of_nonneg_right (mul_nonneg hδ ht)).trans (le_max_right _ _)
    have hn₀ : 0 < Real.log (1 / k n) := zero_lt_one.trans hn
    rw [hd.deriv, abs_of_nonneg (div_nonneg hδ (hn₀.trans_le hN₀).le)]
    exact div_le_div_of_nonneg_left hδ hn₀ hN₀
  · have hi := tendsto_inv_atTop_zero.comp hlog
    change Tendsto (fun n ↦ (Real.log (1 / k n))⁻¹) atTop (𝓝 0) at hi
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul δ

/-- The logarithmic derivative correction in the slow term vanishes
against any integrable shift envelope on the positive-time slabs. -/
theorem tendsto_graph_join_signed_diagonal_log_correction
    {μ : Measure Space} [SFinite μ] {δ : ℝ} (hδ : 0 ≤ δ)
    {k : ℕ → ℝ} (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    {q : ℕ → ℝ → Space → Space → ℂ} {W : Space → ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hW : Integrable W μ) (hW₀ : ∀ z, 0 ≤ W z)
    (hqB : ∀ n t z ξ, ‖q n t z ξ‖ ≤ W z)
    (hzero : ∀ n t, t < 0 → q n t = 0)
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n))
    (hu : ∀ n, MemLp (u n) 2 MFT) {C : ℝ} (hC : ∀ n, lpNorm (u n) 2 MFT ≤ C) :
    let N (n : ℕ) (t : ℝ) := max 1 (Real.log (1 / carrierScale (k n) δ t))
    let q' (n : ℕ) (t : ℝ) (z ξ : Space) := (deriv (N n) t / N n t : ℝ) • q n t z ξ
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q' n) (u n) (u n) p
      ∂(μ.prod MFT)) atTop (𝓝 0) := by
  intro N q'
  obtain ⟨hN, hN₀⟩ := graph_join_signed_diagonal_log_rate hδ hk hk₀
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (scale_continuous (k n) δ).measurable).log)
  have hq'm (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ q' n p.1 p.2.1 p.2.2) :=
    (((measurable_deriv (N n)).div (hNm n)).comp measurable_fst).smul (hq n)
  let c (n : ℕ) := |δ / Real.log (1 / k n)|
  have hc : Tendsto c atTop (𝓝 0) := by simpa only [abs_zero] using hN₀.abs
  refine tendsto_integral_high_physical_midpoint_small measurable_id hq'm hW hW₀
    (fun n ↦ abs_nonneg _) hc ?_ hum hum hu hu hC hC
  filter_upwards [hN] with n hn
  intro t z ξ
  by_cases ht : 0 ≤ t
  · change ‖(deriv (N n) t / N n t : ℝ) • q n t z ξ‖ ≤ c n * W z
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hn t ht).2.trans (le_abs_self _)) (hqB n t z ξ)
      (norm_nonneg _) (abs_nonneg _)
  · change ‖(deriv (N n) t / N n t : ℝ) • q n t z ξ‖ ≤ c n * W z
    rw [hzero n t (lt_of_not_ge ht), Pi.zero_apply, Pi.zero_apply, smul_zero, norm_zero]
    exact mul_nonneg (abs_nonneg _) (hW₀ z)

/-- The radian diagonal probe on the unitary dilation of a cycle-frequency
field, with physical time left fixed. -/
@[expose] def graphJoinEvaluatedRadianPairing
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : WeylTestAmbient → ℝ) (p : ℝ → WeylPhaseAmbient) (H N : ℝ → ℝ)
    (u : FT → ℂ) : ℝ :=
  let c : ℝ := 2 * Real.pi
  let j : ℝ := (c ^ (3 : ℕ))⁻¹
  let a (t : ℝ) (ξ : Space) := compactWeylTestWithDirection B
    (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
    (fun x ↦ (Q x : ℂ)) (p t) (H t) (N t) (c⁻¹ • ξ)
  let v (t : ℝ) (ξ : Space) := Real.sqrt j • u (t, c⁻¹ • ξ)
  (∫ x : FT, (∫ z : Space, j •
    (angularFourier (a x.1 (x.2 - (1 / 2 : ℝ) • z)) z * v x.1 (x.2 - z))) *
    conj (v x.1 x.2) ∂MFT).re

/-- The measures of a metric signed extraction test the radian diagonal
pairing in each mode on the very same subsequence. In particular the
conclusion applies to any smooth slow or Hamilton probe on this chart. -/
theorem exists_graph_join_radian_diagonal_limits
    {r c : ℝ} (hr : 0 < r)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hc : 0 < c) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hB : ContDiff ℝ ∞ B)
    {p : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 ≤ H n t)
    {X Y : ℕ → FT → ℂ} (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX : ∀ n, MemLp (X n) 2 MFT) (hY : ∀ n, MemLp (Y n) 2 MFT)
    (hlim : GraphJoinMetricSignedLimit r hr B p H X Y) :
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let S := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    ∃ (σ : ℕ → ℕ) (E : ℝ) (mPlus mMinus : Measure S),
      StrictMono σ ∧ 0 < E ∧ IsFiniteMeasure mPlus ∧ IsFiniteMeasure mMinus ∧
      mPlus.real univ + mMinus.real univ = E / 2 ∧
      Tendsto (fun n ↦ lpNorm (X (σ n)) 2 MFT ^ 2 + lpNorm (Y (σ n)) 2 MFT ^ 2) atTop (𝓝 E) ∧
      ∀ {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q → ∀ other : Bool,
        let sign := if other then highSignPlus else highSignMinus
        Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ Q (p (σ n)) (H (σ n)) (N (σ n))
          (fun x ↦ sign (X (σ n) x) (Y (σ n) x))) atTop
          (𝓝 (∫ x : S, Q x ∂(if other then mPlus else mMinus))) := by
  intro χ ρ S N
  obtain ⟨σ, μ, E, mPlus, mMinus, hσ, hE, hμf, _, _, _, hmass, hpair,
    hmP, hmM, hplus, hsum, htrace, _⟩ := hlim
  let : ∀ j, IsFiniteMeasure (μ j) := hμf
  let : IsFiniteMeasure mPlus := hmP
  let : IsFiniteMeasure mMinus := hmM
  refine ⟨σ, E, mPlus, mMinus, hσ, hE, hmP, hmM, htrace, hmass, ?_⟩
  intro Q hQ other
  obtain ⟨hχ, _, hχK, _, _⟩ := graph_source_cutoff_spec hr (lt_add_one r)
  obtain ⟨hρ, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρm : Measurable ρ := measurable_const.sub hρ.continuous.measurable
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    rw [show ρ x = 1 - graphSourceCutoff zero_lt_one one_lt_two x from rfl,
      abs_of_nonneg (sub_nonneg.mpr (hρb x).2)]
    exact sub_le_self 1 (hρb x).1
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hH n)).log)
  have h := tendsto_graph_join_signed_diagonal_evaluated hc hell hB hχ
    (fun x hx ↦ ball_subset_closedBall (hχK hx)) hQ hρm hρb'
    (fun n ↦ hp (σ n)) (fun n ↦ hpA (σ n)) (fun n ↦ hH (σ n)) (fun n ↦ hH₀ (σ n))
    (fun n ↦ hNm (σ n)) (fun n t ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H (σ n) t))))
    (fun n ↦ hXm (σ n)) (fun n ↦ hYm (σ n)) (fun n ↦ hX (σ n)) (fun n ↦ hY (σ n))
    (isCompact_weylPolynomialTestSet (r + 1) (isCompact_closedBall (0 : Space) 1))
    μ mPlus mMinus hplus hsum (fun j ↦ hpair j hQ)
  have hEq (f : FT → ℂ) (n : ℕ) :
      evaluatedWeylPairing (volume : Measure ℝ) B χ ρ Q (p (σ n)) (H (σ n)) (N (σ n)) f =
      graphJoinEvaluatedRadianPairing B χ ρ Q (p (σ n)) (H (σ n)) (N (σ n)) f :=
    graph_join_diagonal_evaluated_eq_unitary_radian_midpoint volume B χ ρ Q
      (p (σ n)) (H (σ n)) (N (σ n)) f
  cases other
  · exact h.2.congr (fun n ↦ hEq _ n)
  · exact h.1.congr (fun n ↦ hEq _ n)

/-- The time derivatives in the actual rebased metric frame follow from
the two physical rows. The displacement uses the time jet of the metric
Weyl amplitude and the velocity retains both physical lower operators. -/
theorem graph_join_signed_metric_raw_diagonal_rows
    {δ h k K R : ℝ} (hδ : δ ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (B : Fin 3 → FT → ℝ) (hB : ∀ i (z : FT), z.2 ∉ closedBall (0 : Space) R → B i z = 0)
    (d : Fin 3 → Fin 3 → FT → ℝ) (W : FT → ℝ) (V : ℝ → ℝ)
    (hF : (graphJoinFrozenProfiles δ h B d W V).EnergyBounds δ 0 1 K)
    {v : ScalarCoordinates 3 → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (c t : ℝ) {r : ℝ} (hr : 0 < r)
    (qt : ℝ → Space → Space → ℂ) {A : Space → ℝ}
    (hAi : Integrable (fun z ↦ A z * (2 * J z)) highSignedShiftMeasure)
    (hqtm : Measurable (Function.uncurry (qt t))) :
    let F := graphJoinFrozenProfiles δ h B d W V
    let b (s : ℝ) (i j : Fin 3) (y : Space) :=
      F.b δ 0 1 k 0 i j (levelPhysicalCoordinates.symm (s, y))
    let q (s : ℝ) := graphJoinMetricSignedAmplitude (b s) false
    let u (s : ℝ) (ξ : Space) := physicalCarrierAngularProfile v (s, ξ)
    let w (s : ℝ) (ξ : Space) := physicalCarrierAngularProfile
      (scalarTransport (F.B δ 0 1 k 0) v) (s, ξ)
    let H := carrierScale k δ
    let χ := fun s : ℝ ↦ Real.smoothTransition (s - 1)
    let P := fun s ξ ↦ (carrierP χ (H s) ξ : ℂ)
    let P' := fun s ξ ↦ ((deriv χ (H s * J ξ) * (-δ * (H s * J ξ)) : ℝ) : ℂ)
    let a := adjointTransportWeylAmplitude
      (adjointTransportShiftDensity (fun _ _ ↦ 0) (F.B δ 0 1 k 0))
    let drift := fun s z x ↦ -Complex.I * a s (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm x)
    let μ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let Z := fun s ↦ positiveFrequencyState highSignedShiftMeasure (q s) χ (H s) (u s) (w s)
    (∀ s, Measurable (Function.uncurry (q s))) →
    (∀ᵐ z ∂highSignedShiftMeasure, ∀ s ∈ Icc (t - r) (t + r), ∀ x,
      ‖q s z x‖ ≤ A z * J x ∧ ‖qt s z x‖ ≤ A z * J x ∧
      HasDerivAt (fun l ↦ q l z x) (qt s z x) s) →
    let f := physicalCarrierAngularProfile (F.operator δ 0 1 k 0 c v)
    let G := physicalCarrierAngularProfile (scalarDivergenceOperator (F.b δ 0 1 k 0) v)
    let Q := physicalCarrierAngularProfile (fun z ↦
      ((H z.1)⁻¹ ^ 2 * F.V₀ δ k z.1 + F.W₀ δ 0 1 k 0 z + c ^ 2) • v z)
    ∀ ξ : Space,
      HasDerivAt (fun s ↦ (Z s).1 ξ)
        (weylFourierOp highSignedShiftMeasure (qt t) (fun x ↦ P t x * u t x) ξ +
          weylFourierOp highSignedShiftMeasure (q t) (fun x ↦
            P t x * (w t x - Complex.I * weylFourierOp μ (drift t) (u t) x) + P' t x * u t x) ξ) t ∧
      HasDerivAt (fun s ↦ (Z s).2 ξ)
        (P t ξ * (f (t, ξ) - Complex.I * weylFourierOp μ (drift t) (w t) ξ -
          (2 * (c : ℂ)) * w t ξ - G (t, ξ) - Q (t, ξ)) + P' t ξ * w t ξ) t := by
  intro F b q u w H χ P P' a drift μ Z hqm hqj f G Q ξ
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hz (s : ℝ) (hs : s ≤ 1) : χ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have ho (s : ℝ) (hs : 2 ≤ s) : χ s = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [hs])
  have hH : ContDiff ℝ 1 H := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hz ho
  have hχnorm (s : ℝ) : ‖χ s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχb s).1]
    exact (hχb s).2
  have hI : Icc (t - r) (t + r) ∈ 𝓝 t :=
    Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr)
  obtain ⟨M, vt, hvtm, hU⟩ := exists_high_physical_cutoff_input_jet hv hvc
    (hχ.of_le (by simp)) hH (by linarith only [hr] : t - r ≤ t + r)
    hχnorm (fun s ↦ norm_deriv_le_of_lipschitz hL)
  simp_rw [high_physical_compact_angular_profile] at hU
  have hUm (s : ℝ) : Measurable (fun x ↦ P s x * u s x) := by
    have huu : Measurable (fun x ↦ u s x) := by
      rw [show (fun x ↦ u s x) = compactPhysicalAngularFourierSlice hv hvc s from
        funext fun x ↦ (high_physical_compact_angular_profile hv hvc s x).symm]
      exact (compactPhysicalAngularFourierSlice hv hvc s).continuous.measurable
    exact ((Complex.continuous_ofReal.comp
      (hχ.continuous.comp (lipschitzWith_japaneseBracket.continuous.const_mul _))).measurable).mul huu
  have ht := hasDerivAt_high_physical_order_one_slice hI hAi hqm hqtm hUm (hvtm t) hU hqj ξ
  have hvt (x : Space) : vt t x =
      P t x * (w t x - Complex.I * weylFourierOp μ (drift t) (u t) x) + P' t x * u t x := by
    have hrow := (graph_join_realized_high_angular_rows hδ hh hk B hB d W V hF hv hvc c t x).1
    have hud := hasDerivAt_compactPhysicalAngularFourierSlice hv hvc t x
    simp_rw [high_physical_compact_angular_profile] at hud
    have he : physicalCarrierAngularProfile (fun z ↦ fderiv ℝ v z (1, 0)) (t, x) =
        w t x - Complex.I * weylFourierOp μ (drift t) (u t) x := by
      change weylFourierDrift μ drift u t x = w t x at hrow
      rw [weylFourierDrift, hud.deriv] at hrow
      linear_combination hrow
    have hχd := ((hχ.differentiable (by simp) _).hasDerivAt).comp t
      ((hasDerivAt_carrierScale k δ t).mul_const (J x))
    have hPd : HasDerivAt (fun s ↦ P s x) (P' t x) t := by
      have hpd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hχd)
      simpa only [P, P', H, carrierP, Function.comp_def, Complex.ofRealCLM_apply, mul_assoc] using hpd
    have hpd := hPd.mul hud
    rw [he] at hpd
    change HasDerivAt (fun s ↦ P s x * u s x)
      (P' t x * u t x + P t x * (w t x - Complex.I * weylFourierOp μ (drift t) (u t) x)) t at hpd
    exact (hU t (mem_of_mem_nhds hI) x).2.2.unique (by
      simpa only [add_comm] using hpd)
  refine ⟨?_, ?_⟩
  · rw [show vt t = _ from funext hvt] at ht
    simpa only [Z, positiveFrequencyState, P, Complex.real_smul] using ht
  · have hrow := graph_join_realized_high_projected_velocity_row hδ hh hk B hB d W V hF
      hv hvc (hχ.differentiable (by simp)) c t ξ
    simpa only [Z, positiveFrequencyState, P, P', Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, F, f, G, Q, H, a, drift, μ, w, u] using hrow

/-- A physical spatial plateau can be inserted into both slots of an
order-zero midpoint pairing when the strong localization error tends to
zero. This applies to the slow and Hamilton probes after synthesis. -/
theorem tendsto_graph_join_diagonal_midpoint_sub_spatial_plateau
    {μ : Measure Space} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {q : ℕ → ℝ → Space → Space → ℂ} {W : Space → ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hW : Integrable W μ) (hB : ∀ n t z x, ‖q n t z x‖ ≤ W z)
    {u v : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    {C : ℝ} (hU : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ C)
    (hV : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ C)
    (hclose : Tendsto (fun n ↦ lpNorm (u n - v n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    let σ := μ.prod (τ.prod (volume : Measure Space))
    let K n := highPhysicalMidpointKernel id (q n)
    Tendsto (fun n ↦ (∫ p, K n (u n) (u n) p ∂σ) - ∫ p, K n (v n) (v n) p ∂σ) atTop (𝓝 0) := by
  intro σ K
  have hi (n : ℕ) {f g : FT → ℂ} (hfm : Measurable f) (hgm : Measurable g)
      (hf : MemLp f 2 (τ.prod volume)) (hg : MemLp g 2 (τ.prod volume)) :
      Integrable (K n f g) σ :=
    integrable_high_separated_shift_kernel measurable_id (hq n) hW (hB n) hfm hgm hf hg
  have hsplit (n : ℕ) :
      (∫ p, K n (u n) (u n) p ∂σ) - ∫ p, K n (v n) (v n) p ∂σ =
        (∫ p, K n (u n - v n) (u n) p ∂σ) + ∫ p, K n (v n) (u n - v n) p ∂σ := by
    rw [← integral_sub (hi n (hum n) (hum n) (hu n) (hu n))
      (hi n (hvm n) (hvm n) (hv n) (hv n)),
      ← integral_add (hi n ((hum n).sub (hvm n)) (hum n) ((hu n).sub (hv n)) (hu n))
        (hi n (hvm n) ((hum n).sub (hvm n)) (hv n) ((hu n).sub (hv n)))]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      simp only [K, highPhysicalMidpointKernel, id_eq, Pi.sub_apply, map_sub]
      ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hW₀ : 0 ≤ ∫ z, W z ∂μ := integral_nonneg fun z ↦ (norm_nonneg _).trans (hB 0 0 z 0)
  let A := ∫ z, W z ∂μ
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ (2 * A * C) * lpNorm (u n - v n) 2 (τ.prod volume)) ?_
    (by simpa only [mul_zero] using hclose.const_mul (2 * A * C))
  intro n
  rw [hsplit]
  have h₁ := norm_integral_high_physical_midpoint_le measurable_id (hq n) hW (hB n)
    ((hum n).sub (hvm n)) (hum n) ((hu n).sub (hv n)) (hu n)
  have h₂ := norm_integral_high_physical_midpoint_le measurable_id (hq n) hW (hB n)
    (hvm n) ((hum n).sub (hvm n)) (hv n) ((hu n).sub (hv n))
  apply (norm_add_le _ _).trans
  refine (add_le_add h₁ h₂).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hU n) (mul_nonneg hW₀ lpNorm_nonneg))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV n) hW₀) lpNorm_nonneg)).trans_eq ?_
  dsimp only [A]
  ring

private theorem graph_join_free_of_bounded_frequencies_const_smul
    {u : ℕ → FT → ℂ} {μ : Measure FT}
    (hu : free_of_bounded_frequencies μ u) (a : ℂ) :
    free_of_bounded_frequencies μ (fun n ↦ a • u n) := by
  obtain ⟨C, hC⟩ := hu.2.1
  refine ⟨fun n ↦ (hu.1 n).const_smul a, ⟨‖a‖ * C, fun n ↦ ?_⟩, ?_⟩
  · rw [lpNorm_const_smul, coe_nnNorm]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  · intro R
    have he (n : ℕ) : {p : FT | J p.2 ≤ R}.indicator (a • u n) =
        a • {p : FT | J p.2 ≤ R}.indicator (u n) :=
      indicator_const_smul _ a (u n)
    simp_rw [he, lpNorm_const_smul, coe_nnNorm]
    simpa only [mul_zero] using (hu.2.2 R).const_mul ‖a‖

/-- The two signed modes inherit bounded-frequency escape from the actual
metric displacement and cutoff transport velocity. The preceding
negative-order diagonal remainder estimates therefore apply in either mode. -/
theorem graph_join_diagonal_signs_free_of_bounded_frequencies
    {u v : ℕ → FT → ℂ} {μ : Measure FT}
    (hu : free_of_bounded_frequencies μ u) (hv : free_of_bounded_frequencies μ v) (other : Bool) :
    free_of_bounded_frequencies μ (fun n x ↦
      (if other then highSignPlus else highSignMinus) (u n x) (v n x)) := by
  cases other
  · exact graph_join_free_of_bounded_frequencies_const_smul (free_of_bounded_frequencies_add hu
      (graph_join_free_of_bounded_frequencies_const_smul hv Complex.I)) (1 / 2 : ℂ)
  · have h := graph_join_free_of_bounded_frequencies_const_smul (free_of_bounded_frequencies_add hu
      (graph_join_free_of_bounded_frequencies_const_smul hv (-Complex.I))) (1 / 2 : ℂ)
    convert h using 1
    funext n x
    change highSignPlus (u n x) (v n x) = _
    simp [highSignPlus, sub_eq_add_neg]

end NLW
