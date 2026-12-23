module

public import NLW.Scalar.LogBandAngularComparison
public import NLW.Scalar.WeylLpExtraction
public import NLW.Scalar.PositiveFrequencyEvolution

import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extraction of the angular logarithmic band pairing -/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator Topology ENNReal NNReal

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- The fixed test keeps the actual metric in the two scale variables and uses
the limiting metric only in the direction argument. -/
@[expose] noncomputable def logBandAngularNormalizedSymbol {X : Type*} (B Blim : X → Space →L[ℝ] Space)
    (F φ : ℝ → ℝ) (a n w H : ℝ) (Q : X × Space → Mat₂) (x : X) (z : Space) : Mat₂ :=
  let k := logBandAngularFrequency B H x z
  (F ((k - n) / w) * φ (k / (Real.log (1 / H) / a))) •
    Q (x, (Real.sqrt ⟪z, Blim x z⟫_ℝ)⁻¹ • z)

/-- The band error and the change of the direction metric have a common
integrated bound, uniform in the band index and the upper scale bound. -/
theorem exists_norm_integral_logBandAngular_sub_normalized_le
    {T X : Type*} [MeasurableSpace T] {τ : Measure T}
    {K : Set Space} (hK : IsCompact K) {L₁ L₂ L₃ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A P D c : ℝ}
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hFl : ∀ u ≤ -1, F u = 0) (hFr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφr : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ P * |u - v|) (hP : 0 ≤ P)
    (B Blim : T → X → Space →L[ℝ] Space) (hc : 0 < c) (x : T → Space → X)
    (hEll : ∀ t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B t (x t y) v⟫_ℝ)
    (hEllim : ∀ t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Blim t (x t y) v⟫_ℝ)
    (Q : X × Space → Mat₂) (hQ : ∀ t y ζ, ‖Q (x t y, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ t y ζ ζ', ‖Q (x t y, ζ) - Q (x t y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ (J : ℕ) {d h ε E : ℝ}, 0 ≤ d → d ≤ 1 / 2 →
      (∀ j ≥ J, w j ≤ 1) → (∀ j ≥ J, 1 ≤ n j - w j) →
      (∀ j ≥ J, n (j + 1) - n j + (w j + w (j + 1)) ≤ d * n j) →
      0 ≤ h → h < 1 → 0 ≤ ε → ∀ (H : T → ℝ) (Z : T → PairL²) (y₀ : Space),
      (∀ t, 0 < H t) → (∀ t, H t ≤ h) → (∀ t y, ‖B t (x t y) - Blim t (x t y)‖ ≤ ε) →
      let q₀ := fun t y z ↦ logBandMatrixSymbol hn ha J F φ w (H t)
        (logBandAngularFrequency (B t) (H t) (x t y) z) (x t y) z Q
      let q₁ := fun t y z ↦ logBandAngularFixedSymbol (B t) F φ a (n J) (w J) (H t) Q (x t y) z
      let q₂ := fun t y z ↦ logBandAngularNormalizedSymbol (B t) (Blim t)
        F φ a (n J) (w J) (H t) Q (x t y) z
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ q₀ t v.1 v.2 i j)) →
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ q₁ t v.1 v.2 i j)) →
      (∀ t i j, ContDiff ℝ 10 (fun v : Space × Space ↦ q₂ t v.1 v.2 i j)) →
      (∀ t, ∀ r ≤ 10, ∀ v i j, ‖iteratedFDeriv ℝ r
        (fun s : Space × Space ↦ q₀ t s.1 s.2 i j) v‖ ≤ L₁ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ r ≤ 10, ∀ v i j, ‖iteratedFDeriv ℝ r
        (fun s : Space × Space ↦ q₁ t s.1 s.2 i j) v‖ ≤ L₂ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ r ≤ 10, ∀ v i j, ‖iteratedFDeriv ℝ r
        (fun s : Space × Space ↦ q₂ t s.1 s.2 i j) v‖ ≤ L₃ * H t ^ (-(1 / 100 : ℝ))) →
      (∀ t, ∀ y ∉ K, ∀ z, q₀ t y z = q₀ t y₀ z) →
      (∀ t, ∀ y ∉ K, ∀ z, q₁ t y z = q₁ t y₀ z) →
      (∀ t, ∀ y ∉ K, ∀ z, q₂ t y z = q₂ t y₀ z) →
      Integrable (fun t ↦ ‖Z t‖ ^ 2) τ → (∫ t, ‖Z t‖ ^ 2 ∂τ) ≤ E →
      (∀ k : Fin 3, Integrable (fun t ↦ narrowWindowWeylPairing y₀ (H t)
        ((![q₀, q₁, q₂] : Fin 3 → T → Space → Space → Mat₂) k t) (Z t) (Z t)) τ) →
      ‖(∫ t, narrowWindowWeylPairing y₀ (H t) (q₀ t) (Z t) (Z t) ∂τ) -
        (∫ t, narrowWindowWeylPairing y₀ (H t) (q₂ t) (Z t) (Z t) ∂τ)‖ ≤
        C * E * (d + h ^ (1 - 1 / 100 : ℝ) + h ^ 2 / (n J) ^ 2 + ε) := by
  obtain ⟨C₁, hC₁, hfirst⟩ := exists_norm_integral_logBandAngular_sub_fixed_le
    (τ := τ) hK hL₁ hL₂ hn ha hF₀ hF₁ hFl hFr hw ho hb hb' hφr hφ₁ hφLip hP
    B hc x hEll Q hQ hA hQLip hD
  obtain ⟨C₂, hC₂, hsecond⟩ := exists_norm_narrowWindowWeylPairing_sub_le hK hL₂ hL₃
  let C := C₁ + C₂ + D / (2 * c ^ 3)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro J d h ε E hd hd' hw' hs hg hh hh' hε H Z y₀ hH hHh hdiff q₀ q₁ q₂
    hs₀ hs₁ hs₂ hj₀ hj₁ hj₂ he₀ he₁ he₂ hZ hE hi
  let I (q : T → Space → Space → Mat₂) := ∫ t, narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t) ∂τ
  have h₁ : ‖I q₀ - I q₁‖ ≤ C₁ * E * (d + h ^ (1 - 1 / 100 : ℝ) + h ^ 2 / (n J) ^ 2) :=
    hfirst J hd hd' hw' hs hg hh hh' H Z y₀ hH hHh hs₀ hs₁ hj₀ hj₁ he₀ he₁ hZ hE (hi 0) (hi 1)
  have h₂ : ‖I q₁ - I q₂‖ ≤ (D * (ε / (2 * c ^ 3)) + C₂ * h ^ (1 - 1 / 100 : ℝ)) * E := by
    have hC : 0 ≤ D * (ε / (2 * c ^ 3)) + C₂ * h ^ (1 - 1 / 100 : ℝ) := by positivity
    apply norm_integral_narrowWindowWeylPairing_sub_le hC hZ hE (hi 1) (hi 2)
    refine .of_forall fun t ↦ ?_
    have hpoint (y z : Space) :
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q₁ t y z - q₂ t y z)‖ ≤
          D * (ε / (2 * c ^ 3)) := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (norm_logBandAngularFixedSymbol_sub_normalization_le (B t) (Blim t)
        F φ a (n J) (w J) (H t) Q (x t y) z hD hc (hEll t y) (hEllim t y)
        (fun u ↦ by rw [abs_of_nonneg (hF₀ u)]; exact hF₁ u) hφ₁ (hQLip t y)).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hdiff t y) (by positivity)) hD)
    refine (hsecond (hH t) (hs₁ t) (hs₂ t) (hj₁ t) (hj₂ t) (he₁ t) (he₂ t) hpoint (Z t)).trans ?_
    have hp : H t ^ (1 - 1 / 100 : ℝ) ≤ h ^ (1 - 1 / 100 : ℝ) :=
      Real.rpow_le_rpow (hH t).le (hHh t) (by norm_num)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hC₂)) (sq_nonneg _)
  have hE₀ : 0 ≤ E := (integral_nonneg fun t ↦ sq_nonneg ‖Z t‖).trans hE
  have hpow : 0 ≤ h ^ (1 - 1 / 100 : ℝ) := Real.rpow_nonneg hh _
  have hsq : 0 ≤ h ^ 2 / (n J) ^ 2 := by positivity
  have hD' : 0 ≤ D / (2 * c ^ 3) := by positivity
  change ‖I q₀ - I q₂‖ ≤ _
  calc
    _ ≤ ‖I q₀ - I q₁‖ + ‖I q₁ - I q₂‖ := by
      rw [← sub_add_sub_cancel (I q₀) (I q₁) (I q₂)]
      apply norm_add_le
    _ ≤ _ := (add_le_add h₁ h₂).trans (by
      dsimp only [C]
      rw [show D * (ε / (2 * c ^ 3)) = (D / (2 * c ^ 3)) * ε by ring]
      nlinarith only [mul_nonneg (mul_nonneg hC₁ hE₀) hε,
        mul_nonneg (mul_nonneg hC₂ hE₀) hd, mul_nonneg (mul_nonneg hC₂ hE₀) hsq,
        mul_nonneg (mul_nonneg hC₂ hE₀) hε, mul_nonneg (mul_nonneg hD' hE₀) hd,
        mul_nonneg (mul_nonneg hD' hE₀) hpow, mul_nonneg (mul_nonneg hD' hE₀) hsq])

/-- A single low-frequency plateau is removed at every separated left edge
once the common upper scale tends to zero. -/
theorem eventually_logBand_common_frequency_plateau
    {T : Type*} {n w h : ℕ → ℝ} {H : ℕ → T → ℝ} {M R : ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hHh : ∀ m t, H m t ≤ h m)
    (hstart : ∀ J, 1 ≤ n J - w J) :
    ∀ᶠ m in atTop, ∀ J t, H m t * Real.sqrt (1 + M * R ^ 2) ≤ n J - w J := by
  have ht : Tendsto (fun m ↦ h m * Real.sqrt (1 + M * R ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hh.mul (tendsto_const_nhds (x := Real.sqrt (1 + M * R ^ 2)))
  filter_upwards [ht.eventually_le_const zero_lt_one] with m hm J t
  exact (mul_le_mul_of_nonneg_right (hHh m t) (Real.sqrt_nonneg _)).trans (hm.trans (hstart J))

open scoped SchwartzMap ComplexConjugate Matrix

/-- The four Fourier polarizations in the angular row identity. -/
@[expose] noncomputable def logBandFourierPolarization {X : Type*} (u v : X → ℂ) (k : Fin 4) (x : X) : ℂ :=
  (![u x, v x, u x + v x, u x + Complex.I * v x] : Fin 4 → ℂ) k

private theorem logBand_free_neg {T : Type*} [MeasurableSpace T] {τ : Measure T}
    {v : ℕ → T × Space → ℂ} (hv : free_of_bounded_frequencies (τ.prod volume) v) :
    free_of_bounded_frequencies (τ.prod volume) (fun m ↦ -v m) := by
  obtain ⟨E, hE⟩ := hv.2.1
  refine ⟨fun m ↦ (hv.1 m).neg, ⟨E, fun m ↦ by simpa only [lpNorm_neg] using hE m⟩, fun R ↦ ?_⟩
  refine (hv.2.2 R).congr fun m ↦ ?_
  rw [show {p : T × Space | japaneseBracket p.2 ≤ R}.indicator (-v m) =
    -({p : T × Space | japaneseBracket p.2 ≤ R}.indicator (v m)) by
      funext p
      by_cases hp : japaneseBracket p.2 ≤ R <;> simp [hp], lpNorm_neg]

private theorem logBand_localization_neg {T : Type*} [MeasurableSpace T] {τ : Measure T}
    (κ : 𝓢(Space, ℂ)) {v : ℕ → T × Space → ℂ}
    (hv : Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (v m) - v m)
      2 (τ.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (-v m) - -v m)
      2 (τ.prod volume)) atTop (𝓝 0) := by
  refine hv.congr fun m ↦ ?_
  have he : timeWeylShiftIntegral volume (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (-v m) =
      -timeWeylShiftIntegral volume (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (v m) := by
    funext x
    simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.neg_apply, mul_neg, integral_neg]
  simp only [he, neg_sub_neg, lpNorm_sub_comm]

/-- One subsequence and one pair of cutoffs suffice for all four angular row
polarizations. The fourth probe is obtained from the difference convention
by applying the extraction to the state with negated second entry. -/
theorem exists_subseq_logBandFourierPolarizations
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ weylPhaseTorus)
    (hHm : ∀ m, Measurable (H m)) (hH : ∀ m t, 0 ≤ H m t)
    (hNm : ∀ m, Measurable (N m)) (hN : ∀ m t, 0 < N m t)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {u v : ℕ → T × Space → ℂ} (hum : ∀ m, Measurable (u m)) (hvm : ∀ m, Measurable (v m))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : free_of_bounded_frequencies (τ.prod volume) v)
    (hloc : ∀ j : Fin 2,
      let f := (![u, v] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f m) - f m)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono σ ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ q (p (σ m)) (H (σ m)) (N (σ m))
          (logBandFourierPolarization (u (σ m)) (v (σ m)) j)) atTop
          (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro X
  obtain ⟨σ, μ, E, hσ, _, hμ, _, _, _, _, hlim⟩ :=
    exists_subseq_weylLp_matrix_measure hXS hc hEll hB hχ hχ₀ hχK hρ hρb hε hRρ
      hlo hhi hp hpA hHm hH hNm hN κ hκ hum hvm hu hv hloc
  let v' : ℕ → T × Space → ℂ := fun m ↦ -v m
  have hloc' (j : Fin 2) :
      let f := (![u, v'] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f m) - f m)
        2 (τ.prod volume)) atTop (𝓝 0) := by
    fin_cases j
    · exact hloc 0
    · exact logBand_localization_neg κ (hloc 1)
  have hfcomp (f : ℕ → T × Space → ℂ) (hf : free_of_bounded_frequencies (τ.prod volume) f) :
      free_of_bounded_frequencies (τ.prod volume) (f ∘ σ) := by
    obtain ⟨M, hM⟩ := hf.2.1
    exact ⟨fun m ↦ hf.1 (σ m), ⟨M, fun m ↦ hM (σ m)⟩,
      fun R' ↦ (hf.2.2 R').comp hσ.tendsto_atTop⟩
  have hloc'' (j : Fin 2) :
      let f := (![u ∘ σ, v' ∘ σ] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f m) - f m)
        2 (τ.prod volume)) atTop (𝓝 0) := by
    fin_cases j
    · exact (hloc' 0).comp hσ.tendsto_atTop
    · exact (hloc' 1).comp hσ.tendsto_atTop
  obtain ⟨θ, ν, E', hθ, _, hν, _, _, _, _, hlim'⟩ :=
    exists_subseq_weylLp_matrix_measure hXS hc hEll hB hχ hχ₀ hχK hρ hρb hε hRρ
      hlo hhi (fun m ↦ hp (σ m)) (fun m ↦ hpA (σ m)) (fun m ↦ hHm (σ m))
      (fun m ↦ hH (σ m)) (fun m ↦ hNm (σ m)) (fun m ↦ hN (σ m))
      κ hκ (fun m ↦ hum (σ m)) (fun m ↦ (hvm (σ m)).neg) (hfcomp u hu)
      (hfcomp v' (logBand_free_neg hv)) hloc''
  refine ⟨σ ∘ θ, fun j ↦ if j = 3 then ν j else μ j, hσ.comp hθ, ?_, ?_⟩
  · intro j
    by_cases hj : j = 3
    · simpa only [ite_eq_left hj] using hν j
    · simpa only [ite_eq_right hj] using hμ j
  · intro j q hq
    fin_cases j
    · exact (hlim 0 hq).comp hθ.tendsto_atTop
    · exact (hlim 1 hq).comp hθ.tendsto_atTop
    · exact (hlim 2 hq).comp hθ.tendsto_atTop
    · have hpol (m : ℕ) : weylLpPolarization (u m) (-v m) 3 =
          logBandFourierPolarization (u m) (v m) 3 := by
        funext x
        change u m x + (-Complex.I) * (-v m x) = u m x + Complex.I * v m x
        rw [neg_mul_neg]
      simpa [Function.comp_apply, hpol] using hlim' 3 hq

/-- Restriction to the infinite edge is followed by the logarithmic profile
and the metric direction map. The density takes the value `φ 0` on the zero
logarithmic face. -/
@[expose] noncomputable def logBandExtractedMeasure {r : ℝ}
    (Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : ℝ → ℝ)
    (μ : Measure (weylPolynomialTestSet r (Metric.closedBall 0 1))) :
    Measure (WeylPhaseAmbient × Space × Space) :=
  Measure.map (fun x ↦
    let (p, y, d, _, _) := x.val
    (p, y, (Real.sqrt ⟪d, Blim (p, y) d⟫_ℝ)⁻¹ • d))
    ((μ.restrict {x | x.val.2.2.2.1 = 1}).withDensity
      (fun x ↦ (Real.toNNReal (compactifyProfile φ 0 x.val.2.2.2.2) : ℝ≥0∞)))

/-- The fixed-band pairings of the four `L²` polarizations converge on the
extraction subsequence. The outer limit weights the entire infinite edge,
including the zero logarithmic face. -/
theorem tendsto_logBand_fixedLp_pairings
    {T : Type*} [MeasurableSpace T] {τ : Measure T}
    {r c b : ℝ} {B Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} (hρ₀ : ρ 0 = 0) (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Blim (p, y) v⟫_ℝ)
    (hBlim : ContDiff ℝ ∞ Blim)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} {u : Fin 4 → ℕ → T × Space → ℂ}
    (μ : Fin 4 → Measure (weylPolynomialTestSet r (Metric.closedBall 0 1)))
    [∀ j, IsFiniteMeasure (μ j)]
    (hlim : ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ q (p m) (H m) (N m) (u j m))
        atTop (𝓝 (∫ x, q x.val ∂μ j)))
    {F φ : ℝ → ℝ} (hb : 0 ≤ b) (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (hFl : ∀ t ≤ -1, F t = 0) (hFr : ∀ t ≥ 1, F t = 1)
    (hφ₀ : ∀ t, 0 ≤ φ t) (hφ₁ : ∀ t, φ t ≤ 1) (hφr : ∀ t ≥ b, φ t = 0)
    (n w : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hw : ∀ j, 0 < w j)
    (hw₁ : ∀ᶠ j in atTop, w j ≤ 1)
    (Q : WeylPhaseAmbient × Space × Space → Mat₂)
    (hQ : ∀ i j, ContDiff ℝ ∞ (fun x ↦ Q x i j))
    (D : Fin 4 → ℝ) (hD : ∀ j x,
      ‖Matrix.trace ((Q x).transpose * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D j) :
    let v (J m : ℕ) := polarizedCompactWeylPairing τ B χ ρ
      (logBandSmoothCompactMatrix Blim F φ c (n J) (w J) (fun x ↦ (Q x).transpose))
      (p m) (H m) (N m) (fun j ↦ u j m)
    let β (J : ℕ) := ∑ j, ∫ x, logBandSmoothCompactTest Blim F φ c (n J) (w J)
      (fun y ↦ Matrix.trace ((Q y).transpose * weylPolarizationMatrix (Pi.single j 1))) x.val ∂μ j
    let L := ∑ j, ∫ y, Matrix.trace ((Q y).transpose * weylPolarizationMatrix (Pi.single j 1))
      ∂logBandExtractedMeasure Blim φ (μ j)
    (∀ J, Tendsto (v J) atTop (𝓝 (β J))) ∧ Tendsto β atTop (𝓝 L) := by
  intro v β L
  let X := weylPolynomialTestSet r (Metric.closedBall (0 : Space) 1)
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _))
  let e : C(X, WeylTestAmbient) := ⟨Subtype.val, continuous_subtypeVal⟩
  let Tr (j : Fin 4) (x : WeylPhaseAmbient × Space × Space) :=
    Matrix.trace ((Q x).transpose * weylPolarizationMatrix (Pi.single j 1))
  have hTr (j : Fin 4) : ContDiff ℝ ∞ (Tr j) := by
    simp only [Tr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum (fun i _ ↦ ContDiff.sum (fun k _ ↦ (hQ k i).mul contDiff_const))
  constructor
  · intro J
    let M := logBandSmoothCompactMatrix Blim F φ c (n J) (w J) (fun x ↦ (Q x).transpose)
    have hs (j : Fin 4) : ContDiff ℝ ∞ (fun x ↦ Matrix.trace
        (M x * weylPolarizationMatrix (Pi.single j 1))) := by
      simp only [M, trace_logBandSmoothCompactMatrix_mul]
      exact contDiff_logBandSmoothCompactTest hc (hw J) hb hBlim hF hφ hFr hφr (hTr j)
    simpa only [v, β, M, e, ContinuousMap.coe_mk, trace_logBandSmoothCompactMatrix_mul] using
      (tendsto_polarizedCompactWeylPairing (Q := M) μ e
        (fun j ↦ (hs j).continuous.comp e.continuous)
        (fun j ↦ hlim j (Complex.reCLM.contDiff.comp (hs j)))
        (fun j ↦ hlim j (Complex.imCLM.contDiff.comp (hs j))))
  · let φc (x : X) := Real.toNNReal (compactifyProfile φ 0 x.val.2.2.2.2)
    have hφc (x : X) : (φc x : ℝ) = compactifyProfile φ 0 x.val.2.2.2.2 := by
      apply Real.coe_toNNReal
      unfold compactifyProfile
      split
      · exact hφ₀ _
      · exact le_rfl
    have hφcm : Measurable φc := measurable_real_toNNReal.comp
      ((hφ.continuous.measurable.comp
        (e.continuous.snd.snd.snd.snd.measurable.div
          (measurable_const.sub e.continuous.snd.snd.snd.snd.measurable))).piecewise
        (measurableSet_lt e.continuous.snd.snd.snd.snd.measurable measurable_const) measurable_const)
    have hφcb (x : X) : (φc x : ℝ) ≤ 1 := by
      rw [hφc]
      unfold compactifyProfile
      split
      · exact hφ₁ _
      · exact zero_le_one
    let g (x : X) : WeylPhaseAmbient × Space × Space :=
      (x.val.1, x.val.2.1, (Real.sqrt ⟪x.val.2.2.1, Blim (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ)⁻¹ • x.val.2.2.1)
    have hd := e.continuous.snd.snd.fst
    have hquad : Continuous (fun x : X ↦ ⟪x.val.2.2.1,
      Blim (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ) := hd.inner ((hBlim.continuous.comp (e.continuous.fst.prodMk
      e.continuous.snd.fst)).clm_apply hd)
    have hgm : Measurable g := e.continuous.fst.measurable.prodMk
      (e.continuous.snd.fst.measurable.prodMk
        ((Real.continuous_sqrt.measurable.comp hquad.measurable).inv.smul hd.measurable))
    have hell (x : X) (z : Space) : c * ‖z‖ ^ 2 ≤ ⟪z, Blim (x.val.1, x.val.2.1) z⟫_ℝ :=
      hEll _ x.property.1 _ _
    have hge (j : Fin 4) := (ae_logBand_metric_direction_eq (e := fun x : X ↦ x.val) hc
      (ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ j) hρ₀ (hlim j)) hell).mono
        (fun x hx ↦ congrArg (fun d ↦ (x.val.1, x.val.2.1, d)) hx.symm)
    exact tendsto_logBandFixed_trace_integrals μ n w (fun y ↦ (Q y).transpose) (fun x : X ↦ x.val)
      (fun x ↦ x.property.2.2.2.1.2) e.continuous.snd.snd.snd.fst.measurable
      φc hφcm hφcb hφc g hgm hge (fun j ↦ (hTr j).continuous.measurable) D hD
      hn hw hw₁ hF.continuous.measurable hF₀ hF₁ hFl

/-- The physical `L²` realization of the positive-frequency state.
The angular quantization acts on the inverse Fourier transforms of its
two actual Fourier components. -/
@[expose] noncomputable def logBandPositiveFrequencyLp
    (ν : Measure Space) (q : Space → Space → ℂ) (χ : ℝ → ℝ) (H : ℝ) (w v : Space → ℂ)
    (h₀ : MemLp (positiveFrequencyState ν q χ H w v).1 2 volume)
    (h₁ : MemLp (positiveFrequencyState ν q χ H w v).2 2 volume) : PairL² :=
  WithLp.toLp 2 ![𝓕⁻ (h₀.toLp _ : Lp ℂ 2 volume), 𝓕⁻ (h₁.toLp _ : Lp ℂ 2 volume)]

/-- The Fourier entries used by the extraction agree almost everywhere
with the displacement and velocity entries of the positive-frequency state. -/
theorem ae_fourier_logBandPositiveFrequencyLp
    (ν : Measure Space) (q : Space → Space → ℂ) (χ : ℝ → ℝ) (H : ℝ) (w v : Space → ℂ)
    (h₀ : MemLp (positiveFrequencyState ν q χ H w v).1 2 volume)
    (h₁ : MemLp (positiveFrequencyState ν q χ H w v).2 2 volume) :
    let Z := logBandPositiveFrequencyLp ν q χ H w v h₀ h₁
    (⇑(𝓕 (Z 0) : Lp ℂ 2 volume) =ᵐ[volume] (positiveFrequencyState ν q χ H w v).1) ∧
    (⇑(𝓕 (Z 1) : Lp ℂ 2 volume) =ᵐ[volume] (positiveFrequencyState ν q χ H w v).2) := by
  intro Z
  constructor
  · change ⇑(𝓕 (𝓕⁻ (h₀.toLp _ : Lp ℂ 2 volume)) : Lp ℂ 2 volume) =ᵐ[volume] _
    rw [fourier_fourierInv_eq]
    exact h₀.coeFn_toLp
  · change ⇑(𝓕 (𝓕⁻ (h₁.toLp _ : Lp ℂ 2 volume)) : Lp ℂ 2 volume) =ᵐ[volume] _
    rw [fourier_fourierInv_eq]
    exact h₁.coeFn_toLp

/-- A smooth low-frequency cutoff with fixed inner and outer radii,
independent of the band and of the extraction index. -/
@[expose] noncomputable def logBandFrequencyPlateau (ξ : Space) : ℝ :=
  Real.smoothTransition ((‖ξ‖ ^ 2 - 1) / 3)

/-- The common low-frequency cutoff is smooth, vanishes below radius one
and is one from radius two onward. -/
theorem logBandFrequencyPlateau_spec :
    ContDiff ℝ ∞ logBandFrequencyPlateau ∧
      (∀ ξ, |logBandFrequencyPlateau ξ| ≤ 1) ∧
      (∀ ξ, ‖ξ‖ < 1 → logBandFrequencyPlateau ξ = 0) ∧
      ∀ ξ, 2 ≤ ‖ξ‖ → logBandFrequencyPlateau ξ = 1 := by
  have hs : ContDiff ℝ ∞ (fun ξ : Space ↦ ‖ξ‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  refine ⟨Real.smoothTransition.contDiff.comp ((hs.sub contDiff_const).div_const _),
    fun ξ ↦ ?_, fun ξ hξ ↦ Real.smoothTransition.zero_of_nonpos ?_,
    fun ξ hξ ↦ Real.smoothTransition.one_of_one_le ?_⟩
  · rw [logBandFrequencyPlateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hξ, norm_nonneg ξ]) (by norm_num)
  · exact (le_div_iff₀ (by norm_num)).2 (by nlinarith only [hξ])

/-- The spatial plateau multiplies the limiting-metric normalized angular
symbol on the right by the scalar matrix multiplier. -/
theorem logBandAngularNormalizedSymbol_mul_spatial_plateau {P : Type*}
    (B Blim : P × Space → Space →L[ℝ] Space) (χ : Space → ℝ) (F φ : ℝ → ℝ)
    (a n w : ℝ) (Q : P × Space × Space → Mat₂) (p : P) (H : ℝ) (y z : Space) :
    logBandAngularNormalizedSymbol B Blim F φ a n w H (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p, y) z *
        (χ y • (1 : Mat₂)) = logBandAngularCompactSymbol B Blim χ F φ a n w Q p H y z := by
  rw [Matrix.mul_smul, Matrix.mul_one]
  simp only [logBandAngularNormalizedSymbol, logBandAngularCompactSymbol, smul_smul]

/-- Absolute integrability of the kernels used in the angular-to-ordinary
Fourier change of variables. -/
@[expose] noncomputable def logBandAngularKernelsIntegrable
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (F φ : ℝ → ℝ) {a c n w : ℝ} (Q : P × Space × Space → Mat₂)
    (p : T → P) (H : T → ℝ) (Z : T → PairL²) : Prop :=
  let B₀ := fun x ↦ ((2 * Real.pi) ^ 2) • B x
  let N := fun t ↦ Real.log (1 / H t) / a
  let q := fun t ↦ logBandAngularCompactSymbol B Blim χ F φ a n w Q (p t) (H t)
  let Q₀ := logBandSmoothCompactMatrix Blim F φ c n w (fun x ↦ (Q x).transpose)
  let v (t : T) (ξ : Space) (i : Fin 2) := (𝓕 (Z t i) : Lp ℂ 2 volume) ξ
  let u (k : Fin 4) (x : T × Space) :=
    (![v x.1 x.2 0, v x.1 x.2 1, v x.1 x.2 0 + v x.1 x.2 1,
      v x.1 x.2 0 + Complex.I * v x.1 x.2 1] : Fin 4 → ℂ) k
  let m (t : T) (x : Space × Space) : Mat₂ := fun i j ↦
    windowMatrixSpatialFourier (q t) ((Real.pi * H t) • (x.1 + x.2)) i j (x.1 - x.2)
  let f (t : T) (k : Fin 4) y ξ :=
    Matrix.trace ((q t y ((2 * Real.pi * H t) • ξ)).transpose *
      weylPolarizationMatrix (Pi.single k 1))
  let g (k : Fin 4) x := Matrix.trace (Q₀ x * weylPolarizationMatrix (Pi.single k 1))
  let K (G : T → Fin 4 → Space → Space → ℂ) k (t : T) (x : Space × Space) :=
    𝓕 (fun y ↦ G t k y ((1 / 2 : ℝ) • (x.1 + x.2))) (x.1 - x.2) *
      (u k (t, x.2) * conj (u k (t, x.1)))
  let Re := fun t k y ξ ↦ ((f t k y ξ).re : ℂ)
  let Im := fun t k y ξ ↦ ((f t k y ξ).im : ℂ)
  let μ := (volume : Measure Space).prod volume
  (∀ t z i j, Integrable (fun y ↦ q t y z i j)) ∧
  (∀ᵐ t ∂τ, ∀ i j, Integrable (fun x ↦ conj (v t x.1 i) * m t x i j * v t x.2 j) μ) ∧
  (∀ᵐ t ∂τ, ∀ k, Integrable (fun x ↦
  Matrix.trace ((m t x).transpose * weylPolarizationMatrix (Pi.single k 1)) *
    (u k (t, x.2) * conj (u k (t, x.1)))) μ) ∧
  (∀ t k z, Integrable (fun y ↦ Re t k y z)) ∧
  (∀ t k z, Integrable (fun y ↦ Im t k y z)) ∧
  (∀ k, Integrable (fun x : T × (Space × Space) ↦ K Re k x.1 x.2) (τ.prod μ)) ∧
  (∀ k, Integrable (fun x : T × (Space × Space) ↦ K Im k x.1 x.2) (τ.prod μ)) ∧
  (∀ k, Integrable (fun x ↦ timeWeylShiftIntegral volume
  (evaluatedWeylJointAmplitude B₀ χ ρ (fun z ↦ (g k z).re) p H N) (u k) x *
    conj (u k x)) (τ.prod volume)) ∧
  (∀ k, Integrable (fun x ↦ timeWeylShiftIntegral volume
  (evaluatedWeylJointAmplitude B₀ χ ρ (fun z ↦ (g k z).im) p H N) (u k) x *
    conj (u k x)) (τ.prod volume))

/-- Frequency separation identifies the plateau pairing with the evaluated
pairing in the actual frequency metric. -/
theorem integral_logBandAngularCompact_eq_extraction
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (F φ : ℝ → ℝ) {a c n w : ℝ} (Q : P × Space × Space → Mat₂)
    (p : T → P) (H : T → ℝ) (Z : T → PairL²) (y₀ : Space)
    {R M : ℝ} (hχ : χ y₀ = 0) (hc : 0 < c) (hM : 0 ≤ M)
    (hH : ∀ t, 0 < H t) (hN : ∀ t, 0 < Real.log (1 / H t) / a)
    (hEll : ∀ t y d, c * ‖d‖ ^ 2 ≤ ⟪d, Blim (p t, y) d⟫_ℝ)
    (hupper : ∀ t y ξ, ⟪ξ, (((2 * Real.pi) ^ 2) • B (p t, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hw : 0 < w) (hFl : ∀ t ≤ -1, F t = 0)
    (hscale : ∀ t, H t * Real.sqrt (1 + M * R ^ 2) ≤ n - w)
    (hki : logBandAngularKernelsIntegrable (τ := τ) B Blim χ ρ F φ
      (a := a) (c := c) (n := n) (w := w) Q p H Z) :
    (∫ t, narrowWindowWeylPairing y₀ (H t) (logBandAngularCompactSymbol B Blim χ F φ a n w Q (p t) (H t))
      (Z t) (Z t) ∂τ) =
    polarizedCompactWeylPairing τ (fun x ↦ ((2 * Real.pi) ^ 2) • B x) χ ρ
      (logBandSmoothCompactMatrix Blim F φ c n w (fun x ↦ (Q x).transpose)) p H
      (fun t ↦ Real.log (1 / H t) / a)
      (logBandFourierPolarization (fun x : T × Space ↦ (𝓕 (Z x.1 0) : Lp ℂ 2 volume) x.2)
        (fun x : T × Space ↦ (𝓕 (Z x.1 1) : Lp ℂ 2 volume) x.2)) := by
  obtain ⟨spatial, row, polarized, realSlice, imagSlice, realKernel, imagKernel, realAction, imagAction⟩ := hki
  exact integral_logBandAngularCompact_eq_polarizedCompactWeylPairing B Blim χ ρ F φ Q p H Z y₀
    hχ hc hM hH hN hEll hupper hρ₀ hρ₁ hw hFl hscale spatial row polarized realSlice imagSlice realKernel imagKernel realAction imagAction

/-- The finite symbol regularity used by the angular Weyl estimates. -/
structure LogBandAngularJetBound (K : Set Space) (y₀ : Space) (H L : ℝ)
    (q : Space → Space → Mat₂) : Prop where
  smooth : ∀ i j, ContDiff ℝ 10 (fun v : Space × Space ↦ q v.1 v.2 i j)
  jet : ∀ k ≤ 10, ∀ v i j, ‖iteratedFDeriv ℝ k
    (fun s : Space × Space ↦ q s.1 s.2 i j) v‖ ≤ L * H ^ (-(1 / 100 : ℝ))
  exterior : ∀ y ∉ K, ∀ z, q y z = q y₀ z

/-- The actual angular band sum differs from the polarized compactified
test by the band-gap, semiclassical and metric errors, together with a
spatial plateau error tending to zero for each fixed band. -/
theorem exists_logBandAngular_extraction_comparison
    {P T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {L₀ L₁ L₂ Lχ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLχ : 0 ≤ Lχ)
    {n w d : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A Pφ D c M E : ℝ}
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hFl : ∀ u ≤ -1, F u = 0) (hFr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, w j ≤ 1) (hstart : ∀ j, 1 ≤ n j - w j)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hd : ∀ J, 0 ≤ d J) (hd' : ∀ J, d J ≤ 1 / 2)
    (hg : ∀ J j, J ≤ j → n (j + 1) - n j + (w j + w (j + 1)) ≤ d J * n j)
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφr : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ Pφ * |u - v|) (hPφ : 0 ≤ Pφ)
    (B Blim : P × Space → Space →L[ℝ] Space) (hc : 0 < c)
    (p : ℕ → T → P) (H : ℕ → T → ℝ) (Z : ℕ → T → PairL²)
    (hEll : ∀ m t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p m t, y) v⟫_ℝ)
    (hEllim : ∀ m t y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Blim (p m t, y) v⟫_ℝ)
    (hM : 0 ≤ M) (hupper : ∀ m t y ξ,
      ⟪ξ, (((2 * Real.pi) ^ 2) • B (p m t, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (Q : P × Space × Space → Mat₂)
    (hQ : ∀ m t y ζ, ‖Q (p m t, y, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ m t y ζ ζ', ‖Q (p m t, y, ζ) - Q (p m t, y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) {h ε : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ m, 0 ≤ h m) (hh₁ : ∀ m, h m < 1)
    (hε : ∀ m, 0 ≤ ε m) (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m)
    (hbε : ∀ m t y, ‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m)
    (χ : Space → ℝ) (hχ₀ : χ y₀ = 0)
    (Pχ : PairL² →L[ℂ] PairL²)
    (hPχ : ∀ u v, ⟪v, Pχ u⟫_ℂ = narrowWindowWeylPairing y₀ 1 (fun y _ ↦ χ y • (1 : Mat₂)) u v)
    (hχjet : ∀ m t, LogBandAngularJetBound K y₀ (H m t) Lχ (fun y _ ↦ χ y • (1 : Mat₂)))
    (hZ : ∀ m, MemLp (Z m) 2 τ) (hZE : ∀ m, lpNorm (Z m) 2 τ ≤ E)
    (htight : Tendsto (fun m ↦ lpNorm (fun t ↦ Z m t - Pχ (Z m t)) 2 τ) atTop (𝓝 0)) :
    let q₀ J m t y z := logBandMatrixSymbol hn ha J F φ w (H m t)
      (logBandAngularFrequency B (H m t) (p m t, y) z) (p m t, y) z (fun u ↦ Q (u.1.1, u.1.2, u.2))
    let q₁ J m t y z := logBandAngularFixedSymbol B F φ a (n J) (w J) (H m t) (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₂ J m t y z := logBandAngularNormalizedSymbol B Blim F φ a (n J) (w J) (H m t) (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₃ J m t := logBandAngularCompactSymbol B Blim χ F φ a (n J) (w J) Q (p m t) (H m t)
    let I m (q : T → Space → Space → Mat₂) t := narrowWindowWeylPairing y₀ (H m t) (q t) (Z m t) (Z m t)
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₀ (q₀ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₁ (q₁ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₂ (q₂ J m t)) →
    (∀ J m, Integrable (I m (q₀ J m)) τ ∧ Integrable (I m (q₁ J m)) τ ∧
      Integrable (I m (q₂ J m)) τ ∧ Integrable (I m (q₃ J m)) τ) →
    (∀ J m, logBandAngularKernelsIntegrable (τ := τ) B Blim χ logBandFrequencyPlateau F φ
      (a := a) (c := c ^ 2) (n := n J) (w := w J) Q (p m) (H m) (Z m)) →
    let v J m := polarizedCompactWeylPairing τ (fun x ↦ ((2 * Real.pi) ^ 2) • B x)
      χ logBandFrequencyPlateau
      (logBandSmoothCompactMatrix Blim F φ (c ^ 2) (n J) (w J) (fun x ↦ (Q x).transpose))
      (p m) (H m) (fun t ↦ Real.log (1 / H m t) / a)
      (logBandFourierPolarization (fun x : T × Space ↦ (𝓕 (Z m x.1 0) : Lp ℂ 2 volume) x.2)
        (fun x : T × Space ↦ (𝓕 (Z m x.1 1) : Lp ℂ 2 volume) x.2))
    ∃ C ≥ (0 : ℝ), ∃ r : ℕ → ℕ → ℝ, (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
      ∀ J, ∀ᶠ m in atTop, ‖(∫ t, I m (q₀ J m) t ∂τ) - v J m‖ ≤
        C * E ^ 2 * (d J + (h m) ^ (1 - 1 / 100 : ℝ) + (h m) ^ 2 / (n J) ^ 2 + ε m) + r J m := by
  intro q₀ q₁ q₂ q₃ I hj₀ hj₁ hj₂ hi hki v
  let x (s : ℕ × T) (y : Space) := (p s.1 s.2, y)
  let f (y : Space) : Mat₂ := χ y • 1
  let r J m := ‖∫ t, I m (q₂ J m) t - I m (q₃ J m) t ∂τ‖
  have hprod (J m t y z) : q₂ J m t y z * f y = q₃ J m t y z :=
    logBandAngularNormalizedSymbol_mul_spatial_plateau B Blim χ F φ a (n J) (w J) Q (p m t) (H m t) y z
  have hplateau (J : ℕ) : Tendsto (r J) atTop (𝓝 0) := by
    cases isEmpty_or_nonempty T with
    | inl hempty =>
      let : IsEmpty T := hempty
      simpa only [r, integral_of_isEmpty, norm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
    | inr hnonempty =>
      let t₀ : T := Classical.choice hnonempty
      have hq₂ (m t y z) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q₂ J m t y z)‖ ≤ A := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        unfold q₂ logBandAngularNormalizedSymbol
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF₀ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (hF₁ _) (hφ₁ _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) |>.trans (hQ _ _ _ _)
      have hfext (y : Space) (hy : y ∉ K) : f y = f y₀ :=
        (hχjet 0 t₀).exterior y hy 0
      have ht := tendsto_integral_narrowWindowWeylPairing_sub_spatial_product hK hL₂ hLχ hA
        (q₂ J) f y₀ hh₀ (fun m ↦ (hh₁ m).le) hH hHh hh
        (fun m t ↦ (hj₂ J m t).smooth) (hχjet 0 t₀).smooth
        (fun m t ↦ (hj₂ J m t).jet) (fun m t ↦ (hχjet m t).jet)
        (fun m t ↦ (hj₂ J m t).exterior) hfext hq₂ Pχ hPχ hZ hZE htight
        (fun m ↦ by
          simpa only [I, hprod] using (hi J m).2.2.1.sub' (hi J m).2.2.2)
      exact tendsto_zero_iff_norm_tendsto_zero.mp ht |>.congr (fun m ↦ by simp only [r, I, hprod])
  have hconst : ∃ C ≥ (0 : ℝ), ∀ J m,
      ‖(∫ t, I m (q₀ J m) t ∂τ) - (∫ t, I m (q₂ J m) t ∂τ)‖ ≤
        C * E ^ 2 * (d J + (h m) ^ (1 - 1 / 100 : ℝ) + (h m) ^ 2 / (n J) ^ 2 + ε m) := by
    obtain ⟨C₁, hC₁, hfirst⟩ := exists_norm_narrowWindowWeylPairing_sub_le hK hL₀ hL₁
    obtain ⟨C₂, hC₂, hsecond⟩ := exists_norm_narrowWindowWeylPairing_sub_le hK hL₁ hL₂
    let C := C₁ + C₂ + D * c⁻¹ + A * Pφ * (2 * b) + 2 * (D * c⁻¹) + D / (2 * c ^ 3)
    refine ⟨C, by dsimp [C]; positivity, fun J m ↦ ?_⟩
    have hsq (m : ℕ) : (∫ t, ‖Z m t‖ ^ 2 ∂τ) ≤ E ^ 2 := by
      have hnrm := lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top (hZ m).aestronglyMeasurable
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at hnrm
      rw [← Real.sq_sqrt (integral_nonneg (fun t ↦ sq_nonneg ‖Z m t‖)), ← hnrm]
      exact pow_le_pow_left₀ lpNorm_nonneg (hZE m) _
    let S := d J + h m ^ (1 - 1 / 100 : ℝ) + h m ^ 2 / (n J) ^ 2 + ε m
    let e₁ := D * c⁻¹ * (d J + 2 * (h m) ^ 2 / (n J) ^ 2) + A * Pφ * (2 * b * d J)
    let e₂ := D * (ε m / (2 * c ^ 3))
    let U₁ := e₁ + C₁ * (h m) ^ (1 - 1 / 100 : ℝ)
    let U₂ := e₂ + C₂ * (h m) ^ (1 - 1 / 100 : ℝ)
    have hd₀ := hd J
    have he₀ := hε m
    have hh₀' := hh₀ m
    have hU₁ : 0 ≤ U₁ := by dsimp [U₁, e₁]; positivity
    have hU₂ : 0 ≤ U₂ := by dsimp [U₂, e₂]; positivity
    have hp (t : T) : H m t ^ (1 - 1 / 100 : ℝ) ≤ h m ^ (1 - 1 / 100 : ℝ) :=
      Real.rpow_le_rpow (hH m t).le (hHh m t) (by norm_num)
    have h₁ : ‖(∫ t, I m (q₀ J m) t ∂τ) - (∫ t, I m (q₁ J m) t ∂τ)‖ ≤ U₁ * E ^ 2 := by
      apply norm_integral_narrowWindowWeylPairing_sub_le hU₁
        ((hZ m).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (hsq m) (hi J m).1 (hi J m).2.1
      refine .of_forall fun t ↦ ?_
      have hpoint (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (q₀ J m t y z - q₁ J m t y z)‖ ≤ e₁ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        refine (norm_logBandAngularSymbol_sub_fixed_le hn ha J (hH m t) ((hHh m t).trans_lt (hh₁ m))
          hF₀ hF₁ hFl hFr hw (fun j _ ↦ hw₁ j) ho (fun j _ ↦ hstart j)
          (hd J) (hd' J) (hg J) hb hb' hφr hφ₁ hφLip hPφ B hc (x (m,t) y) z
          (hEll m t y) (fun u ↦ Q (u.1.1, u.1.2, u.2)) (hQ m t y) hA (hQLip m t y) hD).trans ?_
        have hsq' : 2 * H m t ^ 2 / (n J) ^ 2 ≤ 2 * h m ^ 2 / (n J) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hH m t).le (hHh m t) 2) zero_le_two) (sq_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq')
          (mul_nonneg hD (inv_nonneg.mpr hc.le))) le_rfl
      refine (hfirst (hH m t) (hj₀ J m t).smooth (hj₁ J m t).smooth (hj₀ J m t).jet (hj₁ J m t).jet
        (hj₀ J m t).exterior (hj₁ J m t).exterior hpoint (Z m t)).trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp t) hC₁)) (sq_nonneg _)
    have h₂ : ‖(∫ t, I m (q₁ J m) t ∂τ) - (∫ t, I m (q₂ J m) t ∂τ)‖ ≤ U₂ * E ^ 2 := by
      apply norm_integral_narrowWindowWeylPairing_sub_le hU₂
        ((hZ m).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (hsq m) (hi J m).2.1 (hi J m).2.2.1
      refine .of_forall fun t ↦ ?_
      have hpoint (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (q₁ J m t y z - q₂ J m t y z)‖ ≤ e₂ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact (norm_logBandAngularFixedSymbol_sub_normalization_le B Blim
          F φ a (n J) (w J) (H m t) (fun u ↦ Q (u.1.1, u.1.2, u.2)) (x (m,t) y) z hD hc (hEll m t y) (hEllim m t y)
          (fun u ↦ by rw [abs_of_nonneg (hF₀ u)]; exact hF₁ u) hφ₁ (hQLip m t y)).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hbε m t y) (by positivity)) hD)
      refine (hsecond (hH m t) (hj₁ J m t).smooth (hj₂ J m t).smooth (hj₁ J m t).jet (hj₂ J m t).jet
        (hj₁ J m t).exterior (hj₂ J m t).exterior hpoint (Z m t)).trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp t) hC₂)) (sq_nonneg _)
    have hCS : U₁ + U₂ ≤ C * S := by
      have hp₀ := Real.rpow_nonneg (hh₀ m) (1 - 1 / 100 : ℝ)
      have hq₀ := div_nonneg (sq_nonneg (h m)) (sq_nonneg (n J))
      have hdS : d J ≤ S := by
        dsimp only [S]
        linarith only [hε m, hp₀, hq₀]
      have hpS : h m ^ (1 - 1 / 100 : ℝ) ≤ S := by
        dsimp only [S]
        linarith only [hd J, hε m, hq₀]
      have hqS : h m ^ 2 / (n J) ^ 2 ≤ S := by
        dsimp only [S]
        linarith only [hd J, hε m, hp₀]
      have heS : ε m ≤ S := by
        dsimp only [S]
        linarith only [hd J, hp₀, hq₀]
      calc
        U₁ + U₂ = C₁ * (h m ^ (1 - 1 / 100 : ℝ)) + C₂ * (h m ^ (1 - 1 / 100 : ℝ)) +
            D * c⁻¹ * d J + (A * Pφ * (2 * b)) * d J + (2 * (D * c⁻¹)) * (h m ^ 2 / (n J) ^ 2) +
            (D / (2 * c ^ 3)) * ε m := by dsimp only [U₁, U₂, e₁, e₂]; ring
        _ ≤ _ := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hpS hC₁) (mul_le_mul_of_nonneg_left hpS hC₂))
          (mul_le_mul_of_nonneg_left hdS (by positivity))) (mul_le_mul_of_nonneg_left hdS (by positivity)))
          (mul_le_mul_of_nonneg_left hqS (by positivity))) (mul_le_mul_of_nonneg_left heS (by positivity))).trans_eq
          (by dsimp only [C]; ring)
    calc
      _ ≤ ‖(∫ t, I m (q₀ J m) t ∂τ) - (∫ t, I m (q₁ J m) t ∂τ)‖ +
          ‖(∫ t, I m (q₁ J m) t ∂τ) - (∫ t, I m (q₂ J m) t ∂τ)‖ := by
        rw [← sub_add_sub_cancel (∫ t, I m (q₀ J m) t ∂τ) (∫ t, I m (q₁ J m) t ∂τ)]
        apply norm_add_le
      _ ≤ U₁ * E ^ 2 + U₂ * E ^ 2 := add_le_add h₁ h₂
      _ = (U₁ + U₂) * E ^ 2 := (add_mul _ _ _).symm
      _ ≤ C * S * E ^ 2 := mul_le_mul_of_nonneg_right hCS (sq_nonneg _)
      _ = _ := by dsimp only [S]; ring
  obtain ⟨C, hC, hcompare⟩ := hconst
  refine ⟨C, hC, r, hplateau, fun J ↦ ?_⟩
  filter_upwards [eventually_logBand_common_frequency_plateau (M := M) (R := 2) hh hHh hstart] with m hm
  have hN (t : T) : 0 < Real.log (1 / H m t) / a :=
    div_pos (Real.log_pos ((lt_div_iff₀ (hH m t)).2 (by simpa only [one_mul] using (hHh m t).trans_lt (hh₁ m)))) ha
  have hident : (∫ t, I m (q₃ J m) t ∂τ) = v J m :=
    integral_logBandAngularCompact_eq_extraction B Blim χ logBandFrequencyPlateau F φ Q
      (p m) (H m) (Z m) y₀ hχ₀ (sq_pos_of_pos hc) hM (hH m) hN (hEllim m) (hupper m)
      (logBandFrequencyPlateau_spec.2.2.1 0 (by simp)) logBandFrequencyPlateau_spec.2.2.2
      (hw J) hFl (hm J) (hki J m)
  rw [← hident]
  calc
    _ ≤ ‖(∫ t, I m (q₀ J m) t ∂τ) - (∫ t, I m (q₂ J m) t ∂τ)‖ + r J m := by
      rw [← sub_add_sub_cancel (∫ t, I m (q₀ J m) t ∂τ) (∫ t, I m (q₂ J m) t ∂τ)]
      simpa only [r, integral_sub (hi J m).2.2.1 (hi J m).2.2.2] using norm_add_le
        ((∫ t, I m (q₀ J m) t ∂τ) - (∫ t, I m (q₂ J m) t ∂τ))
        ((∫ t, I m (q₂ J m) t ∂τ) - (∫ t, I m (q₃ J m) t ∂τ))
    _ ≤ _ := add_le_add (hcompare J m) le_rfl

/-- The original angular band sum on the actual positive-frequency state
has the same iterated component limits as the pushed-forward log-band
measure obtained by `L²` Weyl extraction. -/
theorem exists_subseq_logBandPositiveFrequency_components
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {L₀ L₁ L₂ Lχ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLχ : 0 ≤ Lχ)
    {n w d : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a)
    {F φ : ℝ → ℝ} {b A Pφ D c M E : ℝ}
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hFl : ∀ u ≤ -1, F u = 0) (hFr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j, w j ≤ 1) (hstart : ∀ j, 1 ≤ n j - w j)
    (ho : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hd : ∀ J, 0 ≤ d J) (hd' : ∀ J, d J ≤ 1 / 2)
    (hg : ∀ J j, J ≤ j → n (j + 1) - n j + (w j + w (j + 1)) ≤ d J * n j)
    (hb : 0 ≤ b) (hb' : b ≤ narrowWindowB)
    (hφr : ∀ u ≥ b, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hφLip : ∀ u v, |φ u - φ v| ≤ Pφ * |u - v|) (hPφ : 0 ≤ Pφ)
    (B Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (hc : 0 < c)
    (p : ℕ → T → WeylPhaseAmbient) (H : ℕ → T → ℝ)
    (ν : Measure Space) (q : ℕ → T → Space → Space → ℂ) (ϑ : ℝ → ℝ)
    (w₀ v₀ : ℕ → T → Space → ℂ)
    (h₀ : ∀ m t, MemLp (positiveFrequencyState ν (q m t) ϑ (H m t) (w₀ m t) (v₀ m t)).1 2 volume)
    (h₁ : ∀ m t, MemLp (positiveFrequencyState ν (q m t) ϑ (H m t) (w₀ m t) (v₀ m t)).2 2 volume)
    (hM : 0 ≤ M) (hupper : ∀ m t y ξ,
      ⟪ξ, (((2 * Real.pi) ^ 2) • B (p m t, y)) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2)
    (Q : WeylPhaseAmbient × Space × Space → Mat₂)
    (hQ : ∀ m t y ζ, ‖Q (p m t, y, ζ)‖ ≤ A) (hA : 0 ≤ A)
    (hQLip : ∀ m t y ζ ζ', ‖Q (p m t, y, ζ) - Q (p m t, y, ζ')‖ ≤ D * ‖ζ - ζ'‖)
    (hD : 0 ≤ D) {h ε : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ m, 0 ≤ h m) (hh₁ : ∀ m, h m < 1)
    (hε : ∀ m, 0 ≤ ε m) (hH : ∀ m t, 0 < H m t) (hHh : ∀ m t, H m t ≤ h m)
    (hbε : ∀ m t y, ‖B (p m t, y) - Blim (p m t, y)‖ ≤ ε m)
    (χ : Space → ℝ) (hχ₀ : χ y₀ = 0)
    (Pχ : PairL² →L[ℂ] PairL²)
    (hPχ : ∀ u v, ⟪v, Pχ u⟫_ℂ = narrowWindowWeylPairing y₀ 1 (fun y _ ↦ χ y • (1 : Mat₂)) u v)
    (hχjet : ∀ m t, LogBandAngularJetBound K y₀ (H m t) Lχ (fun y _ ↦ χ y • (1 : Mat₂)))
    {r R : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    (hχ : ContDiff ℝ ∞ χ) (hχpos : ∀ y, 0 ≤ χ y) (hχsupport : tsupport χ ⊆ Metric.closedBall 0 r)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    (hB : ContDiff ℝ ∞ B) (hBlim : ContDiff ℝ ∞ Blim)
    (hBphase : ∀ p ∈ weylPhaseTorus, ∀ y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hBlimphase : ∀ p ∈ weylPhaseTorus, ∀ y v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Blim (p, y) v⟫_ℝ)
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ weylPhaseTorus)
    (hHm : ∀ m, Measurable (H m)) (hdlim : Tendsto d atTop (𝓝 0)) (hεlim : Tendsto ε atTop (𝓝 0))
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ t, 0 ≤ φ t)
    (hQs : ∀ i j, ContDiff ℝ ∞ (fun x ↦ Q x i j))
    (D' : Fin 4 → ℝ) (hD' : ∀ j x,
      ‖Matrix.trace ((Q x).transpose * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D' j) :
    let Z m t := logBandPositiveFrequencyLp ν (q m t) ϑ (H m t) (w₀ m t) (v₀ m t) (h₀ m t) (h₁ m t)
    let U (j : Fin 2) m (x : T × Space) := (𝓕 (Z m x.1 j) : Lp ℂ 2 volume) x.2
    (∀ j m, Measurable (U j m)) →
    (∀ j, free_of_bounded_frequencies (τ.prod volume) (U j)) →
    (∀ j, Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (U j m) - U j m)
      2 (τ.prod volume)) atTop (𝓝 0)) →
    (∀ m, MemLp (Z m) 2 τ) → (∀ m, lpNorm (Z m) 2 τ ≤ E) →
    Tendsto (fun m ↦ lpNorm (fun t ↦ Z m t - Pχ (Z m t)) 2 τ) atTop (𝓝 0) →
    let q₀ J m t y z := logBandMatrixSymbol hn ha J F φ w (H m t)
      (logBandAngularFrequency B (H m t) (p m t, y) z) (p m t, y) z (fun u ↦ Q (u.1.1, u.1.2, u.2))
    let q₁ J m t y z := logBandAngularFixedSymbol B F φ a (n J) (w J) (H m t) (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₂ J m t y z := logBandAngularNormalizedSymbol B Blim F φ a (n J) (w J) (H m t) (fun u ↦ Q (u.1.1, u.1.2, u.2)) (p m t, y) z
    let q₃ J m t := logBandAngularCompactSymbol B Blim χ F φ a (n J) (w J) Q (p m t) (H m t)
    let I m (q : T → Space → Space → Mat₂) t := narrowWindowWeylPairing y₀ (H m t) (q t) (Z m t) (Z m t)
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₀ (q₀ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₁ (q₁ J m t)) →
    (∀ J m t, LogBandAngularJetBound K y₀ (H m t) L₂ (q₂ J m t)) →
    (∀ J m, Integrable (I m (q₀ J m)) τ ∧ Integrable (I m (q₁ J m)) τ ∧
      Integrable (I m (q₂ J m)) τ ∧ Integrable (I m (q₃ J m)) τ) →
    (∀ J m, logBandAngularKernelsIntegrable (τ := τ) B Blim χ logBandFrequencyPlateau F φ
      (a := a) (c := c ^ 2) (n := n J) (w := w J) Q (p m) (H m) (Z m)) →
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono σ ∧ (∀ j, IsFiniteMeasure (μ j)) ∧
      let u J m := ∫ t, I (σ m) (q₀ J (σ m)) t ∂τ
      let L := ∑ j, ∫ y, Matrix.trace ((Q y).transpose * weylPolarizationMatrix (Pi.single j 1))
        ∂logBandExtractedMeasure Blim φ (μ j)
      (Tendsto (fun J ↦ limsup (fun m ↦ (u J m).re) atTop) atTop (𝓝 L.re) ∧
       Tendsto (fun J ↦ liminf (fun m ↦ (u J m).re) atTop) atTop (𝓝 L.re)) ∧
      (Tendsto (fun J ↦ limsup (fun m ↦ (u J m).im) atTop) atTop (𝓝 L.im) ∧
       Tendsto (fun J ↦ liminf (fun m ↦ (u J m).im) atTop) atTop (𝓝 L.im)) := by
  intro Z U hUm hU hloc hZ hZE htight q₀ q₁ q₂ q₃ I hj₀ hj₁ hj₂ hi hki X
  obtain ⟨C, hC, err, herr, hcompare⟩ := exists_logBandAngular_extraction_comparison hK y₀ hL₀ hL₁ hL₂ hLχ
    hn ha hF₀ hF₁ hFl hFr hw hw₁ hstart ho hd hd' hg hb hb' hφr hφ₁ hφLip hPφ
    B Blim hc p H Z (fun m t ↦ hBphase _ (hpA m t)) (fun m t ↦ hBlimphase _ (hpA m t))
    hM hupper Q hQ hA hQLip hD hh hh₀ hh₁ hε hH hHh hbε χ hχ₀ Pχ hPχ hχjet
    hZ hZE htight hj₀ hj₁ hj₂ hi hki
  let B₀ := fun x ↦ ((2 * Real.pi) ^ 2) • B x
  let N m t := Real.log (1 / H m t) / a
  have hπ : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos zero_lt_two Real.pi_pos)
  have hB₀ : ContDiff ℝ ∞ B₀ := hB.const_smul _
  have hB₀ell (p' : WeylPhaseAmbient) (hp' : p' ∈ weylPhaseTorus) (y z : Space) :
      ((2 * Real.pi) ^ 2 * c ^ 2) * ‖z‖ ^ 2 ≤ ⟪z, B₀ (p', y) z⟫_ℝ := by
    rw [show B₀ (p', y) = ((2 * Real.pi) ^ 2) • B (p', y) from rfl,
      smul_apply, real_inner_smul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBphase p' hp' y z) hπ.le
  have hN (m t) : 0 < N m t :=
    div_pos (Real.log_pos ((lt_div_iff₀ (hH m t)).2 (by simpa only [one_mul] using (hHh m t).trans_lt (hh₁ m)))) ha
  have hNm (m : ℕ) : Measurable (N m) :=
    (Real.measurable_log.comp (measurable_const.div (hHm m))).div_const _
  obtain ⟨hρ, hρb, hlo, hhi⟩ := logBandFrequencyPlateau_spec
  have hl (j : Fin 2) :
      let f := (![U 0, U 1] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun m ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f m) - f m)
        2 (τ.prod volume)) atTop (𝓝 0) := by
    fin_cases j
    · exact hloc 0
    · exact hloc 1
  obtain ⟨σ, μ, hσ, hμ, hlim⟩ := exists_subseq_logBandFourierPolarizations hXS
    (mul_pos hπ (sq_pos_of_pos hc)) hB₀ell hB₀ hχ hχpos hχsupport hρ hρb zero_lt_one zero_le_two
    hlo hhi hp hpA hHm (fun m t ↦ (hH m t).le) hNm hN κ hκ (hUm 0) (hUm 1) (hU 0) (hU 1) hl
  let : ∀ j, IsFiniteMeasure (μ j) := hμ
  obtain ⟨hfixed, hedges⟩ := tendsto_logBand_fixedLp_pairings
    (hlo 0 (by simp)) (sq_pos_of_pos hc) hBlimphase hBlim μ hlim hb hF hφ hF₀ hF₁ hFl hFr
    hφ₀ (fun t ↦ (le_abs_self _).trans (hφ₁ t)) hφr n w hn hw (.of_forall hw₁) Q hQs D' hD'
  let Remainder J m := C * E ^ 2 * ((h m) ^ (1 - 1 / 100 : ℝ) + (h m) ^ 2 / (n J) ^ 2 + ε m) + err J m
  have hRemainder (J : ℕ) : Tendsto (Remainder J) atTop (𝓝 0) := by
    have hpw := hh.rpow_const_nhds_zero (by norm_num : 0 < (1 - 1 / 100 : ℝ))
    have hsq : Tendsto (fun m ↦ h m ^ 2 / (n J) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using (hh.pow 2).div_const ((n J) ^ 2)
    simpa only [Remainder, add_zero, mul_zero] using
      (tendsto_const_nhds.mul ((hpw.add hsq).add hεlim)).add (herr J)
  refine ⟨σ, μ, hσ, hμ, ?_⟩
  apply tendsto_logBand_component_limits hfixed hedges
    (show Tendsto (fun J ↦ C * E ^ 2 * d J) atTop (𝓝 0) by
      simpa only [mul_zero] using tendsto_const_nhds.mul hdlim)
    (fun J ↦ (hRemainder J).comp hσ.tendsto_atTop)
  intro J
  filter_upwards [hσ.tendsto_atTop.eventually (hcompare J)] with m hm
  refine hm.trans_eq ?_
  dsimp only [Remainder, Function.comp_apply]
  ring

/-- A single smooth spatial plateau can be fixed on a bounded spatial
region and represented by a Schwartz function for the ordinary extraction. -/
theorem exists_logBand_spatial_plateau {S : Set Space} (hS : Bornology.IsBounded S) :
    ∃ (χ : Space → ℝ) (r : ℝ) (κ : 𝓢(Space, ℂ)),
      0 < r ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Metric.closedBall 0 r ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ S, χ y = 1) ∧
      ∀ y, κ y = (χ y : ℂ) := by
  obtain ⟨s, hs⟩ := hS.subset_closedBall (0 : Space)
  let χ : ContDiffBump (0 : Space) :=
    { rIn := max 1 s
      rOut := max 1 s + 1
      rIn_pos := zero_lt_one.trans_le (le_max_left 1 s)
      rIn_lt_rOut := lt_add_of_pos_right _ zero_lt_one }
  have hχc : HasCompactSupport (fun y ↦ (χ y : ℂ)) := by
    exact χ.hasCompactSupport.comp_left Complex.ofReal_zero
  let κ := hχc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  exact ⟨χ, χ.rOut, κ, χ.rIn_pos.trans χ.rIn_lt_rOut, χ.contDiff, χ.tsupport_eq.le,
    fun y ↦ ⟨χ.nonneg, χ.le_one⟩,
    fun y hy ↦ χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_right 1 s) (hs hy)),
    fun _ ↦ rfl⟩

/-- When the logarithmic profile equals one at zero, the common corner is
pushed forward with its full restricted mass. -/
theorem logBandExtractedMeasure_zero_face {r : ℝ}
    (Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (φ : ℝ → ℝ) (hφ : φ 0 = 1)
    (μ : Measure (weylPolynomialTestSet r (Metric.closedBall 0 1))) :
    logBandExtractedMeasure Blim φ (μ.restrict {x | x.val.2.2.2.2 = 0}) =
      Measure.map (fun x : weylPolynomialTestSet r (Metric.closedBall 0 1) ↦
        let (p, y, d, _, _) := x.val
        (p, y, (Real.sqrt ⟪d, Blim (p, y) d⟫_ℝ)⁻¹ • d))
        (μ.restrict ({x | x.val.2.2.2.2 = 0} ∩ {x | x.val.2.2.2.1 = 1})) := by
  let X := weylPolynomialTestSet r (Metric.closedBall (0 : Space) 1)
  let s : Set X := {x | x.val.2.2.2.1 = 1}
  let z : Set X := {x | x.val.2.2.2.2 = 0}
  let c (x : X) := (Real.toNNReal (compactifyProfile φ 0 x.val.2.2.2.2) : ℝ≥0∞)
  have hs : MeasurableSet s := measurableSet_eq_fun
    continuous_subtypeVal.snd.snd.snd.fst.measurable measurable_const
  have hz : MeasurableSet z := measurableSet_eq_fun
    continuous_subtypeVal.snd.snd.snd.snd.measurable measurable_const
  have he : ((μ.restrict z).restrict s).withDensity c = μ.restrict (z ∩ s) := by
    rw [Measure.restrict_restrict hs, inter_comm s z]
    apply Measure.ext
    intro A hA
    rw [withDensity_apply _ hA]
    have hc : ∀ᵐ x ∂((μ.restrict (z ∩ s)).restrict A), c x = 1 := by
      rw [Measure.restrict_restrict hA]
      filter_upwards [ae_restrict_mem (hA.inter (hz.inter hs))] with x hx
      have hl : x.val.2.2.2.2 = 0 := hx.2.1
      simp only [c, hl, compactifyProfile_zero, hφ, Real.toNNReal_one, ENNReal.coe_one]
    rw [lintegral_congr_ae hc, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  unfold logBandExtractedMeasure
  rw [he]

end NLW
