module

public import NLW.Acoustic.VanishCloseBandSumProbeClose
public import NLW.Acoustic.VanishCloseBandSumTransportBound
public import NLW.Acoustic.VanishCloseHighFaceHigh

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumFrozen
import all NLW.Acoustic.VanishCloseHighFaceHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balance of the limit measures at a fixed first band

Section 8.9, (8.34): as `h → 0` the transport balance of the band sum passes to the limit measures.
For the first band `J` large the integrals over the carrier of the two frozen symbols, with the
weight `χ_J⁺ (k) χ₀ (k̂)`, balance up to a small error, under the hypotheses of `exists_limit_le`.

* `VanishCloseBandSumCoefficients.exists_limit_le`: the balance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Pair" => vanishCloseBandSumPairing
local notation "φb" => graphJoinBandTopCutoff
local notation "ω" => logBandWeight graphJoinBandStep
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The values of the frozen symbols are zero where the spatial cutoff of the extraction is zero. -/
theorem vanishCloseBandSumValue_eq_zero {outer r₀ : ℝ} {ho : 0 < outer}
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ d : ℝ) {f : RayR → ℝ}
    (hf : VanishCloseHighTest ho r₀ f) {x : WeylTestAmbient}
    (hx : graphSourceCutoff ho (lt_add_one outer) x.2.1 = 0) :
    vanishCloseBandSumValue L δ (highChartRoot 1 f) x = 0 ∧
      vanishCloseBandSumValue L δ (highChartSlow 1 L.Ω δ d f) x = 0 := by
  obtain ⟨h₁, h₂⟩ := hf.cutoff ((vanishCloseBandSumRadial (vanishCloseBandSumFrozen L δ
    (graphJoinChartPhase x.1) x.2.1 x.2.2.1)).point 1) hx
  exact VanishCloseHighTest.chart_zero L.Ω δ d h₁ h₂

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)
  (hKo : closedBall (0 : Space) (outer + 1) ⊆ K)
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} (hL : S.VanishCloseHighSymbols L)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c₃ : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c₃ J₀ c' C') {θ₀ : ℕ → ℝ}
  (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))
  (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)

include hS hc hB hEll hKo hL hA hθ hball

/-- Section 8.9, (8.34), before `J → ∞`: for the first band `J` large the integrals of the slow
symbol against the current and of the bracket with the root against the sum of the sign measures,
both in the frozen coefficients and with the weight `χ_J⁺ (k) χ₀ (k̂)`, are within `ε`, under the
hypotheses of the section. -/
theorem exists_limit_le {f : RayR → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hf : VanishCloseHighTest houter r₀ f)
    {ε : ℝ} (hε : 0 < ε) : ∃ j₁, ∀ j₀ ≥ j₁,
      let P := vanishCloseBandSumProfile L Bcomp n w (2 * Real.pi * α) j₀
      let Gr := fun x ↦ P x * vanishCloseBandSumValue L δ (highChartRoot 1 f) x
      let Gs := fun x ↦ P x * vanishCloseBandSumValue L δ (highChartSlow 1 L.Ω δ S.cStar f) x
      |((∫ x : Carrier outer, Gs x ∂S.μPlus) - ∫ x : Carrier outer, Gs x ∂S.μMinus) -
        ((∫ x : Carrier outer, Gr x ∂S.μPlus) + ∫ x : Carrier outer, Gr x ∂S.μMinus)| ≤ ε := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hα := hA.strip_pos
  have hτ : 0 < 2 * Real.pi * α := mul_pos Real.two_pi_pos hα
  have hK₀ : 0 ≤ K₀ := (hS.energy _ (S.mem 0).1).nonneg
  obtain ⟨B, hBp, hBb⟩ := hS.exists_state_bound
  let m₀ := S.μPlus.real univ + S.μMinus.real univ
  have hm₀ : 0 ≤ m₀ := add_nonneg measureReal_nonneg measureReal_nonneg
  let ε₁ := ε / (2 * (4 + 12 * B ^ 2 + 4 * m₀))
  have hε₁ : 0 < ε₁ := by positivity
  let Ψr := highChartRoot 1 f
  let Ψs := highChartSlow 1 L.Ω δ S.cStar f
  have hΨr (x) (hx : x ∈ highChartRegular 1) : ContinuousAt Ψr x :=
    (contDiffAt_highChartRoot hx hf.smooth).continuousAt
  have hΨs (x) (hx : x ∈ highChartRegular 1) : ContinuousAt Ψs x :=
    (contDiffAt_highChartSlow hx hf.smooth L.Ω δ S.cStar).continuousAt
  obtain ⟨J₂, C, hun⟩ := hS.exists_uniform_symbols hL hA.tendsto hr₀ hf.smooth hf.radius hf.ball
  obtain ⟨J₃, hJ₃, htr⟩ := hS.exists_target_close hc hB hEll hL hA hΨr
    (fun x hx ↦ highChartRoot_flat hx) hε₁
  obtain ⟨J₄, -, hts⟩ := hS.exists_target_close hc hB hEll hL hA hΨs
    (fun x hx ↦ highChartSlow_flat hx) hε₁
  let Q := 2 * (2 * (K₀ + 1) * (max C 0 + 1)) * B ^ 2
  have hQ : 0 < Q := by positivity
  obtain ⟨J₅, -, hrat⟩ := hA.exists_ratio_le one_pos
    (max (4 + 3 * √(1 + 3 * D)) (max 1 (2 * Q / ε)))
  refine ⟨max (max J₂ J₃) (max J₄ J₅), fun j₀ hj₀ ↦ ?_⟩
  have hj₂ : J₂ ≤ j₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hj₀
  have hj₃ : J₃ ≤ j₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hj₀
  have hj₄ : J₄ ≤ j₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hj₀
  have hj₅ : J₅ ≤ j₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hj₀
  have hJ : J₀ ≤ j₀ := hJ₃.trans hj₃
  have hn := (hrat j₀ hj₅).2
  have hhigh : 4 + 3 * √(1 + 3 * D) ≤ n j₀ := (le_max_left _ _).trans hn
  have hn₁ : 1 ≤ n j₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₂ : 2 * Q / ε ≤ n j₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hratio (j : ℕ) (hj : j ≥ j₀) : n (j + 1) ≤ 2 * n j := by
    have h := (hrat j (hj₅.trans hj)).1
    linarith only [h]
  intro P Gr Gs
  -- the limits are continuous on the unit carrier and vanish with the spatial cutoff
  have hPc : ContinuousOn P (highUnitCarrier (outer + 1)) := continuousOn_vanishCloseBandSumProfile L
    hL.frozen hB.continuous hc hEll n (hA.width_pos j₀) hτ
  have hGr : ContinuousOn Gr (highUnitCarrier (outer + 1)) :=
    hPc.mul (continuousOn_vanishCloseBandSumValue L hL.frozen δ hΨr)
  have hGs : ContinuousOn Gs (highUnitCarrier (outer + 1)) :=
    hPc.mul (continuousOn_vanishCloseBandSumValue L hL.frozen δ hΨs)
  obtain ⟨hχc, -, -, hχb, hχ₁⟩ := graph_source_cutoff_spec houter (lt_add_one outer)
  obtain ⟨q, hq, hqG⟩ := exists_carrier_approx hGr hχc.continuous (fun y ↦ (hχb y).1)
    (fun y ↦ (hχb y).2) (fun x _ hx ↦ by
      simp only [Gr]
      rw [(vanishCloseBandSumValue_eq_zero L δ S.cStar hf hx).1, mul_zero]) hε₁
  obtain ⟨p, hp, hpG⟩ := exists_carrier_approx hGs hχc.continuous (fun y ↦ (hχb y).1)
    (fun y ↦ (hχb y).2) (fun x _ hx ↦ by
      simp only [Gs]
      rw [(vanishCloseBandSumValue_eq_zero L δ S.cStar hf hx).2, mul_zero]) hε₁
  obtain ⟨χ, ζ, ρ, N, hχ, hfull, hχt, hN, hNr, hread⟩ := hS.exists_readout_cutoffs hc hB hEll hKo α
    hq.neg hp
  obtain ⟨hval, hU⟩ := hun N hN
  obtain ⟨hU₀, hU₁, hU₂, hU₃⟩ := hU j₀ hj₂
  let W := S.bandSumWeight n α φb 0 (ω n w)
  let ser := fun A ↦ S.bandSumSeries hA.tendsto hα j₀ W A
  have hbal := hS.eventually_balance_le hA hJ hhigh hf.ball hU₀ (C := C)
    (fun j hj m t ht x ↦ (hval j (hj₂.trans hj) m t ht x).2.1) hratio hU₁ hU₂ hU₃ hKo
      (add_pos houter one_pos) hKo hθ hBp hBb hχ hfull hε₁
  -- the band sums are close to the probes
  have hW : S.VanishCloseBandSumWeights n α j₀ W :=
    hS.weights_step hA hJ hratio vanishCloseBandSumTop_band 0
  have g₁ : S.VanishCloseBandSumRegular (1 / 50) (ser (S.bandSumRootSymbol f N)) :=
    hS.regular_series hA hW hU₁
  have g₂ : S.VanishCloseBandSumRegular (1 / 50) (ser (S.bandSumSlowSymbol f N)) :=
    hS.regular_series hA hW hU₂
  have k₁ (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : ser (S.bandSumRootSymbol f N) m (t, y, ξ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _
      (bandSumLocal_fderiv_eq_zero (S := S) hf.ball N (n j) m t ξ fun h ↦ hy (hKo h)).1
  have k₂ (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : ser (S.bandSumSlowSymbol f N) m (t, y, ξ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _
      (bandSumLocal_fderiv_eq_zero (S := S) hf.ball N (n j) m t ξ fun h ↦ hy (hKo h)).2
  have cr : ∀ᶠ m in atTop, ∀ z : PT, z.1 ∈ tsupport (χ m) →
      |S.bandSumProbe q m z - ser (S.bandSumRootSymbol f N) m z| ≤ 3 * ε₁ := by
    filter_upwards [hS.eventually_probe_close hc hB hEll hL hA hJ hhigh hε₁ (Ψ := Ψr)
      (fun x hx ↦ (hqG x hx).1), htr j₀ hj₃] with m h₁ h₂ z hz
    refine h₁ (S.bandSumRootSymbol f N) z (hχt m hz) (fun ν hy ↦
      (bandSumLocal_fderiv_eq_zero (S := S) hf.ball N ν m z.1 z.2.2 hy).1) fun hy hξ ↦ ?_
    exact h₂ (S.bandSumRootSymbol f N) N hN (fun ν hν t r hr v hv ↦
      hS.bandSumRootSymbol_eq hN hν hf.smooth m t hr hv) z (hχt m hz) hy hξ (hNr m z hz)
  have cs : ∀ᶠ m in atTop, ∀ z : PT, z.1 ∈ tsupport (χ m) →
      |S.bandSumProbe p m z - ser (S.bandSumSlowSymbol f N) m z| ≤ 3 * ε₁ := by
    filter_upwards [hS.eventually_probe_close hc hB hEll hL hA hJ hhigh hε₁ (Ψ := Ψs)
      (fun x hx ↦ (hpG x hx).1), hts j₀ hj₄] with m h₁ h₂ z hz
    refine h₁ (S.bandSumSlowSymbol f N) z (hχt m hz) (fun ν hy ↦
      (bandSumLocal_fderiv_eq_zero (S := S) hf.ball N ν m z.1 z.2.2 hy).2) fun hy hξ ↦ ?_
    exact h₂ (S.bandSumSlowSymbol f N) N hN (fun ν hν t r hr v hv ↦
      hS.bandSumSlowSymbol_eq hL hN hν hf.smooth m t hr hv) z (hχt m hz) hy hξ (hNr m z hz)
  have pr (i : Fin 2) := hS.eventually_pair_sub_le hc hB hEll hKo hq g₁ k₁ hχ hε₁ cr hBp hBb i i
  have ps := hS.eventually_pair_sub_le hc hB hEll hKo hp g₂ k₂ hχ hε₁ cs hBp hBb 0 1
  have hsmall := Metric.tendsto_nhds.mp hread ε₁ hε₁
  let X := ε₁ * (4 + 12 * B ^ 2) + Q / n j₀ ^ 2
  have hev : ∀ᶠ m in atTop, |(S.vanishClosePairing
      (fun x ↦ graphJoinCurrentReadoutMatrix (-q x) (p x)) m).re| ≤ X := by
    filter_upwards [hbal, pr 0, pr 1, ps, hsmall] with m b₁ b₂ b₃ b₄ b₅
    rw [Real.dist_eq, sub_zero] at b₅
    have hneg : S.bandSumProbe (fun x ↦ - -q x) = S.bandSumProbe q := by
      congr 1
      funext x
      exact neg_neg _
    rw [hneg] at b₅
    have b₂' := (Complex.abs_re_le_norm _).trans b₂
    have b₃' := (Complex.abs_re_le_norm _).trans b₃
    have b₄' := (Complex.abs_im_le_norm _).trans b₄
    rw [Complex.sub_re] at b₂' b₃'
    rw [Complex.sub_im] at b₄'
    unfold bandSumBalance at b₁ b₅
    have hX : X = ε₁ + (2 * (3 * ε₁) * B ^ 2 + ε₁) + (2 * (3 * ε₁) * B ^ 2 + ε₁) +
        (2 * (2 * (K₀ + 1) * (max C 0 + 1) / n j₀ ^ 2) * B ^ 2 + ε₁) := by
      simp only [X, Q]
      ring
    rw [hX]
    obtain ⟨l₁, u₁⟩ := abs_le.mp b₁
    obtain ⟨l₂, u₂⟩ := abs_le.mp b₂'
    obtain ⟨l₃, u₃⟩ := abs_le.mp b₃'
    obtain ⟨l₄, u₄⟩ := abs_le.mp b₄'
    obtain ⟨l₅, u₅⟩ := abs_lt.mp b₅
    rw [abs_le]
    constructor
    · linarith only [l₁, u₁, l₂, u₂, l₃, u₃, l₄, u₄, l₅, u₅]
    · linarith only [l₁, u₁, l₂, u₂, l₃, u₃, l₄, u₄, l₅, u₅]
  have hlim := S.tendsto_readout_pairing hq.neg hp
  have hle := le_of_tendsto hlim.abs hev
  -- the integrals
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  obtain ⟨hbP, hbM⟩ := ae_add_measure_iff.mp hball
  have hmem (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  have hone (x : Carrier outer) (hx : ‖x.val.2.1‖ ≤ outer) :
      graphSourceCutoff houter (lt_add_one outer) x.val.2.1 = 1 :=
    hχ₁ _ (mem_closedBall_zero_iff.mpr hx)
  have iqP := abs_integral_sub_le_of_carrier hdP hq.continuous hGr ((hdP.and hbP).mono fun x hx ↦
    (hqG x (hmem x hx.1)).2 (hone x hx.2))
  have iqM := abs_integral_sub_le_of_carrier hdM hq.continuous hGr ((hdM.and hbM).mono fun x hx ↦
    (hqG x (hmem x hx.1)).2 (hone x hx.2))
  have ipP := abs_integral_sub_le_of_carrier hdP hp.continuous hGs ((hdP.and hbP).mono fun x hx ↦
    (hpG x (hmem x hx.1)).2 (hone x hx.2))
  have ipM := abs_integral_sub_le_of_carrier hdM hp.continuous hGs ((hdM.and hbM).mono fun x hx ↦
    (hpG x (hmem x hx.1)).2 (hone x hx.2))
  have hqi (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] :
      Integrable (fun x : Carrier outer ↦ -q x) μ :=
    (hq.neg.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (hqi S.μPlus) (hqi S.μMinus), integral_neg, integral_neg] at hle
  have hXε : X + 4 * ε₁ * m₀ ≤ ε := by
    have h₁ : ε₁ * (4 + 12 * B ^ 2) + 4 * ε₁ * m₀ = ε / 2 := by
      simp only [ε₁]
      field_simp
    have h₂ : Q / n j₀ ^ 2 ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at hn₂
      rw [div_le_iff₀ (by positivity)]
      have h₃ : n j₀ ≤ n j₀ ^ 2 := le_self_pow₀ hn₁ two_ne_zero
      have h₄ := mul_le_mul_of_nonneg_right h₃ hε.le
      linarith only [hn₂, h₄]
    simp only [X]
    linarith only [h₁, h₂]
  have hm : m₀ = S.μPlus.real univ + S.μMinus.real univ := rfl
  rw [hm] at hXε
  obtain ⟨a₁, b₁⟩ := abs_le.mp hle
  obtain ⟨a₂, b₂⟩ := abs_le.mp iqP.2
  obtain ⟨a₃, b₃⟩ := abs_le.mp iqM.2
  obtain ⟨a₄, b₄⟩ := abs_le.mp ipP.2
  obtain ⟨a₅, b₅⟩ := abs_le.mp ipM.2
  rw [abs_le]
  constructor
  · linarith only [a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, a₅, b₅, hXε]
  · linarith only [a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, a₅, b₅, hXε]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
