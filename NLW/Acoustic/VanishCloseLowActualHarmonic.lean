module

public import NLW.Acoustic.VanishCloseLowActualRows
public import NLW.Acoustic.VanishCloseLowActualError

import all NLW.Acoustic.VanishCloseLowActualRows
import all NLW.Acoustic.VanishCloseLowActualUniform
import all NLW.Acoustic.VanishCloseLowPreHarmonic
import all NLW.Acoustic.VanishCloseLowPreMidpoint
import all NLW.Scalar.HighSeparatedPhysicalTransport
import all NLW.Scalar.WeylJointExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small harmonics of the low fields in smooth metrics near the frozen one

Step 1 of the proof of Lemma 8.11: the orthogonality of the two signed fields. The frozen metric has
finite regularity and the tests are formed with smooth metrics near it. This file has only private
lemmas. Their main one says that in one smooth metric the midpoint pairing of the test, with the
error of the metric added, tends to zero. It serves the bound of the harmonics,
`eventually_norm_vanishCloseLowSesquilinear_le` in `VanishCloseLowActualSmall`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Slot" => WeylPhaseAmbient × Space × Space × ℝ
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

section Difference

variable {outer c D : ℝ} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {A : ℕ → ℝ → Space → Space →L[ℝ] Space} {H : ℕ → ℝ → ℝ} {ζ : ℝ → ℝ}

/-- The difference of the exponents at the roots of the actual metric and of a smooth metric. -/
private def lowActualDiff (B' : Metric₃) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (A : ℕ → ℝ → Space → Space →L[ℝ] Space) (H : ℕ → ℝ → ℝ) (ζ : ℝ → ℝ) (k : ℕ) (t : ℝ)
    (ξ y : Space) : ℝ :=
  vanishCloseLowExponent ζ (H k t) (vanishCloseLowActualRoot (A k t y) ξ) -
    vanishCloseLowExponent ζ (H k t)
      (2 * Real.pi * vanishCloseLowRoot (lowPreRadianMetric B') (phase k t) ξ y)

private theorem contDiff_lowActualDiff (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hc : 0 < c) (hζ : ContDiff ℝ ∞ ζ) (hp : ∀ k t, phase k t ∈ weylPhaseTorus) {B' : Metric₃}
    (hB' : ContDiff ℝ ∞ B')
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) (k : ℕ) (t : ℝ)
    (ξ : Space) : ContDiff ℝ ∞ (lowActualDiff B' phase A H ζ k t ξ) := by
  have hroot {M : Space → Space →L[ℝ] Space} (hM : ContDiff ℝ ∞ M)
      (h₀ : ∀ y, 0 ≤ ⟪ξ, M y ξ⟫_ℝ) : ContDiff ℝ ∞ fun y ↦ √(1 + ⟪ξ, M y ξ⟫_ℝ) :=
    (contDiff_const.add (contDiff_const.inner ℝ (hM.clm_apply contDiff_const))).sqrt
      fun y ↦ (add_pos_of_pos_of_nonneg one_pos (h₀ y)).ne'
  have hexp {r : Space → ℝ} (hr : ContDiff ℝ ∞ r) :
      ContDiff ℝ ∞ fun y ↦ vanishCloseLowExponent ζ (H k t) (r y) :=
    hr.mul (hζ.comp (contDiff_const.mul hr))
  have h₁ := hroot (hA.smooth k t) fun y ↦ (mul_nonneg hc.le (sq_nonneg _)).trans
    (hA.elliptic k t y ξ)
  have h₂ := hroot (M := fun y ↦ lowPreRadianMetric B' (phase k t, y))
    ((contDiff_lowPreRadianMetric hB').comp (contDiff_const.prodMk contDiff_id)) fun y ↦
      le_trans (by positivity) (lowPreRadianMetric_lower hEll _ (hp k t) y ξ)
  exact (hexp h₁).sub (hexp (contDiff_const.mul h₂))

private theorem measurable_lowActualDiff (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hζ : ContDiff ℝ ∞ ζ) (hp : ∀ k, Continuous (phase k)) (hH : ∀ k, Continuous (H k))
    {B' : Metric₃} (hB' : ContDiff ℝ ∞ B') (k : ℕ) :
    Measurable fun x : ℝ × Space × Space ↦ lowActualDiff B' phase A H ζ k x.1 x.2.1 x.2.2 := by
  have hroot {M : ℝ × Space × Space → Space →L[ℝ] Space} (hM : Measurable M) :
      Measurable fun x : ℝ × Space × Space ↦ √(1 + ⟪x.2.1, M x x.2.1⟫_ℝ) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_snd.fst.prodMk
        (ContinuousLinearMap.measurable_apply₂.comp (hM.prodMk measurable_snd.fst)))))
  have hexp {r : ℝ × Space × Space → ℝ} (hr : Measurable r) :
      Measurable fun x ↦ vanishCloseLowExponent ζ (H k x.1) (r x) :=
    hr.mul (hζ.continuous.measurable.comp (((hH k).measurable.comp measurable_fst).mul hr))
  have h₁ := hroot ((hA.measurable k).comp (measurable_fst.prodMk measurable_snd.snd))
  have h₂ := hroot ((contDiff_lowPreRadianMetric hB').continuous.measurable.comp
    (((hp k).measurable.comp measurable_fst).prodMk measurable_snd.snd))
  exact (hexp h₁).sub (hexp (measurable_const.mul h₂))

/-- The divided test times the difference of the exponents. -/
private theorem orderTest_mul_lowActualDiff (ho : 0 < outer) (B' : Metric₃) (g : Slot → ℂ) (k : ℕ)
    (t : ℝ) (ξ : Space) :
    (fun y ↦ vanishCloseLowOrderTest (lowPreRadianMetric B') (lowPreSpaceCutoff ho)
      lowPreRadianCutoff (lowPrePad g) (phase k t) (H k t) ξ y *
        (lowActualDiff B' phase A H ζ k t ξ y : ℂ)) =
      vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
        (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ := rfl

end Difference

private theorem lowActual_cutoff_norm_le (ξ : Space) : ‖lowPreRadianCutoff ξ‖ ≤ 1 := by
  obtain ⟨_, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have h := hρb ((2 * Real.pi)⁻¹ • ξ)
  rw [lowPreRadianCutoff, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩)

private theorem lowActual_sheet_sub (i j : Bool) : |lowSheetSign i - lowSheetSign j| ≤ 2 ∧
    (i ≠ j → lowSheetSign i - lowSheetSign j ≠ 0) := by
  cases i <;> cases j <;> norm_num [lowSheetSign]

/-- The divided tests of the low window for the Bloch phase `k ζ(k)` at `k = 2 π x`. -/
private theorem exists_lowActual_divided {φ : Slot → ℂ} (hφ : ContDiff ℝ ∞ φ) {u₁ : ℝ}
    (hu₁ : u₁ < vanishCloseLowSlotEnd) (hφ₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → φ x = 0) {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζ₁ : ∀ κ ∈ Icc (0 : ℝ) (1 / 8), 0 < ζ κ ∧ |2 * (κ * ζ κ)| < 1 / 2)
    (n : ℤ) (i j : Bool) (hij : n ≠ 0 ∨ i ≠ j) :
    let s (κ : ℝ) : ℂ :=
      (((lowSheetSign i - lowSheetSign j) * (2 * Real.pi * ζ (2 * Real.pi * κ)) : ℝ) : ℂ)
    ∃ g γ : Slot → ℂ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ γ ∧
      (∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0) ∧
      (∀ x : Slot, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
        (n : ℂ) * (((x.2.2.2 / (1 - x.2.2.2) : ℝ) : ℂ) * γ x) = n * g x) ∧
      ∀ x : Slot, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
        (n : ℂ) * γ x + s (x.2.2.2 / (1 - x.2.2.2)) * g x = φ x := by
  intro s
  have hsgn := lowActual_sheet_sub i j
  have hwin {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (u₁ / (1 - u₁))) :
      2 * Real.pi * κ ∈ Icc (0 : ℝ) (1 / 8) :=
    ⟨mul_nonneg Real.two_pi_pos.le hκ.1,
      ((mul_le_mul_of_nonneg_left hκ.2 Real.two_pi_pos.le).trans_lt (two_pi_mul_slot_lt hu₁)).le⟩
  refine exists_lowPre_divided_tests hφ (hu₁.trans vanishCloseLowSlotEnd_lt_one) hφ₀ (s := s)
    isOpen_univ (subset_univ _) (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_const.mul (hζ.comp (contDiff_const.mul contDiff_id))))).contDiffOn n
    (fun hn κ hκ ↦ ?_) (fun hn κ hκ ↦ Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (hsgn.2 (hij.resolve_left (not_not.mpr hn)))
      (mul_pos Real.two_pi_pos (hζ₁ _ (hwin hκ)).1).ne'))
  have h : (n : ℂ) + κ * s κ = (((n : ℝ) + (lowSheetSign i - lowSheetSign j) *
      (2 * Real.pi * κ * ζ (2 * Real.pi * κ)) : ℝ) : ℂ) := by
    simp only [s]
    push_cast
    ring
  rw [h]
  refine Complex.ofReal_ne_zero.mpr fun h₀ ↦ ?_
  have h₁ : |(n : ℝ)| < 1 := by
    rw [show (n : ℝ) = -((lowSheetSign i - lowSheetSign j) *
      (2 * Real.pi * κ * ζ (2 * Real.pi * κ))) by linarith only [h₀], abs_neg, abs_mul]
    have h₂ := (hζ₁ _ (hwin hκ)).2
    rw [abs_mul, abs_two] at h₂
    exact (mul_le_mul_of_nonneg_right hsgn.1 (abs_nonneg _)).trans_lt (by linarith only [h₂])
  exact hn (Int.abs_lt_one_iff.mp (by exact_mod_cast h₁))

/-- The limit of the midpoint pairings in one smooth metric, with the metric error. -/
private theorem tendsto_lowActual_midpoint_with_error {outer c D δ E u₁ : ℝ} {ho : 0 < outer}
    {B B' : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
    {A : ℕ → ℝ → Space → Space →L[ℝ] Space} {ζ : ℝ → ℝ} {G : Bool → ℕ → ℝ → Space → Space → ℂ}
    {y L : Bool → ℕ → FT → ℂ} {R : ℕ → ℝ} (hc : 0 < c) (hE : 0 ≤ E)
    (hS : VanishCloseLowScales δ phase H θ) (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hζ : ContDiff ℝ ∞ ζ) (Q : VanishCloseLowActualRows ho c B phase H θ A ζ G y L E R)
    (hB' : ContDiff ℝ ∞ B')
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ)
    (hu₁ : u₁ < vanishCloseLowSlotEnd) (n : ℤ) (i j : Bool) {φ g γ : Slot → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hγ : ContDiff ℝ ∞ γ)
    (hg₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0)
    (hid₁ : ∀ x : Slot, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
      (n : ℂ) * (((x.2.2.2 / (1 - x.2.2.2) : ℝ) : ℂ) * γ x) = n * g x)
    (hid₂ : ∀ x : Slot, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
      (n : ℂ) * γ x + (((lowSheetSign i - lowSheetSign j) *
        (2 * Real.pi * ζ (2 * Real.pi * (x.2.2.2 / (1 - x.2.2.2)))) : ℝ) : ℂ) * g x = φ x)
    (hforce : Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
        (lowPreDividedAmplitude ho B' phase H θ g n k) (L i k) (y j k) x ∂(Measure.prod ν₀ MFT))
          atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
        (lowPreDividedAmplitude ho B' phase H θ g n k) (y i k) (L j k) x ∂(Measure.prod ν₀ MFT))
          atTop (𝓝 0)) :
    ∃ C₁ : ℝ, (∀ k t z ξ, ‖highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowGap
        (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x))
          (phase k t) (H k t) ξ y) z ξ‖ ≤ C₁) ∧
      Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ ((θ k t ^ n : Circle) : ℂ) *
          (compactWeylTestWithDirection (lowPreRadianMetric B') (lowPreSpaceCutoff ho)
            lowPreRadianCutoff (lowPrePad φ) (phase k t) (H k t) (max 1 (Real.log (1 / H k t))) ξ y +
            ((lowSheetSign i - lowSheetSign j : ℝ) : ℂ) * vanishCloseLowGap (lowPreSpaceCutoff ho)
              lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ y)))
                (y i k) (y j k) x ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) := by
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  obtain ⟨A', hA', hpA'⟩ := hS.phase_deriv
  have hu₁' : u₁ < 1 := hu₁.trans vanishCloseLowSlotEnd_lt_one
  have hdiff (k : ℕ) (t : ℝ) (ξ : Space) :=
    contDiff_lowActualDiff (H := H) hA hc hζ hS.phase_mem hB' hEll k t ξ
  have hc' : 0 < (2 * Real.pi)⁻¹ ^ 2 * c := by positivity
  have hpad : ContDiff ℝ ∞ (lowPrePad g) := hg.comp (by fun_prop)
  have hgap (k : ℕ) (t : ℝ) (ξ : Space) : ContDiff ℝ ∞ (vanishCloseLowGap (lowPreSpaceCutoff ho)
      lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ) := by
    rw [← orderTest_mul_lowActualDiff]
    exact ((contDiff_uncurry_vanishCloseLowOrderTest hc' (contDiff_lowPreRadianMetric hB') hχ hpad
      hρ Real.two_pi_pos hlo hhi (lowPreRadianMetric_lower hEll _ (hS.phase_mem k t))
      (hS.scale_pos k t)).comp (contDiff_const.prodMk contDiff_id)).mul
        (Complex.ofRealCLM.contDiff.comp (hdiff k t ξ))
  have hgapK (k : ℕ) (t : ℝ) (ξ : Space) : tsupport (vanishCloseLowGap (lowPreSpaceCutoff ho)
      lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ) ⊆
        Metric.closedBall (0 : Space) (outer + 1) := by
    refine (closure_mono (show support _ ⊆ support (lowPreSpaceCutoff ho) from
      fun x hx hz ↦ hx ?_)).trans hχK
    simp only [vanishCloseLowGap, hz, zero_mul, mul_zero]
  obtain ⟨C₀, hC₀, hjets⟩ := exists_vanishCloseLowGap_jets_le hA hc hu₁' hg₀ hχ hχK hg hζ
    lowActual_cutoff_norm_le hS.phase_mem hS.scale_pos hB' hEll
  obtain ⟨C, hC, hamp⟩ := exists_norm_shiftAmplitude_le (isCompact_closedBall (0 : Space) (outer + 1))
  have hbd (k : ℕ) (t : ℝ) (z ξ : Space) : ‖highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowGap
      (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t) (fun x ↦ B' (phase k t, x))
        (phase k t) (H k t) ξ y) z ξ‖ ≤ C₀ * C :=
    (hamp (a := fun ξ y ↦ vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
      (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ y) (hgap k t ξ) (hgapK k t ξ)).2
        (fun j hj y ↦ hjets j hj k t ξ y) z
  refine ⟨C₀ * C, hbd, ?_⟩
  let σ : ℂ := ((lowSheetSign i - lowSheetSign j : ℝ) : ℂ)
  have hσ : ‖σ‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (lowActual_sheet_sub i j).1
  have hprod (k : ℕ) (t : ℝ) (ξ y : Space) :
      vanishCloseLowOrderTest (lowPreRadianMetric B') (lowPreSpaceCutoff ho) lowPreRadianCutoff
        (lowPrePad g) (phase k t) (H k t) ξ y * (σ * (lowActualDiff B' phase A H ζ k t ξ y : ℂ)) =
      σ * vanishCloseLowGap (lowPreSpaceCutoff ho) lowPreRadianCutoff g ζ (A k t)
        (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ y := by
    rw [mul_left_comm]
    exact congrArg (σ * ·) (congrFun (orderTest_mul_lowActualDiff ho B' g k t ξ) y)
  have hn₁ (k : ℕ) (a : ℝ) : ((θ k a ^ n : Circle) : ℂ) = (θ k a : ℂ) ^ n := Circle.coe_zpow _ _
  have hne (k : ℕ) (a : ℝ) : (θ k a : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hmid := tendsto_vanishCloseLowActual_midpoint (A := weylPhaseTorus) (A' := A')
    (K := Metric.closedBall (0 : Space) (outer + 1)) (B := lowPreRadianMetric B')
    (χ := lowPreSpaceCutoff ho) (ρ := lowPreRadianCutoff)
    (σ := fun u ↦ (((lowSheetSign i - lowSheetSign j) *
      (2 * Real.pi * ζ (2 * Real.pi * (u / (1 - u)))) : ℝ) : ℂ))
    (N := fun k t ↦ max 1 (Real.log (1 / H k t))) (e := fun k t ↦ ((θ k t ^ n : Circle) : ℂ))
    (u₀ := u₁) (d := fun k t ξ y ↦ σ * (lowActualDiff B' phase A H ζ k t ξ y : ℂ))
    (C₁ := 2 * (C₀ * C)) (u := y j) (v := y i) (Lu := L j) (Lv := L i)
    isCompact_weylPhaseTorus hA' (isCompact_closedBall _ _) hc' (lowPreRadianMetric_lower hEll)
    (contDiff_lowPreRadianMetric hB') hχ hχK hρ
    Real.two_pi_pos hlo hhi hu₁' n hg hγ hφ hg₀ hid₁ hid₂ hS.phase_smooth hS.phase_mem hpA'
    hS.scale_smooth hS.scale_pos hS.scale_deriv
    (fun k ↦ by
      simp only [hn₁]
      exact contDiff_lowPre_circle_zpow (hS.angle_smooth k) n)
    (fun k t ↦ Circle.norm_coe _)
    (fun k t ↦ by
      simp only [hn₁]
      refine ((hasDerivAt_zpow n _ (.inl (hne k t))).comp t (hS.angle_deriv k t)).congr_deriv ?_
      rw [zpow_sub_one₀ (hne k t)]
      have h := hne k t
      field_simp)
    hE (Q.bound j) (Q.bound i) (Q.bound_le j) (Q.bound_le i) (Q.real j)
    (Q.measurable_generator j) (Q.measurable_generator i)
    (fun k ↦ (Complex.measurable_ofReal.comp (measurable_lowActualDiff hA hζ
      (fun k ↦ (hS.phase_smooth k).continuous) (fun k ↦ (hS.scale_smooth k).continuous)
        hB' k)).const_mul σ)
    (fun k t ξ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hdiff k t ξ)))
    (fun k t z ξ ↦ by
      simp only [hprod]
      rw [lowPre_amplitude_mul, norm_mul]
      exact mul_le_mul hσ (hbd k t z ξ) (norm_nonneg _) zero_le_two)
    (fun k t y ξ hy _ ↦ by
      intro r₀ hlt
      have hr₀ : 0 ≤ H k t * r₀ := mul_nonneg (hS.scale_pos k t).le (Real.sqrt_nonneg _)
      have h₁ : 0 < 1 + H k t * r₀ := by linarith only [hr₀]
      have hκ : H k t * r₀ / (1 + H k t * r₀) / (1 - H k t * r₀ / (1 + H k t * r₀)) =
          H k t * r₀ := by
        field_simp
        ring
      rw [Q.symbol i j k t y ξ (hχK (subset_tsupport _ hy)), hκ]
      have h₂ : H k t * (2 * Real.pi * r₀) = 2 * Real.pi * (H k t * r₀) := by ring
      have h₃ : lowActualDiff B' phase A H ζ k t ξ y =
          vanishCloseLowExponent ζ (H k t) (vanishCloseLowActualRoot (A k t y) ξ) -
            2 * Real.pi * r₀ * ζ (2 * Real.pi * (H k t * r₀)) := by
        rw [← h₂]
        rfl
      rw [h₃]
      simp only [σ]
      push_cast
      ring)
    Q.radius_pos (fun k t ht x ↦ ⟨Q.eq_zero j k t ht x, Q.eq_zero i k t ht x⟩) (Q.escape j)
    (Q.escape i) (Q.measurable_field j) (Q.measurable_field i) (Q.measurable_forcing j)
    (Q.measurable_forcing i) (Q.memLp_forcing j) (Q.memLp_forcing i)
    hforce.2 hforce.1
    (Q.differentiable j) (Q.differentiable i) (Q.row j) (Q.row i)
  simp only [hprod] at hmid
  exact hmid

end NLW
