module

public import NLW.Acoustic.GraphJoinedSolution
public import NLW.Scalar.JoinWaveNonlinearData

import NLW.Scalar.BackwardBesselTime
import NLW.Scalar.SmoothSchedule
import NLW.Scalar.TerminalFieldTail
import NLW.Scalar.TerminalPotentialDecay

/-! # Terminal decay of the complementary corrected graph source

The Neumann source equation and the backward spatial gain yield decay on the
same tail. The original projected forcing is estimated through the polynomial
fixed-point equation and the Fourier representation of the selected displacement.
-/

public section

open Filter Function MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "τ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

section Correction

variable {H : ℝ → ℝ} {a : ℝ}
local notation "Decay" => fun n u ↦ scalarTailDecay H λ₀ n a volume u

/-- Iterate the complementary source estimate on the original tail. The
original forcing and the localized potential use the current terminal order
of the backward displacement. -/
theorem graphJoin_projected_corrected_source_decay
    (cutoff : TerminalGraphCutoff H a) (hH : Measurable H) (hHpos : ∀ s, 0 < H s)
    {g g' comm z dz : ST → ℂ} {v : ℝ → Space → ℂ}
    (hz : Measurable z) (hv : Measurable (uncurry v))
    (hvMoment : ∀ n : ℕ, ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ᵐ s ∂τ[a],
      Integrable (fun η ↦ λ₀ η ^ n * ‖v s η‖) ∧
      (∫ η, λ₀ η ^ n * ‖v s η‖) ≤ C * H s ^ (-L))
    (hbase : Decay 4 z)
    (hcomm : ∀ n : ℕ, 4 ≤ n → Decay n comm)
    (hcorrect : ∀ᵐ x ∂sourceTailMeasure a,
      g' x = g x - comm x - complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2)
    (horiginal : ∀ n : ℕ, 4 ≤ n → Decay n z →
      Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • g x))
    (hgain : ∀ n : ℕ, 4 ≤ n →
      Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • g' x) →
      Decay (n + 1) z ∧ Decay n dz) :
    ∀ n : ℕ, 4 ≤ n → Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • g' x) := by
  obtain ⟨B, hB⟩ := cutoff.corrected_complement_bound
  have hQ : Measurable (fun x ↦ 1 - cutoff.ps x - cutoff.es x) :=
    (measurable_const.sub cutoff.measurable_ps).sub cutoff.measurable_es
  have hstep (n : ℕ) (hn : 4 ≤ n) (hzn : Decay n z) :
      Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • g' x) := by
    obtain ⟨L, C, hL, hC, hm⟩ := hvMoment n
    have hpot := (hzn.complexConvolution (z := curry z) hH hHpos hL hC hv hz hm).2
    exact scalar_tail_decay_projected_corrected_source hQ hB hH hHpos hcorrect
      (horiginal n hn hzn) (hcomm n hn) hpot
  have hall (k : ℕ) : Decay (4 + k) z := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have hk : 4 ≤ 4 + k := Nat.le_add_right 4 k
      exact (hgain (4 + k) hk (hstep (4 + k) hk ih)).1
  intro n hn
  exact hstep n hn (Nat.add_sub_of_le hn ▸ hall (n - 4))

end Correction

section Schedule

variable {p : ℕ} {h δ a C : ℝ} {A t K : ℕ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "U" => backwardWaveWeight h δ (100 * δ) A t
local notation "Decay" => fun n u ↦ scalarTailDecay H λ₀ n a volume u

/-- For the smooth-schedule nonproduct fixed point, the Neumann-corrected
forcing projected by the terminal cutoff has decay at every order from four
onward. The weighted terminal fields, correction equation and backward gain
are the corresponding outputs of the late graph wave. The displacement
enters the nonlinear equation through its Fourier representative. -/
theorem graphJoin_projected_corrected_source_decay_of_nonproduct_fixedPoint
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hlog : 0 < Real.log (H a)⁻¹)
    (hsmall : (↑(p + 1) : ℝ) * H a ^ 2 ≤ 1)
    (cutoff : TerminalGraphCutoff H a)
    {F F' : E[a]} {R w z dz comm : ST → ℂ} {c : ℕ → ℝ → Space → ℂ}
    {q : E[a] → ℝ → Space → ℂ} {v : ℝ → Space → ℂ}
    {CR : ℕ → ℝ} {Cc : ℕ → ℕ → ℝ}
    (data : JoinWaveNonlinearData p H a R c (q F) CR Cc)
    (hw : Measurable w) (hz : Measurable z) (hdz : Measurable dz)
    (hv : Measurable (uncurry v))
    (hw₂ : MemLp w 2 (sourceTailMeasure a))
    (hwHigh : Decay 0 ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w))
    (hz₄ : MemLp (fun x : ST ↦ (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x)
      2 (sourceTailMeasure a))
    (hdz₃ : MemLp (fun x : ST ↦ (U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x)
      2 (sourceTailMeasure a))
    (hvMoment : ∀ n : ℕ, ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ᵐ s ∂τ[a],
      Integrable (fun η ↦ λ₀ η ^ n * ‖v s η‖) ∧
      (∫ η, λ₀ η ^ n * ‖v s η‖) ≤ C * H s ^ (-L))
    (hcomm : ∀ n : ℕ, 4 ≤ n → Decay n comm)
    (hqrep : ∀ᵐ x ∂sourceTailMeasure a, q F x.1 x.2 =
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
        scalarSpatialCutoffFourier cutoff.χ z x.1 x.2) :
    let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstarts
    let Δ := smoothStageIncrement A t δ
    let f₀ := fun s : ℝ ↦ 100 * δ * s
    let plus := sourcePlusWeight levels K Δ f₀ H C
    let decode := sourceDecode H (sourceFullExponent levels Δ f₀) plus
    (∀ᵐ x ∂sourceTailMeasure a, 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < plus x) →
    (∀ᵐ x ∂sourceTailMeasure a, 1 ≤ sourceTimeWeight H x.1 * plus x) →
    (∀ᵐ x ∂sourceTailMeasure a, sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) plus F x =
      R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) x) →
    (∀ᵐ x ∂sourceTailMeasure a, decode F' x = decode F x - comm x -
      complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2) →
    (∀ n : ℕ, 4 ≤ n → Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • decode F' x) →
      Decay (n + 1) z ∧ Decay n dz) →
    ∀ n : ℕ, 4 ≤ n → Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • decode F' x) := by
  intro levels Δ f₀ plus decode hpos hweight hEq hcorrect hgain
  have hH : Measurable H := by
    change Measurable (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hH₁ : ∀ᵐ s ∂τ[a], H s ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
      (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (ha.trans hs.le)))).trans hh₁
  have hj : Measurable (λ₀ : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hj₀ (ξ : Space) : 0 ≤ λ₀ ξ := (japaneseBracket_pos ξ).le
  have ha₄ := (scalar_terminal_tail_decay hh hδ ht hA hlog hj japaneseBracket_pos
    hz hdz hz₄ hdz₃).1
  refine graphJoin_projected_corrected_source_decay cutoff hH hHpos hz hv hvMoment
    ha₄ hcomm hcorrect ?_ hgain
  have hactive := measurable_smoothStageIncrement_active ht hstarts δ
  have hf₀ : Measurable f₀ := by
    dsimp only [f₀]
    fun_prop
  have hplus : Measurable plus :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive hf₀ hH
  have hexpo : sourceFullExponent levels Δ f₀ = smoothLevelLimit (100 * δ) (δ / 32) A t :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hstarts (100 * δ) δ)
  have hEq' : ∀ᵐ x ∂sourceTailMeasure a, decode F x =
      R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) x := by
    simpa only [decode, hexpo] using hEq
  have hFNeg := memLp_inv_bracket_smul_sourceDecode hH
    (measurable_sourceFullExponent levels hactive hf₀) hplus hpos hweight F
  have hRtail (j : ℕ) : Decay j (scalarFrequencyTail H λ₀ 4 R) :=
    scalar_frequency_tail_decay hh hh₁ hδ ha hj hj₀ data.measurable_residual CR
      data.residual_moment_constants data.residual_moment (Or.inr rfl) j
  obtain ⟨B, hB⟩ := cutoff.complement_bound
  intro n _ hzn
  have hregular := scalar_tail_decay_high_scalarLocalizedMultiplier hH hHpos hH₁
    cutoff.χ hw hw₂ hwHigh (s := fun y ↦ cutoff.ps y + cutoff.es y)
    (cutoff.measurable_ps.add cutoff.measurable_es) n cutoff.symbol_decay
  let kernel : 𝓢(Space, ℂ) := 𝓕 cutoff.χ
  have hmoment : Integrable (fun η ↦ λ₀ η ^ n * ‖kernel η‖) := by
    simpa only [Int.natAbs_natCast] using integrable_backwardBesselMoment_of_seminorm (n : ℤ) kernel
  have hjoined := scalar_tail_decay_joined_field hH hHpos hz kernel.continuous.measurable
    hmoment hzn hregular
  have hqtail : Decay n (scalarFrequencyTail H λ₀ 2 (uncurry (q F))) := by
    apply hjoined.congr
    filter_upwards [hqrep] with x hx
    by_cases hx' : x ∈ {y : ST | (H y.1 ^ 2)⁻¹ ≤ λ₀ y.2}
    · simpa only [scalarFrequencyTail, indicator_of_mem hx', kernel, scalarSpatialCutoffFourier,
        uncurry] using hx.symm
    · simp only [scalarFrequencyTail, indicator_of_notMem hx']
  have hct (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      Decay n (scalarFrequencyTail H λ₀ 2 (uncurry (c l))) :=
    scalar_frequency_tail_decay hh hh₁ hδ ha hj hj₀ (data.measurable_coeff l hl) (Cc l)
      (data.coeff_moment_constants l hl) (data.coeff_moment l hl) (Or.inl rfl) n
  exact scalar_tail_decay_projected_sourceDecode_of_nonproduct_fixedPoint hh hδ.le hsmall
    hEq' data.measurable_residual hRtail data.measurable_coeff data.measurable_field
    data.integrable_coeff data.integrable_field le_rfl le_rfl data.coeff_mass data.field_mass
    hct hqtail hFNeg cutoff.measurable_ps cutoff.measurable_es hB
    cutoff.complement_eq_zero cutoff.error_decay

end Schedule

end NLW
