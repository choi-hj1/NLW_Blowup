module

public import NLW.Acoustic.VanishCloseLowActualMidpoint
public import NLW.Acoustic.VanishCloseLowActualUniform
public import NLW.Acoustic.VanishCloseLowPreHarmonic

import all NLW.Acoustic.VanishCloseLowPreHarmonic
import all NLW.Acoustic.VanishCloseLowPreMidpoint
import all NLW.Acoustic.VanishCloseLowPrePolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed rows of the low window in the actual metrics

Section 8.8, Lemma 8.11. The magnitude slot of the tests is the root of the frozen metric at cycle
frequencies, and the Bloch frequency of the rows is the root of the actual metric at angular
frequencies, which is larger by the factor `2 π` in the limit. The rows below keep both roots. The
low window `k < 1 / 8` is the part `u < 1 / (16 π + 1)` of the compactified slot.

* `VanishCloseLowScales`: the slow phase, the scale and the fast angle.
* `VanishCloseLowActualRows`: the signed rows.
* `exists_vanishCloseLowTest_slot`: the tests of the low window vanish near the end of the window.
* `vanishCloseLowSesquilinear_eq_midpoint`: the pairings in midpoint form.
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

/-- The slow phase, the scale `H' = -δ H` and the fast angle `θ' = i θ / H` of a sequence. -/
structure VanishCloseLowScales (δ : ℝ) (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ)
    (θ : ℕ → ℝ → Circle) : Prop where
  phase_smooth : ∀ k, ContDiff ℝ ∞ (phase k)
  phase_mem : ∀ k a, phase k a ∈ weylPhaseTorus
  phase_deriv : ∃ S : Set WeylPhaseAmbient, IsCompact S ∧ ∀ k a, deriv (phase k) a ∈ S
  scale_smooth : ∀ k, ContDiff ℝ ∞ (H k)
  scale_pos : ∀ k a, 0 < H k a
  scale_deriv : ∀ k a, HasDerivAt (H k) (-δ * H k a) a
  angle_smooth : ∀ k, ContDiff ℝ ∞ fun a ↦ (θ k a : ℂ)
  angle_deriv : ∀ k a,
    HasDerivAt (fun a ↦ (θ k a : ℂ)) (Complex.I * ((H k a)⁻¹ : ℝ) * θ k a) a

/-- The compactified slot `x / (1 + x)` at the end `x = 1 / (16 π)` of the low window, where the
Bloch frequency `2 π x` is `1 / 8`. -/
@[expose] def vanishCloseLowSlotEnd : ℝ := 1 / (16 * Real.pi + 1)

/-- The signed rows of the two low fields at angular frequencies: `∂ₐ Y_j = -i Op(G_j) Y_j + L_j`
with real order-one generators, for forward fields which vanish outside a bounded time interval and
escape bounded frequencies. The index `true` is the field `Y₊`. The difference of the generators is
the signed exponent at the root of the actual metric. The forcing is of order one, because the frame
of the actual fields is cut off. Its pairings with the divided tests tend to zero if the tests are
supported strictly inside the low window and their metric is close to the frozen one, so that the
Bloch frequency is at most `1 / 8` on the support of the test. -/
structure VanishCloseLowActualRows {outer : ℝ} (ho : 0 < outer) (c : ℝ) (B : Metric₃)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle)
    (A : ℕ → ℝ → Space → Space →L[ℝ] Space) (ζ : ℝ → ℝ)
    (G : Bool → ℕ → ℝ → Space → Space → ℂ) (y L : Bool → ℕ → FT → ℂ) (E : ℝ) (R : ℕ → ℝ) where
  bound : ∀ j k t, WeylAmplitudeBounds (G j k t) 1
  bound_le : ∀ j k t, (bound j k t).C₀ ≤ E ∧ (bound j k t).C₁ ≤ E ∧ (bound j k t).C₂ ≤ E
  real : ∀ j k t z ξ, conj (G j k t (-z) ξ) = G j k t z ξ
  measurable_generator : ∀ j k, Measurable fun x : ℝ × Space × Space ↦ G j k x.1 x.2.1 x.2.2
  symbol : ∀ i j k t x ξ, x ∈ Metric.closedBall (0 : Space) (outer + 1) →
    weylShiftSymbol ν₀ (fun z ξ ↦ G j k t z ξ - G i k t z ξ) x ξ =
      (((lowSheetSign i - lowSheetSign j) *
        vanishCloseLowExponent ζ (H k t) (vanishCloseLowActualRoot (A k t x) ξ) : ℝ) : ℂ)
  radius_pos : ∀ k, 0 < R k
  eq_zero : ∀ j k, ∀ t ∉ Ioo (-R k) (R k), ∀ x, y j k (t, x) = 0
  forward : ∀ j k t, t < 0 → ∀ x, y j k (t, x) = 0
  escape : ∀ j, free_of_bounded_frequencies MFT (y j)
  measurable_field : ∀ j k, Measurable (y j k)
  measurable_forcing : ∀ j k, Measurable (L j k)
  memLp_forcing : ∀ j k, MemLp (fun x : FT ↦ (J x.2)⁻¹ • L j k x) 2 MFT
  differentiable : ∀ j k x t, DifferentiableAt ℝ (fun s ↦ y j k (s, x)) t
  row : ∀ j k t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ y j k (s, x)) t =
    -Complex.I * weylFourierOp ν₀ (G j k t) (fun x ↦ y j k (t, x)) x + L j k (t, x)
  tendsto_forcing : ∀ u₁ < vanishCloseLowSlotEnd, ∃ ε > 0, ∀ B' : Metric₃, ContDiff ℝ ∞ B' →
    (∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) →
    (∀ p ∈ weylPhaseTorus, ∀ y ∈ Metric.closedBall (0 : Space) (outer + 1),
      ‖B' (p, y) - B (p, y)‖ ≤ ε) →
    ∀ (i j : Bool) (n : ℤ) (g : Slot → ℂ), ContDiff ℝ ∞ g → (∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0) →
      Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
        (lowPreDividedAmplitude ho B' phase H θ g n k) (L i k) (y j k) x ∂(Measure.prod ν₀ MFT))
          atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
        (lowPreDividedAmplitude ho B' phase H θ g n k) (y i k) (L j k) x ∂(Measure.prod ν₀ MFT))
          atTop (𝓝 0)

theorem vanishCloseLowSlotEnd_pos : 0 < vanishCloseLowSlotEnd := by
  unfold vanishCloseLowSlotEnd
  positivity

theorem vanishCloseLowSlotEnd_lt_one : vanishCloseLowSlotEnd < 1 := by
  unfold vanishCloseLowSlotEnd
  rw [div_lt_one (by positivity)]
  linarith only [Real.pi_pos]

/-- Slots below the end of the window have Bloch frequency below `1 / 8`. -/
theorem two_pi_mul_slot_lt {u : ℝ} (hu : u < vanishCloseLowSlotEnd) :
    2 * Real.pi * (u / (1 - u)) < 1 / 8 := by
  have h₁ : 0 < 1 - u := by linarith only [hu, vanishCloseLowSlotEnd_lt_one]
  rw [vanishCloseLowSlotEnd, lt_div_iff₀ (by positivity)] at hu
  rw [← mul_div_assoc, div_lt_iff₀ h₁]
  linarith only [hu]

/-- A test with compact support in the open low window vanishes near the end of the window. -/
private theorem exists_vanishCloseLowTest_slot {f : Ray → ℝ} (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ∃ u₁, 0 ≤ u₁ ∧ u₁ < vanishCloseLowSlotEnd ∧
      ∀ x : Slot, u₁ ≤ x.2.2.2 → lowPreSlotTest f x = 0 := by
  obtain ⟨m, hm₀, hm, hK⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 / (16 * Real.pi) ∧
      ∀ x ∈ tsupport f, x 10 ≤ m := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, by positivity, fun x hx ↦ by simp [h] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hfc.isCompact.exists_isMaxOn h (continuous_apply 10).continuousOn
      refine ⟨max (x₀ 10) 0, le_max_right _ _, max_lt ?_ (by positivity), fun x hx ↦
        (hmax hx).trans (le_max_left _ _)⟩
      have h₁ : 2 * Real.pi * x₀ 10 < 1 / 8 := hfs hx₀
      rw [lt_div_iff₀ (by positivity)]
      linarith only [h₁]
  let m' := (m + 1 / (16 * Real.pi)) / 2
  have hm₁ : m < m' := by dsimp only [m']; linarith only [hm]
  have hm₂ : m' < 1 / (16 * Real.pi) := by dsimp only [m']; linarith only [hm]
  have hm' : 0 ≤ m' := hm₀.trans hm₁.le
  have h1 : 0 < 1 + m' := by linarith only [hm']
  refine ⟨m' / (1 + m'), div_nonneg hm' h1.le, ?_, fun x hx ↦ ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at hm₂
    rw [vanishCloseLowSlotEnd, div_lt_div_iff₀ h1 (by positivity)]
    linarith only [hm₂]
  · refine Complex.ofReal_eq_zero.mpr ?_
    rcases le_or_gt (3 / 4) x.2.2.2 with h | h
    · exact vanishCloseLowTest_eq_zero f h
    · rw [vanishCloseLowTest]
      refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hm ↦ ?_)
      have h₁ : x.2.2.2 / (1 - x.2.2.2) ≤ m := hK _ hm
      rw [div_le_iff₀ (by linarith only [h])] at h₁
      rw [div_le_iff₀ h1] at hx
      nlinarith only [hx, h₁, hm₁, h, hm₀, hm']

section Midpoint

variable {outer : ℝ} {ho : 0 < outer} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}

/-- The pairing of two fields at cycle frequencies is a multiple of the midpoint pairing at angular
frequencies. -/
private theorem vanishCloseLowSesquilinear_eq_midpoint {c : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Continuous (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Continuous (H k))
    (hH : ∀ k a, 0 ≤ H k a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ (lowPreSlotTest f)) (n : ℤ)
    {u v U V : ℕ → FT → ℂ} {α β : ℂ} (hum : ∀ k, Measurable (u k)) (hvm : ∀ k, Measurable (v k))
    (hu₂ : ∀ k, MemLp (u k) 2 MFT) (hv₂ : ∀ k, MemLp (v k) 2 MFT)
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hU₂ : ∀ k, MemLp (U k) 2 MFT) (hV₂ : ∀ k, MemLp (V k) 2 MFT)
    (hU : ∀ k, U k =ᵐ[MFT] fun x ↦ α * u k (x.1, (2 * Real.pi) • x.2))
    (hV : ∀ k, V k =ᵐ[MFT] fun x ↦ β * v k (x.1, (2 * Real.pi) • x.2)) (k : ℕ) :
    vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) n U V k =
      α * conj β * ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * ∫ x, highPhysicalMidpointKernel id
        (lowPreFullAmplitude ho B phase H θ (lowPreSlotTest f) n k) (u k) (v k) x
          ∂(Measure.prod ν₀ MFT) := by
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hVU := (lowPre_action (τ := (volume : Measure ℝ)) (r := outer + 1)
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB hχs
    (hχK.trans Metric.ball_subset_closedBall) (contDiff_vanishCloseLowTest hf)
    (continuous_const.sub hρs.continuous).measurable
    (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
    (hp k).measurable (hpA k) (hHm k).measurable (hH k)
    (N := fun a ↦ max 1 (Real.log (1 / H k a)))
    (measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k).measurable)))
    (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _)) (hUm k) (hVm k) (hU₂ k) (hV₂ k)).1
  have hw : Continuous fun y : Circle ↦ ((y ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  have hj := (hVU.integrable_mul (memLp_joint_conj (hV₂ k))).bdd_mul (c := 1)
    (f := fun x : FT ↦ ((θ k x.1 ^ n : Circle) : ℂ))
    (hw.measurable.comp ((hθ k).comp measurable_fst)).aestronglyMeasurable
    (.of_forall fun x ↦ (Circle.norm_coe _).le)
  have hi := integrable_lowPreFullAmplitude ho hc hEll hB hφ n k (hθ k) (hp k) (hpA k) (hHm k)
    (hH k) (hum k) (hvm k) (hu₂ k) (hv₂ k)
  rw [← lowPreFullAmplitude_eq] at hi ⊢
  exact integral_lowPre_cycle_eq_midpoint (hum k) (hUm k) (hU k) (hV k) hj hi

end Midpoint

end NLW
