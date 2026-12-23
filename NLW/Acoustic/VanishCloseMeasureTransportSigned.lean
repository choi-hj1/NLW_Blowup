module

public import NLW.Acoustic.VanishCloseMeasureTransportCompare
public import NLW.Acoustic.VanishCloseMeasureTransportTransfer
public import NLW.Acoustic.VanishCloseFixedRowsLowLimit

import all NLW.Acoustic.VanishCloseFixedRowsSignedSlice
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forms of the basic pair along a sequence with a metric root

Lemma 8.10, for the fields of Section 8.11: the metric root of the displacement and the velocity,
both cut off to `H Λ ≳ 1`. Along such a sequence the forms of a test on the basic pair `(Λ ŵ, Π₁ (D
w)^)` are close to those of the test divided by powers of the ratio of a smooth metric on the pair
with the root. The finite scale goes to its limit first, for a fixed smooth metric.

* `MeasureTransportRootData`: the sequence.
* `MeasureTransportRootData.exists_approx`: the comparison.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A sequence of tests with bounded bracket norm and velocity and small low frequencies, whose coefficients converge:
the metric with eight position derivatives to `b`, at the phases. The velocity tends to zero at intermediate
frequencies. The pair with the metric root has slow limits. -/
structure MeasureTransportRootData (outer κ β₀ r δ : ℝ) (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (h : ℕ → ℝ) (phase : ℕ → ℝ → WeylPhaseAmbient) (S : ℕ → Set ℝ) (D : ℕ → Fin 3 → CT → ℝ)
    (g : ℕ → Fin 3 → Fin 3 → CT → ℝ) (v : ℕ → CT → ℂ) (K₀ K : ℝ) (μ : Fin 4 → Measure (Carrier outer)) :
    Prop where
  frame : FixedRowsFrame outer κ β₀ B
  limit : FixedRowsLimit κ r b
  damping : 0 < δ
  scale_mem : ∀ n, h n ∈ Ioc (0 : ℝ) 1
  coefficients : FixedRowsCoefficients r b phase S D g
  test : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)
  time : ∀ n t, 0 ≤ t → t ∉ S n → ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n)
  bracket_le : ∀ n, adjointBracketNorm (v n) ≤ K₀
  velocity_le : ∀ n, scalarL2Norm (scalarTransport (D n) (v n)) ≤ K₀
  mass : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0)
  low : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0)
  gate : ∀ α > (0 : ℝ), Tendsto (fun n ↦ lpNorm (fixedRowsGateVelocity α (carrierScale (h n) δ) (D n) (v n)) 2 MST)
    atTop (𝓝 0)
  slow : ∀ ho : 0 < outer, MeasureTransportSlow ho B (fun n ↦ carrierScale (h n) δ) phase h K
    (fun n ↦ fixedRowsSignedRoot (carrierScale (h n) δ) (g n) (v n))
    (fun n ↦ fixedRowsSignedVelocity (carrierScale (h n) δ) (D n) (v n)) μ

/-- Three small terms. -/
private theorem integral_norm_add_three_le {a b c : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) : ∫ t, ‖a t + b t + c t‖ ≤ (∫ t, ‖a t‖) + (∫ t, ‖b t‖) + ∫ t, ‖c t‖ := by
  have i₁ : Integrable fun t ↦ ‖a t‖ + ‖b t‖ := ha.norm.add hb.norm
  have i₂ : Integrable fun t ↦ ‖a t‖ + ‖b t‖ + ‖c t‖ := i₁.add hc.norm
  have i₃ : Integrable fun t ↦ ‖a t + b t + c t‖ := ((ha.add hb).add hc).norm
  rw [← integral_add ha.norm hb.norm, ← integral_add i₁ hc.norm]
  exact integral_mono i₃ i₂ fun t ↦ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

namespace MeasureTransportRootData

variable {outer κ β₀ r δ β K₀ K : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {h : ℕ → ℝ}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} {v : ℕ → CT → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
  (A : MeasureTransportRootData outer κ β₀ r δ B b h phase S D g v K₀ K μ)

include A

/-- The norms of the basic pair. -/
theorem basic_le (η : ℝ) (n : ℕ) : lpNorm (rowsBracketField (v n)) 2 MST ≤ K₀ ∧
    lpNorm (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) 2 MST ≤ K₀ := by
  obtain ⟨-, ⟨-, -, h₂⟩, -, ⟨-, T₂, Tn⟩, -⟩ := memLp_fixedRows_signed_fields (δ := δ) (A.scale_mem n).1
    (A.coefficients.drift_smooth n) (A.test n).1 (A.test n).2.1 1
  refine ⟨h₂.trans_le (A.bracket_le n), le_trans ?_ (Tn.trans_le (A.velocity_le n))⟩
  rw [← lpNorm_norm T₂.aestronglyMeasurable]
  refine lpNorm_mono_real T₂.norm fun z ↦ ?_
  have hz := fixedRows_cutoff_mem (carrierScale (h n) δ z.1) η z.2
  change ‖carrierP _ (carrierScale (h n) δ z.1 / η) z.2 • _‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hz.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hz.2

/-- Lemma 8.10: for a test in the region, there is a cutoff level `η ≤ β / 4` such that for every
accuracy there is a smooth metric close to the limiting one, and along the sequence the forms of the
test on the basic pair with this cutoff are close to the forms of the divided tests on the pair with
the metric root. -/
theorem exists_approx (ho : 0 < outer) (hβ : 0 < β) {F : PS × Space → ℝ} (hF : AssembleTest F)
    (hFr : tsupport F ⊆ measureTransportRegion ho β) :
    ∃ η > (0 : ℝ), 4 * η ≤ β ∧ ∀ ε > (0 : ℝ), ∃ (x₀ : ℝ) (b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space),
      0 < x₀ ∧ x₀ ≤ ε ∧ ContDiff ℝ ∞ b' ∧ (∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b' (p, y) v, v⟫_ℝ) ∧
      (∀ p ∈ weylPhaseTorus, ∀ y, ‖b' (p, y) - b (p, y)‖ ≤ x₀) ∧
      ∀ᶠ n in atTop,
        ∫ t, ‖measureTransportForm F (carrierScale (h n) δ) (phase n) (rowsBracketField (v n))
            (rowsBracketField (v n)) t -
          measureTransportForm (measureTransportTwist κ b' 2 F) (carrierScale (h n) δ) (phase n)
            (fixedRowsSignedRoot (carrierScale (h n) δ) (g n) (v n))
            (fixedRowsSignedRoot (carrierScale (h n) δ) (g n) (v n)) t‖ ≤ ε ∧
        ∫ t, ‖measureTransportForm F (carrierScale (h n) δ) (phase n) (rowsBracketField (v n))
            (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) t -
          measureTransportForm (measureTransportTwist κ b' 1 F) (carrierScale (h n) δ) (phase n)
            (fixedRowsSignedRoot (carrierScale (h n) δ) (g n) (v n))
            (fixedRowsSignedVelocity (carrierScale (h n) δ) (D n) (v n)) t‖ ≤ ε := by
  have hB := A.frame
  have hκ := hB.pos
  have hκ₁ := hB.le_one
  have hS := A.slow ho
  have hK₀ : 0 ≤ K₀ := lpNorm_nonneg.trans (A.basic_le 1 0).1
  obtain ⟨q, hq, -, ⟨a, ha, b₁, hb₁, hqs⟩, F', hF', hF₀, H₀, hH₀, htest⟩ :=
    exists_measureTransport_slot ho hκ hB.smooth hB.lower hβ hF hFr
  have hβ₀ : 0 < √β₀ := Real.sqrt_pos.mpr (zero_lt_one.trans_le hB.one_le)
  let c₁ := a / √β₀
  have hc₁ : 0 < c₁ := div_pos ha hβ₀
  let η := min (β / 4) (c₁ / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : 4 * η ≤ c₁ := by linarith only [min_le_right (β / 4) (c₁ / 4)]
  refine ⟨η, hη, by linarith only [min_le_left (β / 4) (c₁ / 4)], fun ε hε ↦ ?_⟩
  -- the constants which do not depend on the smooth metric
  obtain ⟨L₀, hmet⟩ := exists_fixedRows_approximation hκ₁ A.limit
  obtain ⟨C, hC, htr⟩ := exists_fixedRows_transfer hB ha le_rfl hb₁ hq hqs (g := fun _ ↦ 1) (s := fun _ ↦ 1)
    contDiff_const (fun _ ↦ one_pos) contDiff_const hη hηc (r + 1) (L₀ + 1)
  let K' := max K K₀
  have hK' : 0 ≤ K' := hK₀.trans (le_max_right _ _)
  let Q := 1 + 2 * K' ^ 2
  have hQ : 0 < Q := by positivity
  let P := C * 2 * K₀ + 1
  have hP : 0 < P := by positivity
  let x₀ := min (min ε (κ / 2)) (ε / (4 * (P * Q)))
  have hx₀ : 0 < x₀ := lt_min (lt_min hε (half_pos hκ)) (by positivity)
  have hx₀κ : x₀ ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hx₁ : P * x₀ * Q ≤ ε / 4 := by
    have h₁ : x₀ ≤ ε / (4 * (P * Q)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  obtain ⟨b', Cp, hb', -, hb'j, hb'L⟩ := hmet x₀ hx₀ hx₀κ
  have hjets (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) : FixedRowsJets L₀ fun y ↦ b' (p, y) :=
    ⟨(contDiff_infty.mp hb'.smooth 8).comp (contDiff_const.prodMk contDiff_id), hb'L p hp⟩
  obtain ⟨-, C', hC', htb⟩ := htr b' hb'.smooth
    (fun p hp ↦ (hjets p hp).mono (le_add_of_nonneg_right zero_le_one)) hb'.lower
  refine ⟨x₀, b', hx₀, (min_le_left _ _).trans (min_le_left _ _), hb'.smooth, hb'.lower, fun p hp y ↦ ?_, ?_⟩
  · have h₁ := hb'j p hp y 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at h₁
  -- the tests and their values at scale zero
  let G (m : ℕ) : PS × Space → ℝ := measureTransportTwist κ b' m F
  let G' (m : ℕ) : PS × Space → ℝ := measureTransportTwist κ b' m F'
  have hG (m : ℕ) : AssembleSmooth (G m) := (hF.twist hκ hb'.smooth m).toAssembleSmooth
  have hG' (m : ℕ) : AssembleSmooth (G' m) := (hF'.twist hκ hb'.smooth m).toAssembleSmooth
  have hFs := hF.toAssembleSmooth
  have hz₀ (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) (ζ y : Space) :
      F ((0, p, ζ), y) - G' 0 ((0, p, ζ), y) = 0 := by
    simp only [G', measureTransportTwist, pow_zero, one_mul, hF₀ p hp ζ y, sub_self]
  have hz (m : ℕ) (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) (ζ y : Space) :
      G' m ((0, p, ζ), y) - G m ((0, p, ζ), y) = 0 := by
    simp only [G, G', measureTransportTwist, hF₀ p hp ζ y, sub_self]
  obtain ⟨C₁, hC₁, hv₁⟩ := exists_integral_form_vanish (hFs.sub (hG' 0)) hz₀
  obtain ⟨C₂, hC₂, hv₂⟩ := exists_integral_form_vanish ((hG' 2).sub (hG 2)) (hz 2)
  obtain ⟨C₃, hC₃, hv₃⟩ := exists_integral_form_vanish ((hG' 1).sub (hG 1)) (hz 1)
  -- the errors along the sequence
  let E (n : ℕ) : ℝ := C * (scalarL2Norm (v n) + 2 * adjointLowNorm (carrierScale (h n) δ) (v n) +
    lpNorm (fixedRowsGateVelocity (c₁ / 4) (carrierScale (h n) δ) (D n) (v n)) 2 MST) +
      (C' * h n * K₀ + C * h n * K₀)
  have hh₀ : Tendsto h atTop (𝓝 0) := hS.small
  have hE : Tendsto E atTop (𝓝 0) := by
    have h₁ := ((A.mass.add (A.low.const_mul 2)).add (A.gate (c₁ / 4) (by positivity))).const_mul C
    have h₂ := ((hh₀.const_mul C').mul_const K₀).add ((hh₀.const_mul C).mul_const K₀)
    have h₃ := h₁.add h₂
    simp only [mul_zero, zero_mul, add_zero] at h₃
    exact h₃
  have hsm (C : ℝ) : Tendsto (fun n ↦ C * h n * (K' ^ 2 + K' ^ 2)) atTop (𝓝 0) := by
    have h₁ := (hh₀.const_mul C).mul_const (K' ^ 2 + K' ^ 2)
    rwa [mul_zero, zero_mul] at h₁
  have hε₄ : 0 < ε / 4 := by positivity
  filter_upwards [hE.eventually_le_const hx₀, hh₀.eventually_le_const hH₀, (hsm C₁).eventually_le_const hε₄,
    (hsm C₂).eventually_le_const hε₄, (hsm C₃).eventually_le_const hε₄,
    A.coefficients.eventually_good_slice hS.phase_mem hκ₁ A.limit hx₀ hx₀κ hb'j hjets] with n n₁ n₂ n₃ n₄ n₅ n₆
  let H : ℝ → ℝ := carrierScale (h n) δ
  let θ : ℝ → WeylPhaseAmbient := phase n
  let w₀ : ST → ℂ := rowsBracketField (v n)
  let w₁ : ST → ℂ := vanishClosePositiveTransport η H (D n) (v n)
  let u₀ : ST → ℂ := fixedRowsSignedRoot H (g n) (v n)
  let u₁ : ST → ℂ := fixedRowsSignedVelocity H (D n) (v n)
  have hw₀ : MeasureTransportField w₀ := field_bracket (A.test n)
  have hw₁ : MeasureTransportField w₁ := field_positiveTransport η (h n) δ (A.test n) (A.coefficients.drift_smooth n)
  have hu₀ : MeasureTransportField u₀ := hS.first n
  have hu₁ : MeasureTransportField u₁ := hS.second n
  have kw₀ : lpNorm w₀ 2 MST ≤ K' := (A.basic_le η n).1.trans (le_max_right _ _)
  have kw₁ : lpNorm w₁ 2 MST ≤ K' := (A.basic_le η n).2.trans (le_max_right _ _)
  have ku₀ : lpNorm u₀ 2 MST ≤ K' := (hS.first_le n).trans (le_max_left _ _)
  have ku₁ : lpNorm u₁ 2 MST ≤ K' := (hS.second_le n).trans (le_max_left _ _)
  have hh := A.scale_mem n
  have hθ (t : ℝ) : θ t ∈ weylPhaseTorus := hS.phase_mem n t
  let e : ℝ → ℝ := fixedRowsSignedError C C' (2 * x₀) (h n) (c₁ / 4) H (D n) (v n)
  have he₀ (t : ℝ) : 0 ≤ e t := by
    have := hh.1.le
    simp only [e]
    unfold fixedRowsSignedError
    positivity
  obtain ⟨he, heω⟩ := memLp_fixedRowsSignedError (δ := δ) hh.1 (A.coefficients.drift_smooth n) (A.test n).1
    (A.test n).2.1 hC hC' (by positivity : 0 ≤ 2 * x₀) (c₁ / 4)
  have heω' : lpNorm e 2 volume ≤ P * x₀ := by
    refine heω.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (A.bracket_le n) (add_nonneg (mul_nonneg hC
      (by positivity : 0 ≤ 2 * x₀)) (mul_nonneg hC' hh.1.le))
    have h₂ := mul_le_mul_of_nonneg_left (A.velocity_le n) (mul_nonneg hC hh.1.le)
    simp only [E] at n₁
    simp only [P]
    linarith only [h₁, h₂, n₁]
  -- the transfer on the slices
  have hslice (t : ℝ) :
      ‖measureTransportForm (G' 0) H θ w₀ w₀ t - measureTransportForm (G' 2) H θ u₀ u₀ t‖ ≤
          e t * (‖rowsSlice w₀ t‖ + ‖rowsSlice u₀ t‖) ∧
        ‖measureTransportForm (G' 0) H θ w₀ w₁ t - measureTransportForm (G' 1) H θ u₀ u₁ t‖ ≤
          e t * (‖rowsSlice w₁ t‖ + ‖rowsSlice u₀ t‖) := by
    rcases lt_or_ge t 0 with ht | ht
    · have hzero {G : PS × Space → ℝ} {f k : ST → ℂ} (hk : ∀ x, k (t, x) = 0) :
          measureTransportForm G H θ f k t = 0 := by
        unfold measureTransportForm
        simp only [hk, map_zero, mul_zero, integral_zero]
      rw [hzero (hw₀.forward t ht), hzero (hu₀.forward t ht), hzero (hw₁.forward t ht), hzero (hu₁.forward t ht),
        sub_self, norm_zero]
      exact ⟨mul_nonneg (he₀ t) (by positivity), mul_nonneg (he₀ t) (by positivity)⟩
    · have hHt : H t ∈ Ioc 0 H₀ := ⟨scale_pos hh.1 δ t,
        ((carrierScale_mem_Icc hh.1.le A.damping.le ht).2).trans n₂⟩
      have hgood : (∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n)) ∨
          FixedRowsGoodSlice κ (r + 1) (L₀ + 1) (2 * x₀) b' (θ t) (g n) t := by
        by_cases hts : t ∈ S n
        · exact .inr (n₆ t hts)
        · exact .inl (A.time n t ht hts)
      have hamp (m : ℕ) := fixedRowsAmplitude_slotTwist (κ := κ) (b := b') ho hHt.1
        (htest (H t) hHt (θ t) (hθ t)) m
      have hsl := fixedRows_signed_slice_le htb hC hC' (by positivity : 0 ≤ 2 * x₀) hh.1 hh.2 A.damping.le
        (hθ t) (A.coefficients.drift_smooth n) (A.coefficients.metric_smooth n) (A.test n).1 (A.test n).2.1 ht
        (hu₀.slice t) hgood
      have e₁ := hsl 0 0 (Nat.zero_le _) 0 (Nat.zero_le _) 0
      have e₂ := hsl 0 0 (Nat.zero_le _) 1 le_rfl 0
      have e₃ := hsl 0 0 (Nat.zero_le _) 1 le_rfl 1
      rw [show 0 + fixedRowsPower 0 = 1 from rfl, hamp, hamp] at e₁
      rw [show 1 + fixedRowsPower 0 = 2 from rfl, hamp, hamp] at e₂
      rw [show 1 + fixedRowsPower 1 = 1 from rfl, hamp] at e₃
      exact form_transfer (hG' 0) (hG' 1) (hG' 2) hw₀ hw₁ hu₀ hu₁ e₁ e₂ e₃
  -- the time integrals
  have hPx : 0 < P * x₀ := by positivity
  have i₀ := integral_form_le_of_slices he hPx heω' hw₀ hu₀ kw₀ ku₀ fun t ↦ (hslice t).1
  have i₁ := integral_form_le_of_slices he hPx heω' hw₁ hu₀ kw₁ ku₀ fun t ↦ (hslice t).2
  have hHm := hS.scale_measurable n
  have hθm := hS.phase_measurable n
  have hint {G : PS × Space → ℝ} (hG : AssembleSmooth G) {f k : ST → ℂ} (hf : MeasureTransportField f)
      (hk : MeasureTransportField k) : Integrable (measureTransportForm G H θ f k) :=
    (integrable_form hG hHm hθm hf hk).1
  have hvan {C : ℝ} (hC : 0 ≤ C) {f k : ST → ℂ} (kf : lpNorm f 2 MST ≤ K') (kk : lpNorm k 2 MST ≤ K') :
      C * h n * (lpNorm f 2 MST ^ 2 + lpNorm k 2 MST ^ 2) ≤ C * h n * (K' ^ 2 + K' ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ lpNorm_nonneg kf 2)
      (pow_le_pow_left₀ lpNorm_nonneg kk 2)) (mul_nonneg hC hh.1.le)
  have key {m : ℕ} {f₀ f₁ k₀ k₁ : ST → ℂ} (hf₀ : MeasureTransportField f₀) (hf₁ : MeasureTransportField f₁)
      (hk₀ : MeasureTransportField k₀) (hk₁ : MeasureTransportField k₁)
      (h₁ : ∫ t, ‖measureTransportForm (fun x ↦ F x - G' 0 x) H θ f₀ f₁ t‖ ≤ ε / 4)
      (h₂ : ∫ t, ‖measureTransportForm (G' 0) H θ f₀ f₁ t - measureTransportForm (G' m) H θ k₀ k₁ t‖ ≤ ε / 4)
      (h₃ : ∫ t, ‖measureTransportForm (fun x ↦ G' m x - G m x) H θ k₀ k₁ t‖ ≤ ε / 4) :
      ∫ t, ‖measureTransportForm F H θ f₀ f₁ t - measureTransportForm (G m) H θ k₀ k₁ t‖ ≤ ε := by
    have h₄ := integral_norm_add_three_le (hint (hFs.sub (hG' 0)) hf₀ hf₁)
      ((hint (hG' 0) hf₀ hf₁).sub (hint (hG' m) hk₀ hk₁)) (hint ((hG' m).sub (hG m)) hk₀ hk₁)
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun t ↦ ?_)))
      (h₄.trans (by simp only [Pi.sub_apply]; linarith only [h₁, h₂, h₃, hε]))
    dsimp only [Pi.sub_apply]
    rw [form_sub hFs (hG' 0) hf₀ hf₁, form_sub (hG' m) (hG m) hk₀ hk₁]
    congr 1
    ring
  have hsc := hS.scale n
  exact ⟨key hw₀ hw₀ hu₀ hu₀ (((hv₁ hθ hsc hw₀ hw₀).trans (hvan hC₁ kw₀ kw₀)).trans n₃) (i₀.trans hx₁)
      (((hv₂ hθ hsc hu₀ hu₀).trans (hvan hC₂ ku₀ ku₀)).trans n₄),
    key hw₀ hw₁ hu₀ hu₁ (((hv₁ hθ hsc hw₀ hw₁).trans (hvan hC₁ kw₀ kw₁)).trans n₃) (i₁.trans hx₁)
      (((hv₃ hθ hsc hu₀ hu₁).trans (hvan hC₃ ku₀ ku₁)).trans n₅)⟩

end MeasureTransportRootData

end NLW
