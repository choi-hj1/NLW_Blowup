module

public import NLW.Acoustic.VanishCloseMeasureTransportFreeze
public import NLW.Acoustic.VanishCloseMeasureTransportPair

import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limits of the forms of tests along an extraction

(8.8), and Lemma 8.10. Along an extraction of two fields the time integrals of the pairings with the
operator of a test converge to the integrals of the test over the finite face against the measures
of the extraction.

* `MeasureTransportSlow`: two bounded sequences of fields with the slow limits of an extraction.
* `MeasureTransportSlow.tendsto_forms`: the two limits.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- Two bounded sequences of square integrable fields which vanish at negative times, at scales tending to zero
at positive times and at phases of the torus, with the slow limits of the pairings of an extraction. The limit measures
are finite, and carried by unit directions, by the closed ball of the sources and by the two faces. -/
structure MeasureTransportSlow (ho : 0 < outer) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → WeylPhaseAmbient) (h : ℕ → ℝ) (K : ℝ) (Z Y : ℕ → ST → ℂ)
    (μ : Fin 4 → Measure (Carrier outer)) : Prop where
  scale_measurable : ∀ n, Measurable (H n)
  phase_measurable : ∀ n, Measurable (θ n)
  phase_mem : ∀ n t, θ n t ∈ weylPhaseTorus
  scale : ∀ n t, 0 ≤ t → 0 < H n t ∧ H n t ≤ h n
  small : Tendsto h atTop (𝓝 0)
  first : ∀ n, MeasureTransportField (Z n)
  second : ∀ n, MeasureTransportField (Y n)
  first_le : ∀ n, lpNorm (Z n) 2 MST ≤ K
  second_le : ∀ n, lpNorm (Y n) 2 MST ≤ K
  finite : ∀ j, IsFiniteMeasure (μ j)
  direction : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1
  ball : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.1‖ ≤ outer
  faces : ∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1
  limit : ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
    Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (θ n) (H n)
      (fun a ↦ max 1 (Real.log (1 / H n a))) (weylLpPolarization (Z n) (Y n) j)) atTop
      (𝓝 (∫ x : Carrier outer, q x ∂μ j))

section Difference

variable {F G : PS × Space → ℝ} {H : ℝ → ℝ} {θ : ℝ → WeylPhaseAmbient} {u w : ST → ℂ}

theorem form_sub (hF : AssembleSmooth F) (hG : AssembleSmooth G) (hu : MeasureTransportField u)
    (hw : MeasureTransportField w) (t : ℝ) : measureTransportForm (fun x ↦ F x - G x) H θ u w t =
      measureTransportForm F H θ u w t - measureTransportForm G H θ u w t := by
  obtain ⟨C, -, h⟩ := exists_form_le hF
  obtain ⟨C', -, h'⟩ := exists_form_le hG
  obtain ⟨D, -, d⟩ := exists_assembleAmp_le hF
  obtain ⟨D', -, d'⟩ := exists_assembleAmp_le hG
  have hint {F : PS × Space → ℝ} (hF : AssembleSmooth F) (e : PS) : Integrable fun y ↦ ((F (e, y) : ℝ) : ℂ) := by
    obtain ⟨r, hr⟩ := hF.exists_radius
    refine (Complex.continuous_ofReal.comp (hF.smooth.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (hasCompactSupport_fixedRows (r := r) fun y hy ↦ ?_)
    simp only [comp_apply, id_eq, hr e y hy, Complex.ofReal_zero]
  have hamp (z ξ : Space) : assembleAmp (fun x ↦ F x - G x) (H t) (θ t) z ξ =
      assembleAmp F (H t) (θ t) z ξ - assembleAmp G (H t) (θ t) z ξ := by
    unfold assembleAmp assembleFourier
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
      ((Real.fourierIntegral_convergent_iff z).2 (hint hF _)) ((Real.fourierIntegral_convergent_iff z).2 (hint hG _))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_sub]
    ring
  unfold measureTransportForm
  rw [← integral_sub (h H θ hu hw t).1 (h' H θ hu hw t).1]
  refine integral_congr_ae ?_
  filter_upwards [((d (H t) (θ t)).op_le (hu.slice_measurable t) (hu.slice_le t)).1,
    ((d' (H t) (θ t)).op_le (hu.slice_measurable t) (hu.slice_le t)).1] with x h₁ h₂
  have e : assembleOp (fun x ↦ F x - G x) (H t) (θ t) (fun ξ ↦ u (t, ξ)) x =
      assembleOp F (H t) (θ t) (fun ξ ↦ u (t, ξ)) x - assembleOp G (H t) (θ t) (fun ξ ↦ u (t, ξ)) x := by
    unfold assembleOp weylFourierOp
    rw [← integral_sub h₁ h₂]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hamp]
    ring
  rw [e]
  ring

/-- The time integral of the pairings with a test which vanishes at scale zero has the size of the scale. -/
theorem exists_integral_form_vanish (hG : AssembleSmooth G)
    (h₀ : ∀ p ∈ weylPhaseTorus, ∀ ζ y : Space, G ((0, p, ζ), y) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ} {θ : ℝ → WeylPhaseAmbient} {h : ℝ} {u w : ST → ℂ}, (∀ t, θ t ∈ weylPhaseTorus) →
      (∀ t, 0 ≤ t → 0 < H t ∧ H t ≤ h) → MeasureTransportField u → MeasureTransportField w →
        ∫ t, ‖measureTransportForm G H θ u w t‖ ≤ C * h * (lpNorm u 2 MST ^ 2 + lpNorm w 2 MST ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_measureTransport_vanish hG h₀
  refine ⟨C, hC, fun {H θ k u w} hθ hH hu hw ↦ ?_⟩
  let a (t : ℝ) := lpNorm (fun x ↦ u (t, x)) 2 volume
  let b (t : ℝ) := lpNorm (fun x ↦ w (t, x)) 2 volume
  have hk : 0 ≤ k := ((hH 0 le_rfl).1.trans_le (hH 0 le_rfl).2).le
  have hi : Integrable fun t ↦ C * k * (a t ^ 2 + b t ^ 2) :=
    (hu.integrable_sq.1.add hw.integrable_sq.1).const_mul _
  have hle (t : ℝ) : ‖measureTransportForm G H θ u w t‖ ≤ C * k * (a t ^ 2 + b t ^ 2) := by
    have ha : 0 ≤ a t := lpNorm_nonneg
    have hb : 0 ≤ b t := lpNorm_nonneg
    rcases lt_or_ge t 0 with ht | ht
    · have e : measureTransportForm G H θ u w t = 0 := by
        unfold measureTransportForm
        simp only [hw.forward t ht, map_zero, mul_zero, integral_zero]
      rw [e, norm_zero]
      positivity
    · refine (h (H t) (hH t ht).1.le (θ t) (hθ t) (hu.slice_measurable t) (hu.slice_le t) (hw.slice_le t)).trans ?_
      have h₁ : a t * b t ≤ a t ^ 2 + b t ^ 2 := by
        nlinarith only [sq_nonneg (a t - b t), sq_nonneg (a t), sq_nonneg (b t)]
      calc C * H t * a t * b t = C * H t * (a t * b t) := by ring
        _ ≤ C * k * (a t ^ 2 + b t ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left (hH t ht).2 hC) h₁
            (mul_nonneg ha hb) (mul_nonneg hC hk)
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi (.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, integral_add hu.integrable_sq.1 hw.integrable_sq.1, hu.integrable_sq.2,
    hw.integrable_sq.2]

end Difference

namespace MeasureTransportSlow

variable {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {H : ℕ → ℝ → ℝ}
  {θ : ℕ → ℝ → WeylPhaseAmbient} {h : ℕ → ℝ} {K : ℝ} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
  (S : MeasureTransportSlow ho B H θ h K Z Y μ) {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
  (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {β : ℝ} (hβ : 0 < β)
  {F : PS × Space → ℝ} (hF : AssembleTest F) (hFr : tsupport F ⊆ measureTransportRegion ho β)

include S hκ hB hell hβ hF hFr

/-- The limits for the symbol of the extraction of a test, and the size of the difference. -/
private theorem exists_symbol : ∃ F' : PS × Space → ℝ, AssembleTest F' ∧
    (∀ p ∈ weylPhaseTorus, ∀ ζ y : Space, F ((0, p, ζ), y) - F' ((0, p, ζ), y) = 0) ∧
    Tendsto (fun n ↦ ∫ t, (measureTransportForm F' (H n) (θ n) (Z n) (Z n) t).re) atTop
      (𝓝 (measureTransportIntegral B 0 F (μ 0))) ∧
    Tendsto (fun n ↦ ∫ t, (measureTransportForm F' (H n) (θ n) (Z n) (Y n) t).im) atTop
      (𝓝 ((measureTransportIntegral B 0 F (μ 0) + measureTransportIntegral B 0 F (μ 1) -
        measureTransportIntegral B 0 F (μ 3)) / 2)) := by
  obtain ⟨q, hq, hqf, ⟨_, -, b, hb, hqs⟩, F', hF', hF₀, H₀, hH₀, htest⟩ := exists_measureTransport_slot ho hκ hB hell hβ hF hFr
  refine ⟨F', hF', fun p hp ζ y ↦ by rw [hF₀ p hp ζ y, sub_self], ?_⟩
  obtain ⟨-, -, -, -, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  -- the limits are integrals over the finite face
  have hint (j : Fin 4) : ∫ x : Carrier outer, q x ∂μ j = measureTransportIntegral B 0 F (μ j) := by
    unfold measureTransportIntegral
    rw [← integral_indicator measurableSet_graphJoinFiniteLogFace]
    refine integral_congr_ae ?_
    filter_upwards [S.direction j, S.ball j, S.faces j] with x hd hy hf
    by_cases hx : x ∈ graphJoinFiniteLogFace outer
    · rw [indicator_of_mem hx]
      have h := hqf x hd hx.2
      rw [hχ₁ _ (mem_closedBall_zero_iff.mpr hy), one_mul] at h
      simp only [measureTransportDensity, pow_zero, div_one, h]
    · rw [indicator_of_notMem hx]
      have h₁ : x.val.2.2.2.1 = 1 := hf.elim (fun h ↦ ?_) id
      · by_contra h₂
        exact ((hqs x.val h₂).2.trans_lt hb).ne h₁
      have hu : x.val.2.2.2.1 ≤ 1 := by
        have h : x.val.1 ∈ weylPhaseTorus ∧ x.val.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧
          x.val.2.2.1 ∈ closedBall (0 : Space) 1 ∧ x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧
            x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 := x.property
        exact h.2.2.2.1.2
      by_contra h₁
      exact hx ⟨h, lt_of_le_of_ne hu h₁⟩
  -- the pairings of the extraction are time integrals
  have hsmall : ∀ᶠ n in atTop, h n ≤ H₀ := S.small.eventually_le_const hH₀
  have hpol (n : ℕ) (j : Fin 4) : MeasureTransportField (weylLpPolarization (Z n) (Y n) j) := by
    fin_cases j
    · exact S.first n
    · exact S.second n
    · have h := (S.first n).add_smul (S.second n) 1
      rwa [one_smul] at h
    · exact (S.first n).add_smul (S.second n) (-Complex.I)
  have hlim (j : Fin 4) : Tendsto (fun n ↦ ∫ t, (measureTransportForm F' (H n) (θ n)
      (weylLpPolarization (Z n) (Y n) j) (weylLpPolarization (Z n) (Y n) j) t).re) atTop
        (𝓝 (measureTransportIntegral B 0 F (μ j))) := by
    rw [← hint j]
    refine (S.limit j hq).congr' (hsmall.mono fun n hn ↦ ?_)
    exact evaluatedWeylPairing_eq_form ho hF'.toAssembleSmooth (S.scale_measurable n) (S.phase_measurable n)
      (hpol n j) fun t ht ξ y ↦ htest (H n t) ⟨(S.scale n t ht).1, (S.scale n t ht).2.trans hn⟩ (θ n t)
        (S.phase_mem n t) ξ y
  refine ⟨hlim 0, ?_⟩
  refine (((hlim 0).add (hlim 1)).sub (hlim 3)).div_const 2 |>.congr fun n ↦ ?_
  have i (u w : ST → ℂ) (hu : MeasureTransportField u) (hw : MeasureTransportField w) :=
    (integrable_form hF'.toAssembleSmooth (S.scale_measurable n) (S.phase_measurable n) hu hw).1
  have i₀ := (i _ _ (S.first n) (S.first n)).re
  have i₁ := (i _ _ (S.second n) (S.second n)).re
  have i₂ := (i _ _ (S.first n) (S.second n)).im
  have e : ∫ t, (measureTransportForm F' (H n) (θ n) (weylLpPolarization (Z n) (Y n) 3)
      (weylLpPolarization (Z n) (Y n) 3) t).re =
        (∫ t, (measureTransportForm F' (H n) (θ n) (Z n) (Z n) t).re) +
          (∫ t, (measureTransportForm F' (H n) (θ n) (Y n) (Y n) t).re) -
            2 * ∫ t, (measureTransportForm F' (H n) (θ n) (Z n) (Y n) t).im := by
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae (.of_forall fun t ↦
      form_polarization hF'.toAssembleSmooth (S.first n) (S.second n) t)) ?_
    refine (integral_sub (i₀.add i₁) (i₂.const_mul 2)).trans ?_
    rw [integral_add' i₀ i₁]
    rfl
  rw [e]
  change ((∫ t, (measureTransportForm F' (H n) (θ n) (Z n) (Z n) t).re) +
    (∫ t, (measureTransportForm F' (H n) (θ n) (Y n) (Y n) t).re) - _) / 2 = _
  ring

/-- Lemma 8.10: the limits of the time integrals of the pairing of the first field with itself and
of the imaginary part of its pairing with the second field, for a test in the region. -/
theorem tendsto_forms :
    Tendsto (fun n ↦ ∫ t, (measureTransportForm F (H n) (θ n) (Z n) (Z n) t).re) atTop
      (𝓝 (measureTransportIntegral B 0 F (μ 0))) ∧
    Tendsto (fun n ↦ ∫ t, (measureTransportForm F (H n) (θ n) (Z n) (Y n) t).im) atTop
      (𝓝 ((measureTransportIntegral B 0 F (μ 0) + measureTransportIntegral B 0 F (μ 1) -
        measureTransportIntegral B 0 F (μ 3)) / 2)) := by
  obtain ⟨F', hF', h₀, hp, hc⟩ := S.exists_symbol hκ hB hell hβ hF hFr
  have hs := hF.toAssembleSmooth
  have hs' := hF'.toAssembleSmooth
  obtain ⟨C, hC, hv⟩ := exists_integral_form_vanish (hs.sub hs') h₀
  have hK : 0 ≤ K := lpNorm_nonneg.trans (S.first_le 0)
  -- the difference tends to zero
  have key (Y' : ℕ → ST → ℂ) (hY : ∀ n, MeasureTransportField (Y' n)) (hYK : ∀ n, lpNorm (Y' n) 2 MST ≤ K)
      (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      Tendsto (fun n ↦ (∫ t, L (measureTransportForm F (H n) (θ n) (Z n) (Y' n) t)) -
        ∫ t, L (measureTransportForm F' (H n) (θ n) (Z n) (Y' n) t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ C * h n * (K ^ 2 + K ^ 2)) atTop (𝓝 0) := by
      have h := (S.small.const_mul C).mul_const (K ^ 2 + K ^ 2)
      rwa [mul_zero, zero_mul] at h
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    have i₁ := (integrable_form hs (S.scale_measurable n) (S.phase_measurable n) (S.first n) (hY n)).1
    have i₂ := (integrable_form hs' (S.scale_measurable n) (S.phase_measurable n) (S.first n) (hY n)).1
    have i₃ := (integrable_form (hs.sub hs') (S.scale_measurable n) (S.phase_measurable n) (S.first n) (hY n)).1
    rw [← integral_sub (L.integrable_comp i₁) (L.integrable_comp i₂)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      i₃.norm (.of_forall fun t ↦ ?_)).trans ?_)
    · dsimp only
      rw [← map_sub, ← form_sub hs hs' (S.first n) (hY n)]
      exact hL _
    · refine (hv (S.phase_mem n) (S.scale n) (S.first n) (hY n)).trans ?_
      have hn : 0 ≤ h n := ((S.scale n 0 le_rfl).1.trans_le (S.scale n 0 le_rfl).2).le
      exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ lpNorm_nonneg (S.first_le n) 2)
        (pow_le_pow_left₀ lpNorm_nonneg (hYK n) 2)) (mul_nonneg hC hn)
  have h₁ := (key Z S.first S.first_le Complex.reCLM fun z ↦ Complex.abs_re_le_norm z).add hp
  have h₂ := (key Y S.second S.second_le Complex.imCLM fun z ↦ Complex.abs_im_le_norm z).add hc
  rw [zero_add] at h₁ h₂
  exact ⟨h₁.congr fun n ↦ sub_add_cancel _ _, h₂.congr fun n ↦ sub_add_cancel _ _⟩

end MeasureTransportSlow

end NLW
