module

public import NLW.Acoustic.VanishCloseFixedRowsLow

import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.TerminalProduct
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsMetric
import NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.LevelSeparatedTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low velocity along a sequence

Lemmas 8.2 and 8.8: for converging coefficients and tests with `w → 0` and `H⁻¹ ŵ → 0` on `H Λ ≤ 2`,
and with bounded bracket norms, velocities and residuals, the velocity `(D w)^` tends to zero on `α
≤ H Λ ≤ 2`, with the weight `1 - σ₁ (H Λ)` (away from the lower end) which vanishes at the upper
end.

* `fixedRowsGate`: the weight.
* `FixedRowsCoefficients.exists_potential_bound`: uniform Fourier coefficients of the metrics.
* `tendsto_fixedRows_low_velocity`: the limit.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

/-- A smooth weight on `α ≤ s ≤ 2`, equal to `1 - σ₁ s` for `s ≥ 2 α`. -/
@[expose] def fixedRowsGate (α s : ℝ) : ℝ := σ₁ (s / α) * (1 - σ₁ s)

theorem contDiff_fixedRowsGate (α : ℝ) : ContDiff ℝ ∞ (fixedRowsGate α) := by
  have h : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (h.comp (contDiff_id.div_const α)).mul (contDiff_const.sub h)

theorem fixedRowsGate_mem (α s : ℝ) : fixedRowsGate α s ∈ Icc (0 : ℝ) 1 := by
  have h₁ := Real.smoothTransition.nonneg (s / α - 1)
  have h₂ := Real.smoothTransition.le_one (s / α - 1)
  have h₃ := Real.smoothTransition.nonneg (s - 1)
  have h₄ := Real.smoothTransition.le_one (s - 1)
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄), (mul_le_of_le_one_left (sub_nonneg.mpr h₄) h₂).trans
    (sub_le_self 1 h₃)⟩

theorem fixedRowsGate_eq_zero {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : s ≤ α ∨ 2 ≤ s) :
    fixedRowsGate α s = 0 := by
  rcases hs with hs | hs
  · have h : Real.smoothTransition (s / α - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hα).mpr hs))
    simp only [fixedRowsGate, h, zero_mul]
  · have h : Real.smoothTransition (s - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [fixedRowsGate, h, sub_self, mul_zero]

theorem fixedRowsGate_eq {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : 2 * α ≤ s) :
    fixedRowsGate α s = 1 - σ₁ s := by
  have h : Real.smoothTransition (s / α - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hα).mpr hs])
  simp only [fixedRowsGate, h, one_mul]

section Potential

variable {κ r : ℝ} {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}

/-- The Fourier coefficients of converging metrics have a uniform decay. -/
theorem FixedRowsCoefficients.exists_potential_bound (hco : FixedRowsCoefficients r b phase S D g)
    (hb : FixedRowsLimit κ r b) (hp : ∀ n t, phase n t ∈ weylPhaseTorus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ S n, ∀ i j,
      FixedRowsAmp C fun z _ ↦ fixedRowsSlicePotential (g n) t i j z := by
  let I := ContinuousLinearMap.id ℝ Space
  obtain ⟨C, hC, hsub⟩ := fixedRowsSlicePotential_sub_amp r
  have hbI : ContDiff ℝ (8 : ℕ) fun x ↦ b x - I := hb.smooth.sub contDiff_const
  obtain ⟨L, hL, hjet⟩ := exists_fixedRows_jet_bound (k := 8) hbI (r := r)
    fun p y hy ↦ by rw [hb.exterior p y hy, sub_self]
  refine ⟨C * (1 + L), by positivity, ?_⟩
  filter_upwards [hco.metric_tendsto 1 one_pos] with n hn t ht i j
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := hn t ht
  have hsb : ContDiff ℝ 8 fun y ↦ b (phase n t, y) :=
    hb.smooth.comp (contDiff_const.prodMk contDiff_id)
  have h := hsub (A := fun _ ↦ I) (L := 1 + L) hG₁ hG₂ contDiff_const hG₃ (fun _ _ ↦ rfl)
    (fun m hm y ↦ ?_) i j
  · have e (z : Space) : 𝓕 (fun y : Space ↦ (fixedRowsEntry I i j : ℂ)) z = 0 := by
      have h₀ : fixedRowsEntry I i j = 0 := by
        rw [fixedRowsEntry_eq, sub_self]
        rfl
      rw [h₀, Real.fourier_eq']
      simp
    simpa only [e, sub_zero] using h
  · have h₁ := fixedRows_jet_sub (hG₂.sub hsb) ((contDiff_const (c := I)).sub hsb) hm
      (hG₄ m hm y) (C := L) ?_
    · simpa only [sub_sub_sub_cancel_right] using h₁
    · have h₂ : iteratedFDeriv ℝ m (fun y ↦ I - b (phase n t, y)) y =
          -iteratedFDeriv ℝ m (fun y ↦ b (phase n t, y) - I) y := by
        have e : (fun y ↦ I - b (phase n t, y)) = -fun y ↦ b (phase n t, y) - I :=
          funext fun y ↦ (neg_sub _ _).symm
        rw [e, iteratedFDeriv_neg_apply]
      rw [h₂, norm_neg]
      exact hjet _ (hp n t) m hm y

end Potential

/-- Lemmas 8.2 and 8.8: equipartition at low frequencies along a sequence. If `w → 0` and `H⁻¹ ŵ →
0` on `H Λ ≤ 2`, then `(D w)^ → 0` with the weight `fixedRowsGate α (H Λ)`. The bracket norms, the
velocities and the residuals are only bounded. -/
theorem tendsto_fixedRows_low_velocity {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {κ r : ℝ}
    {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hb : FixedRowsLimit κ r b)
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n t, phase n t ∈ weylPhaseTorus)
    {δ c Wb K₀ : ℝ} (hδ : 0 < δ) (hWb : 0 ≤ Wb) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh₀ : Tendsto h atTop (𝓝 0)) {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (hco : FixedRowsCoefficients r b phase S D g)
    {U : Set (Fin 3 → ℝ)} {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest U (v n))
    (hS : ∀ n t, 0 ≤ t → t ∉ S n → ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n))
    (hbr : ∀ n, adjointBracketNorm (v n) ≤ K₀)
    (hT : ∀ n, scalarL2Norm (scalarTransport (D n) (v n)) ≤ K₀)
    {W₀ : ℕ → CT → ℝ} (hWc : ∀ n, Continuous (W₀ n)) (hW : ∀ n x, v n x ≠ 0 → |W₀ n x| ≤ Wb)
    (hres : ∀ n, scalarL2Norm (scalarShiftedOperator (D n) (g n)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) + W₀ n x)
      c (v n)) ≤ K₀)
    (hl₂ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n ↦ lpNorm (fun z : ST ↦ fixedRowsGate α (carrierScale (h n) δ z.1 * Λ z.2) •
      scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST) atTop (𝓝 0) := by
  obtain ⟨CD, hCD, hdrift⟩ := hco.drift_bound
  obtain ⟨CP, hCP, hpot⟩ := hco.exists_potential_bound hb hp
  obtain ⟨V₁, hV₁⟩ := (hV.isBounded_of_continuous Real.two_pi_pos.ne' V.continuous).exists_norm_le
  have hV₁' (t : ℝ) : |V t| ≤ V₁ := hV₁ _ (mem_range_self t)
  have hV₁₀ : 0 ≤ V₁ := (abs_nonneg _).trans (hV₁' 0)
  have hK₀ : 0 ≤ K₀ := (Real.sqrt_nonneg _).trans (hT 0)
  have hg := fixedRowsGate_mem α
  have hψ : ContDiff ℝ ∞ fun s ↦ fixedRowsGate α s ^ 2 := (contDiff_fixedRowsGate α).pow 2
  obtain ⟨M, hM, hmain⟩ := exists_fixedRows_low_velocity hψ
    (fun s ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ (hg s).1 (hg s).2))
    (fun s hs ↦ by rw [fixedRowsGate_eq_zero hα (.inr hs.le), zero_pow two_ne_zero])
    (fun s hs ↦ by rw [fixedRowsGate_eq_zero hα (.inl (hs.trans hα.le)), zero_pow two_ne_zero])
    hδ.le c (K := 3 * (CD * (2 * Real.pi))) (by positivity) hCP hV₁₀ hWb
    (K₀ := max K₀ 1) (hK₀.trans (le_max_left _ _))
  have hlim : Tendsto (fun n ↦ M * (h n + scalarL2Norm (v n) +
      adjointLowNorm (carrierScale (h n) δ) (v n))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hh₀.add hl₂).add hlow).const_mul M
  have hsq : Tendsto (fun n ↦ lpNorm (fun z : ST ↦ fixedRowsGate α (carrierScale (h n) δ z.1 * Λ z.2) •
      scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun n ↦ sq_nonneg _) ?_
    filter_upwards [hpot, hh₀.eventually (eventually_le_nhds one_pos),
      hlow.eventually (eventually_le_nhds one_pos)] with n hn₁ hn₂ hn₃
    have hHc : Continuous (carrierScale (h n) δ) := by
      unfold carrierScale
      fun_prop
    have hH (t : ℝ) : 0 < carrierScale (h n) δ t := mul_pos (hh n) (Real.exp_pos _)
    have hVc : Continuous fun t ↦ V (1 / (δ * carrierScale (h n) δ t)) := V.continuous.comp
      (continuous_const.div (continuous_const.mul hHc) fun t ↦ (mul_pos hδ (hH t)).ne')
    have hTv : IsTest (scalarTransport (D n) (v n)) :=
      isTest_transport (hco.drift_smooth n) ⟨(hv n).1, (hv n).2.1⟩
    have hm : Measurable fun z : ST ↦ fixedRowsGate α (carrierScale (h n) δ z.1 * Λ z.2) :=
      (contDiff_fixedRowsGate α).continuous.measurable.comp
        ((hHc.measurable.comp measurable_fst).mul rowsMultiplier_bracket.measurable)
    have hmem := memLp_time_mul_scalarSpatialFourier hTv.1.continuous hTv.2 (k := fun _ ↦ 1)
      continuous_const hm (C := 1) fun z ↦ by
        rw [abs_of_nonneg (hg _).1]
        exact (hg _).2
    simp only [one_mul] at hmem
    refine Eq.trans_le ?_ (hmain (hh n) hn₂ (hco.drift_smooth n) (hco.drift_support n)
      (hco.metric_smooth n) (hco.metric_support n) hVc (fun t ↦ hV₁' _) (hWc n) (hW n) (hv n).1
      (hv n).2.1 (fun t ↦ ?_) ((hbr n).trans (le_max_left _ _)) ((hT n).trans (le_max_left _ _))
      ((hres n).trans (le_max_left _ _)) (hn₃.trans (le_max_right _ _)))
    · rw [lpNorm_two_sq_eq_integral hmem.2.2.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hg _).1, mul_pow]
    · by_cases ht : 0 ≤ t
      · by_cases hts : t ∈ S n
        · exact .inr ⟨ht, (fixedRowsSliceDrift_bounds hCD (hdrift n t hts)).1, hn₁ t hts⟩
        · exact .inl (hS n t ht hts)
      · exact .inl fun y hy ↦ ht ((hv n).2.2 _ hy).1.le
  have h₀ := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h₀
  refine h₀.congr fun n ↦ ?_
  exact Real.sqrt_sq lpNorm_nonneg

end NLW
