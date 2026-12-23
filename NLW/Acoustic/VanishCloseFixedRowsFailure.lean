module

public import NLW.Acoustic.VanishCloseFixedRowsBounded
public import NLW.Acoustic.VanishCloseFixedRowsSigned

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCarrierBounds
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsMetric
import NLW.Acoustic.VanishCloseFixedRowsSignedPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The covariance of the failure pair

Lemmas 8.8 and 8.9, for the failure sequence of Section 8.11. The pair consists of the metric root
of the displacement and of the velocity, both cut off to `H Λ ≳ 1`. If `w → 0` and `H⁻¹ ŵ → 0` on `H
Λ ≤ 2`, and the bracket norm, the velocity and the residual are bounded, then the frozen covariance
holds at every positive slot, with the normalization `1`.

The pair is compared with the basic pair `(Λ ŵ, P₁ (D w)^)`, for which the evolution and the rows are known.
The difference of the velocities lives at intermediate frequencies, where the equation shows that the
velocity tends to zero.

* `vanishClosePositiveSlotCovariance_signed_of_bounded`: the covariance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The saturated norm of the velocity is at most its norm. -/
theorem lpNorm_carrierR_velocity_le {H : ℝ → ℝ} (hH₀ : ∀ t, 0 < H t)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    lpNorm (fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTransport D v) z) 2 MST ≤ scalarL2Norm (scalarTransport D v) := by
  obtain ⟨-, -, -, ⟨-, T₂, Tn⟩, -⟩ := memLp_fixedRows_signed_fields (δ := 0) (h := 1) one_pos hD hv hc 1
  rw [← Tn, ← lpNorm_norm T₂.aestronglyMeasurable]
  refine lpNorm_mono_real T₂.norm fun z ↦ ?_
  have hz := carrierR_nonneg_le_one (hH₀ z.1).le (adjointAngularFrequency z.2)
  rw [norm_smul, Real.norm_of_nonneg hz.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hz.2

/-- Lemmas 8.8 and 8.9: the covariance at positive slots of the pair `(root (χ ŵ), χ (D w)^)` with
`χ = σ₁ (H Λ)`, for converging coefficients and tests with bounded bracket norm, velocity and
residual, such that `w → 0` and `H⁻¹ ŵ → 0` on `H Λ ≤ 2`. The phase may start at a time shift which
depends on the sequence. -/
theorem vanishClosePositiveSlotCovariance_signed_of_bounded {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {outer κ β r : ℝ}
    {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : FixedRowsFrame outer κ β B)
    (hb : FixedRowsLimit κ r b) {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    (s : ℕ → ℝ) {δ c Wb : ℝ} (hδ : 0 < δ) (hWb : 0 ≤ Wb) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh₀ : Tendsto h atTop (𝓝 0)) {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    (hco : FixedRowsCoefficients r b (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) S D g)
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hS : ∀ n t, 0 ≤ t → t ∉ S n → ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n)) {K₀ : ℝ}
    (hbr : ∀ n, adjointBracketNorm (v n) ≤ K₀)
    (hT : ∀ n, scalarL2Norm (scalarTransport (D n) (v n)) ≤ K₀)
    {W₀ : ℕ → CT → ℝ} (hWc : ∀ n, Continuous (W₀ n)) (hW : ∀ n x, v n x ≠ 0 → |W₀ n x| ≤ Wb)
    (hres : ∀ n, scalarL2Norm (scalarShiftedOperator (D n) (g n)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) + W₀ n x)
      c (v n)) ≤ K₀)
    (hl₂ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0))
    {f : (Carrier outer) → ℝ}
    (hf : ∀ x : Carrier outer, f x = 2 * Real.pi *
      (Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1) /
        Real.sqrt (vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1))) :
    VanishClosePositiveSlotCovariance V hB.outer_pos B
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (fun n ↦ carrierScale (h n) δ)
      (fun n ↦ vanishCloseGapAngle δ (h n))
      (fun n ↦ fixedRowsSignedRoot (carrierScale (h n) δ) (g n) (v n))
      (fun n ↦ fixedRowsSignedVelocity (carrierScale (h n) δ) (D n) (v n)) f (fun _ ↦ 1) a₀ := by
  intro φ a b₁ R ha₀a ha hb₁ hφ hφs hR hper hherm ε hε
  have hκ := hB.pos
  have hκ₁ := hB.le_one
  have hK₀ : 0 ≤ K₀ := (Real.sqrt_nonneg _).trans (hT 0)
  let phase (n : ℕ) := graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
  have hp (n : ℕ) (t : ℝ) : phase n t ∈ weylPhaseTorus :=
    graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t
  obtain ⟨X, -, hXd⟩ := exists_hasDerivAt_graphJoinLargeRebasedPhase rate L₁ L₂
  have hpm (n : ℕ) : Measurable (phase n) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hXd (s n) t).continuousAt).measurable
  -- the basic pair
  have hβ : 0 < a₀ / Real.sqrt β :=
    div_pos ha₀.1 (Real.sqrt_pos.mpr (zero_lt_one.trans_le hB.one_le))
  let η := min (1 / 2) (a₀ / Real.sqrt β / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηc : 4 * η ≤ a₀ / Real.sqrt β := by
    have := min_le_right (1 / 2) (a₀ / Real.sqrt β / 4)
    linarith
  have hH₀ (n : ℕ) (t : ℝ) : 0 < carrierScale (h n) δ t := mul_pos (hh n) (Real.exp_pos _)
  have hHm (n : ℕ) : Measurable (carrierScale (h n) δ) := (scale_continuous (h n) δ).measurable
  have hbasic := vanishClosePositiveSlotCovariance_basic_of_bounded hV hB hb ha₀ rate L₁ L₂ s hδ hη
    (min_le_left _ _) hηc hWb hh hh₀ hco hv hS hbr hWc hW hres
    (fun n ↦ (lpNorm_carrierR_velocity_le (hH₀ n) (hco.drift_smooth n) (hv n).1
      (hv n).2.1).trans (hT n)) hf (fun _ ↦ rfl)
  let ε₀ := ε * κ / 8
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀ε : ε₀ ≤ ε / 8 := by
    have := mul_le_mul_of_nonneg_left hκ₁ hε.le
    change ε * κ / 8 ≤ ε / 8
    linarith
  obtain ⟨g₀, s₀, hg₁, hs₁, hg₀, happ, hev⟩ := hbasic φ a b₁ R ha₀a ha hb₁ hφ hφs hR hper hherm ε₀ hε₀
  -- the constants which do not depend on the smooth metric
  obtain ⟨L₀, hmet⟩ := exists_fixedRows_approximation hκ₁ hb
  obtain ⟨C, hC, htr⟩ := exists_fixedRows_transfer hB ha₀.1 ha₀a hb₁ hφ hφs hg₁ hg₀ hs₁ hη hηc
    (r + 1) (L₀ + 1)
  obtain ⟨C₅, hC₅, hroot⟩ := memLp_fixedRowsSignedRoot hκ hκ₁ (r + 1) (L₀ + 1)
  obtain ⟨c₀, hc₀, hcur⟩ := exists_fixedRowsSlotCurve_bound hV hR hper
  let K := K₀ + C₅ * (K₀ + K₀)
  have hK : 0 ≤ K := by positivity
  have hKK : K₀ ≤ K := le_add_of_nonneg_right (by positivity)
  obtain ⟨x₀, hx₀, hx₀κ, hx⟩ := exists_fixedRows_small ![1 / κ, 24 * c₀ * K * (C * 2 * K₀), 0, 0]
    (e := ε₀) hε₀ (half_pos hκ)
  have hx₁ : x₀ / κ ≤ ε₀ := by
    have h₁ := hx 0
    simp only [Matrix.cons_val] at h₁
    calc
      _ = 1 / κ * x₀ := by ring
      _ ≤ _ := h₁
  have hx₂ : 24 * c₀ * K * (C * 2 * K₀) * x₀ ≤ ε₀ := by
    have h₁ := hx 1
    simpa only [Matrix.cons_val] using h₁
  obtain ⟨b', Cp, hb', hb'r, hb'j, hb'L⟩ := hmet x₀ hx₀ hx₀κ
  have hjets (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) : FixedRowsJets L₀ fun y ↦ b' (p, y) :=
    ⟨(contDiff_infty.mp hb'.smooth 8).comp (contDiff_const.prodMk contDiff_id), hb'L p hp⟩
  obtain ⟨hamp, C', hC', htb⟩ := htr b' hb'.smooth
    (fun p hp ↦ (hjets p hp).mono (le_add_of_nonneg_right zero_le_one)) hb'.lower
  refine ⟨g₀, fun x ↦ s₀ x / fixedRowsRatio κ b' x, hg₁,
    hs₁.div (contDiff_fixedRowsRatio hκ hb'.smooth) fun x ↦ (fixedRowsRatio_pos hκ b' x).ne', hg₀,
    fun x ↦ ⟨(happ x).1.trans (by linarith), ?_⟩, ?_⟩
  · have hxp : x.val.1 ∈ weylPhaseTorus := x.property.1
    have hxd : ‖x.val.2.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property.2.2.1
    have hbb : ‖b' (x.val.1, x.val.2.1) - b (x.val.1, x.val.2.1)‖ ≤ x₀ := by
      have := hb'j _ hxp x.val.2.1 0 (Nat.zero_le _)
      rwa [norm_iteratedFDeriv_zero] at this
    refine (abs_fixedRows_div_ratio_sub_one_le hκ hκ₁ hxd (hb.lower _ hxp _ _) (hb'.lower _ hxp _ _) hbb
      (happ x).2).trans ?_
    calc
      _ ≤ (ε₀ + ε₀) * (4 / κ) := mul_le_mul_of_nonneg_right (add_le_add le_rfl hx₁) (by positivity)
      _ = ε := by
        simp only [ε₀]
        field_simp
        ring
  -- the error along the sequence
  let E (n : ℕ) : ℝ := C * (scalarL2Norm (v n) + 2 * adjointLowNorm (carrierScale (h n) δ) (v n) +
    lpNorm (fixedRowsGateVelocity (a₀ / Real.sqrt β / 4) (carrierScale (h n) δ) (D n) (v n)) 2 MST) +
      (C' * h n * K₀ + C * h n * K₀)
  have hgate := tendsto_fixedRows_low_velocity hV hb hp hδ hWb hh hh₀ hco hv hS hbr hT hWc hW hres hl₂
    hlow (α := a₀ / Real.sqrt β / 4) (by positivity)
  have hE : Tendsto (fun n ↦ 24 * c₀ * K * E n) atTop (𝓝 0) := by
    have h₁ := ((hl₂.add (hlow.const_mul 2)).add hgate).const_mul C
    have h₂ := ((hh₀.const_mul C').mul_const K₀).add ((hh₀.const_mul C).mul_const K₀)
    have h₃ := (h₁.add h₂).const_mul (24 * c₀ * K)
    simp only [mul_zero, zero_mul, add_zero] at h₃
    exact h₃
  filter_upwards [hev, hE.eventually (eventually_le_nhds hε₀), hh₀.eventually (eventually_le_nhds one_pos),
    hco.eventually_good_slice hp hκ₁ hb hx₀ hx₀κ hb'j hjets] with n hn₁ hn₂ hn₃ hn₄
  have hgood (t : ℝ) (ht : 0 ≤ t) : (∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n)) ∨
      FixedRowsGoodSlice κ (r + 1) (L₀ + 1) (2 * x₀) b' (phase n t) (g n) t := by
    by_cases hts : t ∈ S n
    · exact .inr (hn₄ t hts)
    · exact .inl (hS n t ht hts)
  have hroot' := hroot (hHm n) (hco.metric_smooth n) (hv n).1 (hv n).2.1 fun t ↦ by
    by_cases ht : 0 ≤ t
    · exact (hgood t ht).imp_right fun h ↦ ⟨_, _, _, h⟩
    · exact .inl fun y hy ↦ ht ((hv n).2.2 _ hy).1.le
  have hvn := (scalarL2Norm_le_adjointBracketNorm (hv n).1 (hv n).2.1).trans (hbr n)
  have hmain := fixedRows_signed_pairing_le hV hB hb'.smooth hg₁ hg₀ hs₁ ha hb₁ hφ hφs hR hper hherm hη
    (min_le_left _ _) hC hC' (by positivity : 0 ≤ 2 * x₀) hamp htb hδ (hh n) hn₃ (hcur δ (h n)) (hpm n)
    (hp n) (hco.drift_smooth n) (hco.metric_smooth n) (hv n) hgood (K := K) (e := E n + C * 2 * K₀ * x₀)
    ⟨hroot'.1, hroot'.2.1, hroot'.2.2.1, hroot'.2.2.2.trans ((mul_le_mul_of_nonneg_left
      (add_le_add hvn (hbr n)) hC₅).trans (le_add_of_nonneg_left hK₀))⟩ ((hbr n).trans hKK)
    ((hT n).trans hKK) (by
      have h₁ := mul_le_mul_of_nonneg_left (hbr n) (add_nonneg (mul_nonneg hC
        (by positivity : 0 ≤ 2 * x₀)) (mul_nonneg hC' (hh n).le))
      have h₂ := mul_le_mul_of_nonneg_left (hT n) (mul_nonneg hC (hh n).le)
      simp only [E]
      linarith)
  refine hmain.trans ?_
  have h₁ : 24 * c₀ * K * (E n + C * 2 * K₀ * x₀) ≤ ε₀ + ε₀ := by
    calc
      _ = 24 * c₀ * K * E n + 24 * c₀ * K * (C * 2 * K₀) * x₀ := by ring
      _ ≤ _ := add_le_add hn₂ hx₂
  linarith [add_le_add hn₁ h₁]

end NLW
