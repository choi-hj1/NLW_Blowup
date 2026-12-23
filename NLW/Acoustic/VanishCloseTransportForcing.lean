module

public import NLW.Acoustic.GraphJoinSignedMixedForcing
public import NLW.Acoustic.VanishCloseTransportLower

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedMixedForcing
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.GraphJoinSignedWeakBalance
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauBandLaw
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportLower
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.LowCarrierTransition
import all NLW.Scalar.PhysicalCarrierClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forcing in the band balance

Section 8.9, (8.14): along the failure sequence the tests and their residuals tend to zero in `L²`.
The second Weyl remainders of the metric root, the slow potential and the shifted residual are
bounded by these norms, so they tend to zero as well, and the uniform operator bound for the band
test removes them from the balance. Only the terms carrying a derivative or a commutator of the
low-frequency cutoff remain.

* `vanishCloseCutoffForcing`: the cutoff terms of the forcing.
* `GraphJoinFailureSequence.tendsto_bandForcingRow_sub_cutoff`: the other terms tend to zero.
* `GraphJoinFailureSequence.tendsto_bandRemainderRow_iff_cutoff`: the remainder of the band balance
  tends to zero exactly when the pairing with the cutoff terms does, assuming that the pairing of
  the slab-derivative amplitude vanishes.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Jb" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The displacement and velocity components of the forcing which carry a derivative or a commutator
of the low-frequency cutoff. -/
@[expose] def vanishCloseCutoffForcing
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (u : CT → ℂ) (k δ : ℝ)
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : (FT → ℂ) × (FT → ℂ) :=
  let χ := fun s ↦ Real.smoothTransition (s - 1)
  let H := carrierScale k δ
  let B₁ (i : Fin 3) (p : CT) : ℝ := B (levelPhysicalCoordinates p) i
  let d := graphJoinCommonDriftAmplitude B₁
  let q t := graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) false
  let w (t : ℝ) (x : Space) := physicalCarrierAngularProfile u (t, x)
  let v (t : ℝ) (x : Space) := physicalCarrierAngularProfile (scalarTransport B₁ u) (t, x)
  (fun z ↦ weylFourierOp νs (q z.1) (positiveCutoffDrift νs (H z.1) δ χ (d z.1) (w z.1)) z.2,
    fun z ↦ positiveCutoffDrift νs (H z.1) δ χ (d z.1) (v z.1) z.2 +
      ∑ i, ∑ j, lowCarrierCommutator volume (H z.1) χ
        (lowCarrierMetricAmplitude (b₁ z.1 i j) i j) (w z.1) z.2)

/-- Measurable states tending to zero in `L²`. -/
private def TendsZeroL2 (u : ℕ → FT → ℂ) : Prop :=
  (∀ n, Measurable (u n) ∧ MemLp (u n) 2 MFT) ∧ Tendsto (fun n ↦ lpNorm (u n) 2 MFT) atTop (𝓝 0)

private theorem TendsZeroL2.of_bound {u : ℕ → FT → ℂ} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (C : ℝ)
    (h : ∀ n, Measurable (u n) ∧ MemLp (u n) 2 MFT ∧ lpNorm (u n) 2 MFT ≤ C * a n) :
    TendsZeroL2 u := by
  refine ⟨fun n ↦ ⟨(h n).1, (h n).2.1⟩, squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (h n).2.2) ?_⟩
  simpa only [mul_zero] using ha.const_mul C

private theorem TendsZeroL2.add {u v : ℕ → FT → ℂ} (hu : TendsZeroL2 u) (hv : TendsZeroL2 v) :
    TendsZeroL2 (fun n ↦ u n + v n) := by
  have h := hu.2.add hv.2
  rw [add_zero] at h
  exact ⟨fun n ↦ ⟨(hu.1 n).1.add (hv.1 n).1, (hu.1 n).2.add (hv.1 n).2⟩,
    squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (fun n ↦ lpNorm_add_le (hu.1 n).2 (by norm_num)) h⟩

private theorem TendsZeroL2.const_smul {u : ℕ → FT → ℂ} (hu : TendsZeroL2 u) (c : ℂ) :
    TendsZeroL2 (fun n ↦ c • u n) :=
  .of_bound hu.2 ‖c‖ fun n ↦ ⟨(hu.1 n).1.const_smul c, (hu.1 n).2.const_smul c, by
    rw [lpNorm_const_smul, coe_nnNorm]⟩

private theorem TendsZeroL2.sub {u v : ℕ → FT → ℂ} (hu : TendsZeroL2 u) (hv : TendsZeroL2 v) :
    TendsZeroL2 (fun n ↦ u n - v n) := by
  have h := hu.add (hv.const_smul (-1))
  refine (funext fun n ↦ ?_ : (fun n ↦ u n + (-1 : ℂ) • v n) = fun n ↦ u n - v n) ▸ h
  rw [neg_smul, one_smul, sub_eq_add_neg]

private theorem TendsZeroL2.congr {u v : ℕ → FT → ℂ} (hu : TendsZeroL2 u) (h : ∀ n p, u n p = v n p) :
    TendsZeroL2 v :=
  (funext fun n ↦ funext (h n) : u = v) ▸ hu

/-- The angular profile of a compact smooth test has the norm of the test. -/
private theorem profile_memLp {f : CT → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Measurable (physicalCarrierAngularProfile f) ∧ MemLp (physicalCarrierAngularProfile f) 2 MFT ∧
      lpNorm (physicalCarrierAngularProfile f) 2 MFT = scalarL2Norm f := by
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have h := physicalCarrierAngularProfile_weight f (fun _ _ ↦ 1)
  simp only [one_smul, hν] at h
  exact ⟨((measurable_scalarSpatialFourier hf.continuous).comp
    adjointAngularCoordinates.symm.measurable).const_smul _,
    h.1.mpr (hν ▸ memLp_scalarSpatialFourier_test hf hfc),
    h.2.trans (hν ▸ carrier_plancherel_lpNorm hf hfc)⟩

/-- The high-frequency cutoff does not increase the norm. -/
private theorem cutoff_memLp {H : ℝ → ℝ} (hH : Measurable H) {u : FT → ℂ} (hum : Measurable u)
    (hu : MemLp u 2 MFT) :
    let U (p : FT) := carrierP (fun a ↦ Real.smoothTransition (a - 1)) (H p.1) p.2 • u p
    Measurable U ∧ MemLp U 2 MFT ∧ lpNorm U 2 MFT ≤ lpNorm u 2 MFT := by
  intro U
  have hm : Measurable U :=
    (Real.smoothTransition.continuous.measurable.comp (((hH.comp measurable_fst).mul
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
        measurable_snd)).sub_const 1)).smul hum
  refine ⟨hm, ?_⟩
  simpa only [one_mul] using memLp_and_lpNorm_le_of_bound hm.aestronglyMeasurable hu zero_le_one
    (fun x ↦ by
      change ‖Real.smoothTransition _ • u x‖ ≤ 1 * ‖u x‖
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _))

/-- The forcing minus its cutoff terms tends to zero in `L²` when the tests and the shifted
residuals do. -/
private theorem tendsZero_forcing_sub_cutoff
    (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space) (w : ℕ → CT → ℂ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (V : ℕ → ℝ → ℝ) (W : ℕ → CT → ℝ)
    (hV : ∀ n, ContDiff ℝ ∞ (V n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (k c : ℕ → ℝ) (hk : ∀ n, 0 < k n) (δ : ℝ)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ n t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ n t i j y = (b n i j (t, y) : ℂ))
    {M A R P : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hbj : ∀ n t i j r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (fun x ↦ b n i j (t, x)) y‖ ≤ M)
    (hdA : ∀ n t, ∃ h : WeylAmplitudeBounds
      (graphJoinCommonDriftAmplitude (fun i p ↦ B n (levelPhysicalCoordinates p) i) t) 1,
        h.C₀ ≤ A ∧ h.C₁ ≤ A ∧ h.C₂ ≤ A)
    (hrA : ∀ n t, ∃ h : WeylAmplitudeBounds (graphJoinMaterialRateAmplitude (b n) (B n) t) 0,
      h.C₀ ≤ R ∧ h.C₁ ≤ R)
    (hamp : ∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t, ∃ h : WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ b n i j (t, y)) inv) (if inv then -1 else 1),
        h.C₀ = D ∧ h.C₁ = D ∧ h.C₂ = D)
    (hVb : ∀ n t, |V n t| ≤ P) (hWb : ∀ n p, |W n p| ≤ P) (hcb : ∀ n, |c n| ≤ P)
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0))
    (he₀ : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator
      (fun i p ↦ B n (levelPhysicalCoordinates p) i) (fun i j p ↦ b n i j (levelPhysicalCoordinates p))
      (fun z ↦ V n z.1 / carrierScale (k n) δ z.1 ^ 2 + W n z) (c n) (w n))) atTop (𝓝 0)) :
    TendsZeroL2 (fun n ↦ (vanishCloseForcing (b n) (B n) (w n) (V n) (W n) (k n) δ (c n) (b₁ n)).1 -
        (vanishCloseCutoffForcing (b n) (B n) (w n) (k n) δ (b₁ n)).1) ∧
      TendsZeroL2 (fun n ↦ (vanishCloseForcing (b n) (B n) (w n) (V n) (W n) (k n) δ (c n) (b₁ n)).2 -
        (vanishCloseCutoffForcing (b n) (B n) (w n) (k n) δ (b₁ n)).2) := by
  let H (n : ℕ) := carrierScale (k n) δ
  let β (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) := b n i j (t, y)
  let B₁ (n : ℕ) (i : Fin 3) (p : CT) := B n (levelPhysicalCoordinates p) i
  let d (n : ℕ) := graphJoinCommonDriftAmplitude (B₁ n)
  let r (n : ℕ) := graphJoinMaterialRateAmplitude (b n) (B n)
  let q (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) false
  let e (n : ℕ) := scalarShiftedOperator (B₁ n) (fun i j p ↦ b n i j (levelPhysicalCoordinates p))
    (fun z ↦ V n z.1 / H n z.1 ^ 2 + W n z) (c n) (w n)
  let χ (s : ℝ) := Real.smoothTransition (s - 1)
  let w₀ (n : ℕ) := physicalCarrierAngularProfile (w n)
  let U₁ (n : ℕ) (p : FT) := carrierP χ (H n p.1) p.2 • w₀ n p
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk n) (Real.exp_pos _)
  have hbm (n : ℕ) (i j : Fin 3) : Measurable (fun p : FT ↦ β n p.1 i j p.2) :=
    (hb n i j).continuous.measurable
  have hBs (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (B₁ n i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      ((hB n).comp levelPhysicalCoordinates.contDiff)
  have hVs (n : ℕ) : ContDiff ℝ ∞ (fun z : CT ↦ V n z.1 / H n z.1 ^ 2 + W n z) :=
    (((hV n).comp contDiff_fst).div (((hH n).comp contDiff_fst).pow 2)
      (fun x ↦ pow_ne_zero _ (hHp n x.1).ne')).add (hW n)
  have hteste (n : ℕ) : IsTest (e n) := isTest_shifted (hBs n)
    (fun i j ↦ (hb n i j).comp levelPhysicalCoordinates.contDiff) (hVs n) (c n) ⟨hw n, hwc n⟩
  have hprof (n : ℕ) := profile_memLp (hw n) (hwc n)
  have hcut {f : ℕ → CT → ℂ} (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hfc : ∀ n, HasCompactSupport (f n))
      {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (C : ℝ) (hfa : ∀ n, scalarL2Norm (f n) ≤ C * a n) :
      TendsZeroL2 (fun n (p : FT) ↦ carrierP χ (H n p.1) p.2 • physicalCarrierAngularProfile (f n) p) := by
    refine .of_bound ha C fun n ↦ ?_
    obtain ⟨h₁, h₂, h₃⟩ := profile_memLp (hf n) (hfc n)
    obtain ⟨g₁, g₂, g₃⟩ := cutoff_memLp (hH n).continuous.measurable h₁ h₂
    exact ⟨g₁, g₂, g₃.trans (h₃.trans_le (hfa n))⟩
  have hU : TendsZeroL2 U₁ := hcut hw hwc hw₀ 1 fun n ↦ (one_mul _).ge
  have hqm (n : ℕ) := measurable_graph_join_metric_signed_amplitude_family (β n) (hbm n) false
  obtain ⟨Q, hQ, Hq⟩ := hamp false
  choose hq hq₀ hq₁ hq₂ using Hq
  choose hd hd₀ hd₁ hd₂ using hdA
  choose hr hr₀ hr₁ using hrA
  have hdM (n : ℕ) : Measurable (fun p : PT ↦ d n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_common_drift_family B₁ (fun n i ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp (hB n).continuous).measurable) n
  have hrM (n : ℕ) : Measurable (fun p : PT ↦ r n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_material_rate_amplitude (b n) (B n) (hb n) (hB n)
  have hmoment : Integrable (weylPairMoment 0 0) νs := by
    have he : weylPairMoment 0 0 = fun z : Space ↦ (2 * Jb z) ^ (6 : ℕ) := by
      funext z
      have he : (6 : ℝ) + |(0 : ℝ) - 0| + |(0 : ℝ)| = (6 : ℕ) := by norm_num
      rw [weylPairMoment, he, Real.rpow_natCast]
    rw [he]
    exact graph_join_signedShift_weight_six
  have hfactor : TendsZeroL2 (fun n (p : FT) ↦ metricDriftFactorRemainder νs νs νs (d n p.1) (r n p.1)
      (q n p.1) (fun y ↦ U₁ n (p.1, y)) p.2) :=
    .of_bound hU.2 _ fun n ↦ memLp_graph_join_metric_factor_remainder (μ := νs) (ρ := νs) (ν := νs)
      (hdM n) (hrM n) (hqm n) (hd n) (hr n) (hq n) hmoment hmoment hmoment hA hR hQ
      (fun t ↦ ⟨hd₀ n t, hd₁ n t, hd₂ n t⟩) (fun t ↦ ⟨hr₀ n t, hr₁ n t⟩)
      (fun t ↦ ⟨(hq₀ n t).le, (hq₁ n t).le, (hq₂ n t).le⟩) (hU.1 n).1 (hU.1 n).2
  have hb₁' (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) :
      b₁ n t i j y = ((β n t i j y - (if i = j then 1 else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, eq_sub_iff_add_eq, add_comm]
    exact hb₁ n t i j y
  have hb₁m (n : ℕ) (i j : Fin 3) :
      Measurable (fun p : FT ↦ unitaryAngularFourier (b₁ n p.1 i j) p.2) := by
    have he : (fun p : FT ↦ b₁ n p.1 i j p.2) =
        fun p : FT ↦ ((β n p.1 i j p.2 - (if i = j then 1 else 0) : ℝ) : ℂ) :=
      funext fun p ↦ hb₁' n p.1 i j p.2
    exact measurable_graph_join_perturbation_fourier (fun t ↦ b₁ n t i j)
      (he.symm ▸ ((hbm n i j).sub_const _).complex_ofReal)
  obtain ⟨Db, hDb, hbdecay⟩ := exists_graph_join_velocity_metric_fourier_decay
    (fun p : ℕ × ℝ ↦ β p.1 p.2) (fun p : ℕ × ℝ ↦ b₁ p.1 p.2) hK
    (fun p ↦ hb₁' p.1 p.2)
    (fun p i j ↦ (hb p.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun p i j y ↦ hbE p.1 i j (p.2, y)) hM (fun p ↦ hbj p.1 p.2)
  have hsquare : TendsZeroL2 (fun n (p : FT) ↦
      weylPairIntegral νs νs (weylSquareRemainderAmplitude (q n p.1)) (fun y ↦ U₁ n (p.1, y)) p.2 -
        positiveMetricFourierCorrection (b₁ n p.1) (fun y ↦ U₁ n (p.1, y)) p.2) :=
    .of_bound hU.2 _ fun n ↦ memLp_graph_join_physical_metric_square_error (b₁ n) (hb₁m n) hDb hQ
      (fun t ↦ hbdecay (n, t)) (hqm n) (hq n) (fun t ↦ ⟨(hq₀ n t).le, (hq₁ n t).le, (hq₂ n t).le⟩)
      (hU.1 n).1 (hU.1 n).2
  obtain ⟨Dr, -, hrB⟩ := exists_graph_join_uniform_reciprocal_remainder β hbm hamp
    (fun n ↦ (hH n).continuous.measurable) hHp (fun n ↦ (hV n).continuous.measurable) hP hVb
    (fun n ↦ (hprof n).1) (fun n ↦ (hprof n).2.1)
  have hrapid : TendsZeroL2 (fun n (p : FT) ↦ (V n p.1 : ℂ) • ((H n p.1 ^ 2)⁻¹ •
      weylPairIntegral νs νs (weylPairRemainderAmplitude
        (graphJoinMetricSignedAmplitude (β n p.1) true) (q n p.1)) (fun y ↦ U₁ n (p.1, y)) p.2)) :=
    .of_bound hw₀ Dr fun n ↦ ⟨(hrB n).1, (hrB n).2.1,
      (hrB n).2.2.trans_eq (congrArg (Dr * ·) (hprof n).2.2)⟩
  let f (n : ℕ) (p : CT) := (W n p + c n ^ 2) • w n p
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := ((hW n).add contDiff_const).smul (hw n)
  have hfc (n : ℕ) : HasCompactSupport (f n) := by
    change HasCompactSupport ((fun p : CT ↦ W n p + c n ^ 2) • w n)
    exact (hwc n).smul_left
  have hfn (n : ℕ) : scalarL2Norm (f n) ≤ (P + P ^ 2) * scalarL2Norm (w n) := by
    have hu : MemLp (w n) 2 (volume : Measure CT) :=
      (hw n).continuous.memLp_of_hasCompactSupport (hwc n)
    rw [scalarL2Norm_eq_lpNorm (hf n).continuous.aestronglyMeasurable]
    have hce : c n ^ 2 ≤ P ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcb n) _
    have hF := lpNorm_mono_real (f := f n) (hu.norm.const_smul (P + P ^ 2)) (fun p ↦ by
      change ‖(W n p + c n ^ 2) • w n p‖ ≤ (P + P ^ 2) * ‖w n p‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg (c n))]
        exact add_le_add (hWb n p) hce)) (norm_nonneg _))
    rwa [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity : 0 ≤ P + P ^ 2),
      lpNorm_norm hu.aestronglyMeasurable, ← scalarL2Norm_eq_lpNorm hu.aestronglyMeasurable] at hF
  have hslow := hcut hf hfc hw₀ _ hfn
  have hres := hcut (fun n ↦ (hteste n).1) (fun n ↦ (hteste n).2) he₀ 1 fun n ↦ (one_mul _).ge
  constructor
  · refine hfactor.congr fun n p ↦ ?_
    exact (add_sub_cancel_left _ _).symm
  · refine (((hsquare.add hrapid).add hres).sub hslow).congr fun n p ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, vanishCloseForcing, vanishCloseCutoffForcing]
    ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The cutoff terms of the forcing of the extracted member. -/
@[expose] def bandCutoffForcing (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) :
    (FT → ℂ) × (FT → ℂ) :=
  vanishCloseCutoffForcing (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.k (S.σ m)) δ b₁

/-- The pairing of a test with the cutoff terms of the two signed rows. -/
@[expose] def bandCutoffRow (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (q : Slice) : ℝ :=
  let E := S.bandCutoffForcing m b₁
  2 * ((graphJoinMidpointPairing νs q (fun p ↦ highSignPlus (E.1 p) (E.2 p))
      (S.bandMode m true)).re -
    (graphJoinMidpointPairing νs q (fun p ↦ highSignMinus (E.1 p) (E.2 p))
      (S.bandMode m false)).re)

/-- The shifted operator with the coefficients of a member is the operator of its profile. -/
private theorem shifted_operator_eq (l : ℕ) :
    scalarShiftedOperator (fun i p ↦ S.drift l (levelPhysicalCoordinates p) i)
      (fun i j p ↦ S.metric l i j (levelPhysicalCoordinates p))
      (fun z ↦ S.rapidPotential l z.1 / carrierScale (S.k l) δ z.1 ^ 2 + S.slowPotential l z)
      S.cStar (S.v l) = (F (S.h l)).operator δ 0 1 (S.k l) 0 S.cStar (S.v l) := by
  have hb : (fun i j p ↦ S.metric l i j (levelPhysicalCoordinates p)) =
      (F (S.h l)).b δ 0 1 (S.k l) 0 :=
    funext fun i ↦ funext fun j ↦ funext (S.metric_levelPhysicalCoordinates l i j)
  rw [hb]
  congr 1
  funext p
  change S.rapidPotential l p.1 / carrierScale (S.k l) δ p.1 ^ 2 + S.slowPotential l p =
    (carrierScale (S.k l) δ p.1)⁻¹ ^ 2 * S.rapidPotential l p.1 + S.slowPotential l p
  rw [div_eq_mul_inv, inv_pow, mul_comm (S.rapidPotential l p.1)]

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (j₀ : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ)
  {K : Set Space} (hK : IsCompact K)
  (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
  (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
  (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
  {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
  (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
  (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
  (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
  {χ : ℕ → ℝ → ℝ} (hχ : ∀ m, ContDiff ℝ ∞ (χ m)) (hχc : ∀ m, HasCompactSupport (χ m))
  (hχ₀ : ∀ m, tsupport (χ m) ⊆ Ici (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
  {c cs : ℝ} (hc : 0 < c) (hcs : 0 < cs) (hn₁ : ∀ j, 1 ≤ n j)
  (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j) (hw₁ : ∀ j ≥ j₀, w j ≤ 1)
  (hhigh : ∀ j ≥ j₀, 1 ≤ n j - 3 * w j) (hgap : ∀ j ≥ j₀, n (j + 1) ≤ 2 * n j)
  (hsep : ∀ j ≥ j₀, cs ≤ n (j + 1) - n j)
  (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
  {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
    ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
  {D : ℝ} (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
      P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
  (hV : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m)))
  (hW : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m)))
  (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
  (hb₁ : ∀ m t i j y,
    ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ))

include hK hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate hV hW hb₁

omit hδ hc₀ hF hrate hV hW hb₁ in
/-- The uniform bounds of the four amplitudes of the actual coefficients. -/
private theorem exists_coefficient_amplitude_bounds :
    (∃ A ≥ (0 : ℝ), ∀ m t, ∃ h : WeylAmplitudeBounds (graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1,
          h.C₀ ≤ A ∧ h.C₁ ≤ A ∧ h.C₂ ≤ A) ∧
      ∀ inv : Bool, ∃ A ≥ (0 : ℝ), ∀ m t, ∃ h : WeylAmplitudeBounds
        (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) inv)
          (if inv then -1 else 1), h.C₀ = A ∧ h.C₁ = A ∧ h.C₂ = A := by
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  obtain ⟨-, A, hA, hA'⟩ := exists_graph_join_common_drift_amplitude_bounds hK
    (fun m i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i)
    (fun m i ↦ ((hproj i).continuous.comp (hB m).continuous).measurable)
    (fun m i t ↦ ((hproj i).comp ((hB m).comp (contDiff_const.prodMk contDiff_id))).of_le (by simp))
    (fun m i t ↦ closure_minimal (fun x hx ↦ by
      by_contra hn
      exact hx (by
        change S.drift (S.σ m) (t, x) i = 0
        rw [hBE m (t, x) hn, PiLp.zero_apply])) hK.isClosed) hM₁ hBj
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ K := by
    by_contra h
    push Not at h
    exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK)
  refine ⟨⟨A, hA, fun m t ↦ ?_⟩, fun inv ↦ ?_⟩
  · obtain ⟨h, h₀, h₁, h₂⟩ := hA' m t
    exact ⟨h, h₀.le, h₁.le, h₂.trans_le hA⟩
  · obtain ⟨D, hD, h⟩ := exists_graph_join_metric_angular_amplitude_bounds
      (fun (a : ℕ × ℝ) i j x ↦ S.metric (S.σ a.1) i j (a.2, x)) hK hy₀ hM hκ
      (fun a i j ↦ (hb a.1 i j).comp (contDiff_const.prodMk contDiff_id))
      (fun a i j y hy ↦ hbE a.1 i j (a.2, y) hy) (fun a ↦ hbj a.1 a.2)
      (fun a y ξ ↦ hell a.1 (a.2, y) ξ) inv
    exact ⟨D, hD, fun m t ↦ h (m, t)⟩

/-- Section 8.9, (8.14): the lower terms of the late members are square integrable. -/
theorem eventually_bandLower_memLp :
    ∀ᶠ m in atTop, ∀ plus, Measurable (S.bandLower m (b₁ m) plus) ∧
      MemLp (S.bandLower m (b₁ m) plus) 2 MFT := by
  obtain ⟨⟨A, hA, hdA⟩, hamp⟩ := S.exists_coefficient_amplitude_bounds hK hb hbE hM hκ hbj
    hell hB hBE hM₁ hBj
  have hres := (S.tendsto_residual.comp S.strictMono.tendsto_atTop).eventually
    (gt_mem_nhds (zero_lt_one (α := ℝ)))
  filter_upwards [S.eventually_small, hres] with m hk hr
  let l := S.σ m
  have hv := S.v_isAdjointTest l
  have hD : 0 ≤ D := by
    obtain ⟨h, h₀, -⟩ := hrate 0 0
    exact h₀ ▸ nonneg_of_le_bracket (h.norm_le 0 0) (norm_nonneg _)
  obtain ⟨C, hC⟩ := exists_graph_join_normalized_mixed_lower_budget (fun _ ↦ S.metric l)
    (fun _ ↦ S.drift l) hK (fun _ ↦ hb m) (fun _ ↦ hB m) (fun _ ↦ hbE m) (fun _ ↦ F (S.h l)) hδ
    (fun _ ↦ hF _ (S.mem l).1) (fun _ ↦ S.k l) (fun _ ↦ S.cStar) (fun _ ↦ S.k_pos l)
    (fun _ ↦ ⟨hc₀.trans S.cStar_mem.1, S.cStar_mem.2⟩)
    (fun _ i p ↦ by simp only [drift, ContinuousLinearEquiv.symm_apply_apply])
    (fun _ i j p ↦ S.metric_levelPhysicalCoordinates l i j p) (fun _ ↦ S.v l) (fun _ ↦ hv.1)
    (fun _ ↦ hv.2.1) (fun _ ↦ (S.mem l).2.2.2) (fun _ ↦ hr.le) (fun _ ↦ hV m) (fun _ ↦ hW m)
    (fun _ ↦ b₁ m) (fun _ ↦ hb₁ m)
    (fun _ p hp ↦ (carrierScale_mem_Icc (S.k_pos l).le hδ.le (hv.2.2 p hp).1.le).2.trans hk.le)
    ⟨M, hM.le, fun _ t i j r hr y ↦ hbj m t i j r (hr.trans (by norm_num)) y⟩
    ⟨A, hA, fun _ t ↦ hdA m t⟩
    ⟨D, hD, fun _ t ↦ by
      obtain ⟨h, h₀, h₁, -⟩ := hrate m t
      exact ⟨h, h₀.le, h₁.le⟩⟩
    (fun inv ↦ by
      obtain ⟨D, hD, h⟩ := hamp inv
      exact ⟨D, hD, fun _ t ↦ h m t⟩)
  exact fun plus ↦ ⟨(hC plus 0).1, (hC plus 0).2.1⟩

omit hδ in
/-- The forcing of the failure sequence minus its cutoff terms tends to zero in `L²`. -/
private theorem tendsZero_bandForcing :
    TendsZeroL2 (fun m ↦ (S.bandForcing m (b₁ m)).1 - (S.bandCutoffForcing m (b₁ m)).1) ∧
      TendsZeroL2 (fun m ↦ (S.bandForcing m (b₁ m)).2 - (S.bandCutoffForcing m (b₁ m)).2) := by
  obtain ⟨⟨A, hA, hdA⟩, hamp⟩ := S.exists_coefficient_amplitude_bounds hK hb hbE hM hκ hbj
    hell hB hBE hM₁ hBj
  have hD : 0 ≤ D := by
    obtain ⟨h, h₀, -⟩ := hrate 0 0
    exact h₀ ▸ nonneg_of_le_bracket (h.norm_le 0 0) (norm_nonneg _)
  have hK₀ := (hF _ (S.mem 0).1).nonneg
  refine tendsZero_forcing_sub_cutoff (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m))
    (fun m ↦ S.v (S.σ m)) hK hb hB hbE (fun m ↦ (S.v_isAdjointTest _).1)
    (fun m ↦ (S.v_isAdjointTest _).2.1) (fun m ↦ S.rapidPotential (S.σ m))
    (fun m ↦ S.slowPotential (S.σ m)) hV hW (fun m ↦ S.k (S.σ m)) (fun _ ↦ S.cStar)
    (fun m ↦ S.k_pos _) δ b₁ hb₁ (P := max K₀ c₁) hM.le hA hD (hK₀.trans (le_max_left _ _))
    (fun m t i j r hr y ↦ hbj m t i j r (hr.trans (by norm_num)) y) hdA
    (fun m t ↦ by
      obtain ⟨h, h₀, h₁, -⟩ := hrate m t
      exact ⟨h, h₀.le, h₁.le⟩) hamp
    (fun m t ↦ ((hF _ (S.mem _).1).rapid_bound _).trans (le_max_left _ _))
    (fun m p ↦ ((hF _ (S.mem _).1).slow_bound _ (S.k_pos _) 0 p).trans (le_max_left _ _))
    (fun m ↦ by
      rw [abs_of_nonneg (hc₀.trans S.cStar_mem.1)]
      exact S.cStar_mem.2.trans (le_max_right _ _))
    (S.tendsto_l2.comp S.strictMono.tendsto_atTop)
    ((S.tendsto_residual.comp S.strictMono.tendsto_atTop).congr fun m ↦ ?_)
  exact congrArg scalarL2Norm (S.shifted_operator_eq (S.σ m)).symm

include hQ hQc hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep

/-- Section 8.9, (8.14): in the pairing of the actual band test with the forcing only the cutoff
terms remain; the Weyl remainders, the slow potential and the residual tend to zero.
-/
theorem tendsto_bandForcingRow_sub_cutoff (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    Tendsto (fun m ↦
      S.bandForcingRow m (b₁ m) (S.bandAmplitude hn hα j₀ w Q m (χ m)) -
        S.bandCutoffRow m (b₁ m) (S.bandAmplitude hn hα j₀ w Q m (χ m))) atTop (𝓝 0) := by
  obtain ⟨h₁, h₂⟩ := S.tendsZero_bandForcing hK hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁
  have hL := S.eventually_bandLower_memLp hK hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁
  obtain ⟨K', hK', hKK, hQK, y₀, hy₀⟩ := exists_band_exterior Q hK hQc
  obtain ⟨C, hC, hj⟩ := S.exists_cutBandTest_jets hn hα j₀ w Q hδ hb hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  have hs := S.cutBandTest_smooth hn hα j₀ w Q hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap
  have hbE' : ∀ m i j p, p.2 ∉ K' → S.metric (S.σ m) i j p = if i = j then 1 else 0 :=
    fun m i j p hp ↦ hbE m i j p fun h ↦ hp (hKK h)
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK' hy₀ hδ hc₀ hF hb hbE' hM hκ hbj hell plus
  obtain ⟨Mq, hMq⟩ := hQc.exists_bound_of_continuous hQ.continuous
  have hMq₀ : 0 ≤ Mq := (norm_nonneg _).trans (hMq 0)
  let f := S.cutBandTest hn hα j₀ w Q χ
  have hfA (m : ℕ) (p : PT) : |f m p| ≤ Mq := by
    by_cases hk : S.k (S.σ m) < 1
    · have he : f m p = χ m p.1 * S.bandTest hn hα j₀ w Q m p.1 p.2.1 p.2.2 := ite_eq_left hk
      rw [he, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ m p.1)).trans
        (S.abs_bandTest_le hn hα j₀ w Q m hMq₀ (fun p ↦ (Real.norm_eq_abs _).symm.trans_le (hMq p))
          (fun j ↦ (mul_pos hc (Real.exp_pos _)).trans_le (hw j)) horder p.1 p.2.1 p.2.2)
    · have he : f m p = 0 := ite_eq_right hk
      rw [he, abs_zero]
      exact hMq₀
  let sgn (plus : Bool) (E : (FT → ℂ) × (FT → ℂ)) (p : FT) : ℂ :=
    (if plus then highSignPlus else highSignMinus) (E.1 p) (E.2 p)
  let Df (plus : Bool) (m : ℕ) : FT → ℂ :=
    sgn plus (S.bandForcing m (b₁ m)) - sgn plus (S.bandCutoffForcing m (b₁ m))
  have hDf (plus : Bool) : TendsZeroL2 (Df plus) := by
    cases plus
    · refine ((h₁.add (h₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).congr fun m p ↦ ?_
      simp only [Df, sgn, Bool.false_eq_true, ite_false, highSignMinus, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    · refine ((h₁.sub (h₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).congr fun m p ↦ ?_
      simp only [Df, sgn, ite_true, highSignPlus, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have hpair (plus : Bool) := tendsto_symbol_pairing_of_tendsto_zero hK' hy₀ (fun m ↦ (hs m).1)
    (fun m ↦ (hs m).2)
    (fun m t y ξ hy ↦ S.cutBandTest_eq_zero hn hα j₀ w Q m t y ξ fun h ↦ hy (hQK h))
    (by norm_num : (0 : ℝ) ≤ 1 / 50) hC hj (hmode plus).1 (hmode plus).2 (by norm_num) hfA
    (fun m ↦ ((hDf plus).1 m).1) (fun m ↦ ((hDf plus).1 m).2) (hDf plus).2
  have hlim := ((hpair true).sub (hpair false)).const_mul 2
  rw [sub_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [S.eventually_small, hL] with m hk hL
  have he : f m = S.bandRealTest hn hα j₀ w Q m (χ m) := funext fun p ↦ ite_eq_left hk
  let q : Slice := symbolAmplitude (fun p ↦ (f m p : ℂ))
  have hq : q = S.bandAmplitude hn hα j₀ w Q m (χ m) := by
    change symbolAmplitude (fun p ↦ (f m p : ℂ)) = _
    rw [he]
    rfl
  have hZm (plus : Bool) := (hmode plus).1 m
  have hZ₂ (plus : Bool) := (hmode plus).2.1 m
  let A := graphJoinPhysicalApplyRow
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)))
      (S.bandMode m true + S.bandMode m false)
  have hAm : Measurable A ∧ MemLp A 2 MFT := by
    choose hP hPD using hrate
    have hD : 0 ≤ D := (nonneg_of_le_bracket ((hP m 0).norm_le 0 0) (norm_nonneg _)).trans_eq
      (hPD m 0).1
    obtain ⟨_, -, h⟩ := uniform_mixed_weyl (j := 0) (A := D)
      (u := fun _ : ℕ ↦ S.bandMode m true + S.bandMode m false)
      (q := fun _ ↦ graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)))
      (fun _ ↦ measurable_graph_join_material_rate_amplitude _ _ (hb m) (hB m)) hD
      (fun _ t z ξ ↦ by
        have h := (hP m t).norm_le z ξ
        rwa [(hPD m t).1] at h)
      (by simpa only [abs_zero, Real.rpow_zero] using (integrable_const (1 : ℝ) (μ := νs)))
      (fun _ ↦ (hZm true).add (hZm false))
      (by
        simp only [spatialFourierWeight_zero]
        exact ⟨_, lpNorm_nonneg, fun _ ↦ ⟨(hZm true).add (hZm false), (hZ₂ true).add (hZ₂ false),
          le_rfl⟩⟩)
    exact ⟨(h 0).1, (h 0).2.1⟩
  have hE (plus : Bool) : Measurable (sgn plus (S.bandForcing m (b₁ m))) ∧
      MemLp (sgn plus (S.bandForcing m (b₁ m))) 2 MFT := by
    have h := mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
      (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) plus
    have h' : sgn plus (S.bandForcing m (b₁ m)) = S.bandLower m (b₁ m) plus -
        ((1 / 2 : ℂ) • A + (-(S.cStar : ℂ)) • (S.bandMode m plus - S.bandMode m (!plus))) :=
      eq_sub_of_add_eq' h.symm
    rw [h']
    exact ⟨(hL plus).1.sub ((hAm.1.const_smul _).add (((hZm _).sub (hZm _)).const_smul _)),
      (hL plus).2.sub ((hAm.2.const_smul _).add (((hZ₂ _).sub (hZ₂ _)).const_smul _))⟩
  have hC' (plus : Bool) : Measurable (sgn plus (S.bandCutoffForcing m (b₁ m))) ∧
      MemLp (sgn plus (S.bandCutoffForcing m (b₁ m))) 2 MFT := by
    have h : sgn plus (S.bandCutoffForcing m (b₁ m)) =
        sgn plus (S.bandForcing m (b₁ m)) - Df plus m := (sub_sub_cancel _ _).symm
    rw [h]
    exact ⟨(hE plus).1.sub ((hDf plus).1 m).1, (hE plus).2.sub ((hDf plus).1 m).2⟩
  have hsub (plus : Bool) : graphJoinMidpointPairing νs q (Df plus m) (S.bandMode m plus) =
      graphJoinMidpointPairing νs q (sgn plus (S.bandForcing m (b₁ m))) (S.bandMode m plus) -
        graphJoinMidpointPairing νs q (sgn plus (S.bandCutoffForcing m (b₁ m)))
          (S.bandMode m plus) :=
    graph_join_midpoint_pairing_sub_left
      ((compact_symbol_apply_memLp (hs m).1 (hs m).2 (hZm plus) (hZ₂ plus)).2.2 _ (hE plus).1
        (hE plus).2).2
      ((compact_symbol_apply_memLp (hs m).1 (hs m).2 (hZm plus) (hZ₂ plus)).2.2 _ (hC' plus).1
        (hC' plus).2).2
  rw [← hq]
  change 2 * ((graphJoinMidpointPairing νs q (Df true m) (S.bandMode m true)).re -
    (graphJoinMidpointPairing νs q (Df false m) (S.bandMode m false)).re) = _
  rw [hsub, hsub, Complex.sub_re, Complex.sub_re]
  change _ = 2 * ((graphJoinMidpointPairing νs q (sgn true (S.bandForcing m (b₁ m)))
      (S.bandMode m true)).re - (graphJoinMidpointPairing νs q (sgn false (S.bandForcing m (b₁ m)))
      (S.bandMode m false)).re) -
    2 * ((graphJoinMidpointPairing νs q (sgn true (S.bandCutoffForcing m (b₁ m)))
      (S.bandMode m true)).re -
      (graphJoinMidpointPairing νs q (sgn false (S.bandCutoffForcing m (b₁ m)))
      (S.bandMode m false)).re)
  ring

/-- Section 8.9, (8.14): the remainder of the actual band balance tends to zero exactly when the
pairing of the band test with the cutoff terms does. It is assumed (`hslab`) that the pairing of the
slab-derivative amplitude is zero for every `m`. -/
theorem tendsto_bandRemainderRow_iff_cutoff (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hslab : ∀ m, S.bandPair m (S.bandSlabAmplitude hn hα j₀ w Q m (χ m)) = 0) :
    Tendsto (fun m ↦ S.bandRemainderRow hn hα j₀ w Q m (χ m) (b₁ m)) atTop (𝓝 0) ↔
      Tendsto (fun m ↦ S.bandCutoffRow m (b₁ m) (S.bandAmplitude hn hα j₀ w Q m (χ m)))
        atTop (𝓝 0) := by
  have h₁ := S.tendsto_bandForcingRow_sub_cutoff hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ
    hQc hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hM₁ hBj hrate hV hW b₁ hb₁ horder
  rw [S.tendsto_bandRemainderRow_iff_forcing hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc
    hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hM₁ hBj hsym hslab hrate b₁
    (S.eventually_bandLower_memLp hK hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate hV hW b₁
      hb₁)]
  constructor <;> intro h
  · have h' := h.sub h₁
    rw [sub_zero] at h'
    exact h'.congr fun m ↦ by ring
  · have h' := h₁.add h
    rw [add_zero] at h'
    exact h'.congr fun m ↦ by ring

end GraphJoinFailureSequence
end NLW
