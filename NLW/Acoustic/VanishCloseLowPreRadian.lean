module

public import NLW.Acoustic.VanishCloseLowPreLocal
public import NLW.Scalar.LowSignedFrequencyEscape
public import NLW.Scalar.LowSignedResidual

import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.WeylBound
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.PositiveDisplacementLocalization
import NLW.Scalar.WeylCompactLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low signed fields in the ordinary Fourier variable

(8.17) and Lemma 8.11. The signed fields are quantized in the angular frequency, and the low
measures use the ordinary Fourier variable. The dilation by `2π` is unitary with its Jacobian. It
preserves the escape from bounded frequencies and it turns a spatial cutoff in one variable into the
same cutoff in the other one.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology FourierTransform SchwartzMap

namespace NLW

local notation "J" => japaneseBracket
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "CT" => ScalarCoordinates 3
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

/-- A field of the angular frequency in the ordinary Fourier variable, with the unitary Jacobian. -/
@[expose] def vanishCloseLowTwoPi (y : ℝ × Space → ℂ) (x : ℝ × Space) : ℂ :=
  c₃⁻¹ • y (x.1, adjointAngularFrequency x.2)

private theorem lowPre_jacobian_pos : 0 < c₃ :=
  Real.sqrt_pos.2 (inv_pos.mpr (pow_pos Real.two_pi_pos _))

/-- The unitary angular profile becomes the ordinary Fourier transform. -/
theorem vanishCloseLowTwoPi_profile (u : CT → ℂ) :
    vanishCloseLowTwoPi (physicalCarrierAngularProfile u) = scalarSpatialFourier u := by
  funext x
  change c₃⁻¹ • (c₃ • scalarSpatialFourier u (adjointAngularCoordinates.symm
    (adjointAngularCoordinates x))) = _
  rw [MeasurableEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ lowPre_jacobian_pos.ne',
    one_smul]

/-- The dilation of the frequency preserves measurability. -/
theorem measurable_vanishCloseLowTwoPi {y : ℝ × Space → ℂ} (hy : Measurable y) :
    Measurable (vanishCloseLowTwoPi y) :=
  (hy.comp (measurable_fst.prodMk
    (adjointAngularFrequency.measurable.comp measurable_snd))).const_smul c₃⁻¹

/-- The dilation of the frequency is unitary. -/
theorem memLp_vanishCloseLowTwoPi {y : ℝ × Space → ℂ} (hy : MemLp y 2 MST) :
    MemLp (vanishCloseLowTwoPi y) 2 MST ∧
      lpNorm (vanishCloseLowTwoPi y) 2 MST = lpNorm y 2 MST := by
  rw [← Measure.volume_eq_prod] at hy ⊢
  have he : vanishCloseLowTwoPi y = c₃⁻¹ • (y ∘ adjointAngularCoordinates) := rfl
  refine ⟨he ▸ ((memLp_adjointAngularCoordinates_comp_iff y 2).2
    (memLp_adjointAngularMeasure_iff.2 hy)).const_smul _, ?_⟩
  rw [he, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 lowPre_jacobian_pos.le),
    lpNorm_adjointAngularCoordinates_comp, lpNorm_adjointAngularMeasure, ← mul_assoc,
    inv_mul_cancel₀ lowPre_jacobian_pos.ne', one_mul]

private theorem lowPre_one_le_two_pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]

private theorem lowPre_bracket_dilation (x : Space) :
    J (adjointAngularFrequency x) ≤ (2 * Real.pi) * J x := by
  have h := lowPre_one_le_two_pi
  rw [adjointAngularFrequency_apply, japaneseBracket, japaneseBracket, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow (2 * Real.pi) ‖x‖, mul_pow (2 * Real.pi) (Real.sqrt _), Real.sq_sqrt (by positivity)]
  nlinarith [one_le_pow₀ (n := 2) h, sq_nonneg ‖x‖]

/-- Escape from bounded frequencies does not depend on the convention for the frequency. -/
theorem free_of_bounded_frequencies_vanishCloseLowTwoPi {y : ℕ → ℝ × Space → ℂ}
    (hy : free_of_bounded_frequencies MST y) :
    free_of_bounded_frequencies MST (fun n ↦ vanishCloseLowTwoPi (y n)) := by
  obtain ⟨B, hB⟩ := hy.2.1
  refine ⟨fun n ↦ (memLp_vanishCloseLowTwoPi (hy.1 n)).1,
    ⟨B, fun n ↦ (memLp_vanishCloseLowTwoPi (hy.1 n)).2.trans_le (hB n)⟩, fun R ↦ ?_⟩
  let E (R : ℝ) : Set (ℝ × Space) := {x | J x.2 ≤ R}
  have hE (R : ℝ) : MeasurableSet (E R) := measurableSet_le
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) (hy.2.2 (2 * Real.pi * R))
  have h := memLp_vanishCloseLowTwoPi ((hy.1 n).indicator (hE (2 * Real.pi * R)).nullMeasurableSet)
  rw [← h.2, ← lpNorm_norm h.1.aestronglyMeasurable]
  refine lpNorm_mono_real h.1.norm fun x ↦ ?_
  by_cases hx : J x.2 ≤ R
  · have hx' : (x.1, adjointAngularFrequency x.2) ∈ E (2 * Real.pi * R) :=
      (lowPre_bracket_dilation x.2).trans (mul_le_mul_of_nonneg_left hx Real.two_pi_pos.le)
    rw [indicator_of_mem (show x ∈ {p : ℝ × Space | J p.2 ≤ R} from hx)]
    change ‖c₃⁻¹ • y n (x.1, adjointAngularFrequency x.2)‖ ≤
      ‖c₃⁻¹ • (E (2 * Real.pi * R)).indicator (y n) (x.1, adjointAngularFrequency x.2)‖
    rw [indicator_of_mem hx']
  · rw [indicator_of_notMem (show x ∉ {p : ℝ × Space | J p.2 ≤ R} from hx), norm_zero]
    exact norm_nonneg _

/-- The Fourier density of a spatial cutoff in the angular frequency. -/
@[expose] def lowPreRadianCut (κ : 𝓢(Space, ℂ)) (s : Space) : ℂ :=
  ((2 * Real.pi) ^ 3)⁻¹ • 𝓕 (κ : Space → ℂ) ((2 * Real.pi)⁻¹ • s)

private theorem lowPre_continuous_fourier (κ : 𝓢(Space, ℂ)) : Continuous (𝓕 (κ : Space → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 κ).continuous

/-- The Fourier density of a spatial cutoff is measurable. -/
theorem measurable_lowPreRadianCut (κ : 𝓢(Space, ℂ)) : Measurable (lowPreRadianCut κ) := by
  have h : Continuous fun s : Space ↦ 𝓕 (κ : Space → ℂ) ((2 * Real.pi)⁻¹ • s) :=
    (lowPre_continuous_fourier κ).comp (continuous_const_smul _)
  exact (h.const_smul (((2 * Real.pi) ^ 3)⁻¹)).measurable

/-- The Fourier density of a spatial cutoff has a second moment. -/
theorem integrable_lowPreRadianCut (κ : 𝓢(Space, ℂ)) :
    Integrable fun s ↦ ‖lowPreRadianCut κ s‖ * J s ^ 2 := by
  have h₀ := (𝓕 κ).integrable_pow_mul volume 0
  have h₂ := (𝓕 κ).integrable_pow_mul volume 2
  have hg : Integrable fun z : Space ↦
      ((2 * Real.pi) ^ 3)⁻¹ * (‖(𝓕 κ) z‖ * (1 + ‖(2 * Real.pi) • z‖ ^ 2)) := by
    refine ((h₀.add (h₂.const_mul ((2 * Real.pi) ^ 2))).const_mul
      (((2 * Real.pi) ^ 3)⁻¹)).congr (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
    ring
  refine (hg.comp_smul (inv_ne_zero Real.two_pi_pos.ne')).congr (.of_forall fun s ↦ ?_)
  simp only [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul, lowPreRadianCut, norm_smul,
    japaneseBracket, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖s‖ ^ 2 by positivity),
    SchwartzMap.fourier_coe]
  rw [Real.norm_of_nonneg (by positivity)]
  ring

/-- A spatial cutoff acts in the same way in both frequency variables. -/
theorem lowPreCut_vanishCloseLowTwoPi (κ : 𝓢(Space, ℂ)) (y : ℝ × Space → ℂ) :
    lowPreCut (𝓕 (κ : Space → ℂ)) (vanishCloseLowTwoPi y) =
      vanishCloseLowTwoPi (lowPreCut (lowPreRadianCut κ) y) := by
  funext x
  let f (s : Space) : ℂ := 𝓕 (κ : Space → ℂ) ((2 * Real.pi)⁻¹ • s) *
    y (x.1, (2 * Real.pi) • x.2 - s)
  have hf := Measure.integral_comp_smul (volume : Measure Space) f (2 * Real.pi)
  have hd : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [hd, abs_of_pos (by positivity)] at hf
  simp only [lowPreCut, timeWeylShiftIntegral, weylShiftIntegral, vanishCloseLowTwoPi,
    lowPreRadianCut, adjointAngularFrequency_apply]
  have h₁ : (∫ z, 𝓕 (κ : Space → ℂ) z * c₃⁻¹ • y (x.1, (2 * Real.pi) • (x.2 - z))) =
      c₃⁻¹ • ∫ z, f ((2 * Real.pi) • z) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [f, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, smul_sub]
    rw [mul_smul_comm]
  have h₂ : (∫ s, (((2 * Real.pi) ^ 3)⁻¹ • 𝓕 (κ : Space → ℂ) ((2 * Real.pi)⁻¹ • s)) *
      y (x.1, (2 * Real.pi) • x.2 - s)) = ((2 * Real.pi) ^ 3)⁻¹ • ∫ s, f s := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [f, smul_mul_assoc]
  rw [h₁, h₂, hf]

/-- The Fourier transform of a compact test is reproduced by a cutoff which is one on its
support. -/
theorem lowPreCut_scalarSpatialFourier {κ : 𝓢(Space, ℂ)} {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hκ : ∀ x, u x ≠ 0 → κ (WithLp.toLp 2 x.2) = 1) :
    lowPreCut (𝓕 (κ : Space → ℂ)) (scalarSpatialFourier u) = scalarSpatialFourier u := by
  funext x
  let w : 𝓢(Space, ℂ) := (hasCompactSupport_scalarSlice u hc x.1).toSchwartzMap
    (hu.comp (contDiff_scalarSliceMap x.1))
  have hw : (w : Space → ℂ) = u ∘ scalarSliceMap x.1 := rfl
  have h := weylFourierOp_fourier_spatial_cutoff κ w x.2
  have he : (fun y ↦ κ y * w y) = w := by
    funext y
    rw [hw]
    by_cases hy : u (scalarSliceMap x.1 y) = 0
    · rw [Function.comp_apply, hy, mul_zero]
    · have := hκ _ hy
      change κ y = 1 at this
      rw [this, one_mul]
  rw [he, hw] at h
  exact h

/-- The angular profile of a compact test is reproduced by the same cutoff. -/
theorem lowPreCut_physicalCarrierAngularProfile {κ : 𝓢(Space, ℂ)} {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hκ : ∀ x, u x ≠ 0 → κ (WithLp.toLp 2 x.2) = 1) :
    lowPreCut (lowPreRadianCut κ) (physicalCarrierAngularProfile u) =
      physicalCarrierAngularProfile u := by
  have h := lowPreCut_scalarSpatialFourier hu hc hκ
  rw [← vanishCloseLowTwoPi_profile, lowPreCut_vanishCloseLowTwoPi] at h
  funext x
  obtain ⟨z, rfl⟩ := adjointAngularCoordinates.surjective x
  exact smul_right_injective ℂ (inv_ne_zero lowPre_jacobian_pos.ne') (congrFun h z)

/-- (8.17): localization of the signed fields of compact tests in the ordinary Fourier variable. The
displacement amplitude tends to zero without its projection, and the velocity amplitude tends to
zero in the norm of order minus one. -/
theorem tendsto_lowPre_physical_localization {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) {χ χ₀ : ℝ → ℝ} {L : ℝ} (hχ : Differentiable ℝ χ₀) (hχb : ∀ a, |χ₀ a| ≤ 1)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ₀ a * a| ≤ L)
    {θ H : ℕ → ℝ → ℝ} {b : ℕ → Fin 3 → CT → ℝ} {c δ : ℝ} {w : ℕ → CT → ℂ}
    {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ n, Measurable (H n)) :
    let u := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) (b n) c δ (w n) x).1
    let v := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) (b n) c δ (w n) x).2
    let q := fun n (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext n x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam n x.1 y ξ - ext n x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun n i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hP hg χ (θ n x.1) (H n x.1)
        (lam n x.1) (ext n x.1) i j x.2.1 x.2.2
    (∀ n, ContDiff ℝ ∞ (u n)) → (∀ n, HasCompactSupport (u n)) →
    (∀ n, ContDiff ℝ ∞ (v n)) → (∀ n, HasCompactSupport (v n)) →
    (∀ n, Measurable (q n)) → (∀ n i j, Measurable (Q n i j)) →
    (∀ n t, ∃ h : WeylAmplitudeBounds (fun z x ↦ q n (t, z, x)) 1, h.C₀ ≤ M ∧ h.C₁ ≤ M) →
    (∀ n i j t, ∃ h : WeylAmplitudeBounds (fun z x ↦ Q n i j (t, z, x)) 0,
      h.C₀ ≤ M ∧ h.C₁ ≤ M) →
    Tendsto (fun n ↦ lpNorm (scalarSpatialFourier (u n)) 2 MST) atTop (𝓝 0) →
    Tendsto (fun n ↦ lpNorm (spatialFourierWeight (-1) (physicalCarrierAngularProfile (v n))) 2 MST)
      atTop (𝓝 0) →
    ∀ (κ : 𝓢(Space, ℂ)), (∀ n x, u n x ≠ 0 → κ (WithLp.toLp 2 x.2) = 1) →
      (∀ n x, v n x ≠ 0 → κ (WithLp.toLp 2 x.2) = 1) → ∀ i,
      let Y := fun n ↦ vanishCloseLowTwoPi fun x ↦
        lowSignedWeylPhysicalField p hP hg χ χ₀ (θ n) (H n) (b n) c δ (w n) (lam n) (ext n) i x.1 x.2
      (∀ n, MemLp (Y n) 2 MST) →
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun x : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) x.2.1) (Y n) - Y n) 2 MST) atTop (𝓝 0) := by
  intro u v q Q hu huc hv hvc hqm hQm hq hQ hu₀ hv₀ κ hκu hκv i Y hY
  have hm {f : CT → ℂ} (hf : Continuous f) : Measurable (physicalCarrierAngularProfile f) :=
    ((measurable_scalarSpatialFourier hf).comp adjointAngularCoordinates.symm.measurable).const_smul _
  have h₀ (f : CT → ℂ) := physicalCarrierAngularProfile_weight f fun _ _ ↦ 1
  simp only [one_smul] at h₀
  have h₂ {f : CT → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      MemLp (physicalCarrierAngularProfile f) 2 MST := by
    rw [← Measure.volume_eq_prod]
    exact (h₀ f).1.2 (memLp_scalarSpatialFourier_test hf hc)
  have h₁ {f : CT → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      MemLp (spatialFourierWeight 1 (physicalCarrierAngularProfile f)) 2 MST := by
    rw [← Measure.volume_eq_prod]
    have h := (physicalCarrierAngularProfile_weight f fun _ ξ ↦ J ξ).1.2
      (by simpa only [japaneseBracket_adjointAngularFrequency] using
        (scalarBracketFrequency_plancherel hf hc).1)
    have he : spatialFourierWeight 1 (physicalCarrierAngularProfile f) =
        fun x : ℝ × Space ↦ J x.2 • physicalCarrierAngularProfile f x := by
      funext x
      rw [spatialFourierWeight, Real.rpow_one]
    rwa [he]
  have hν : Integrable (fun z ↦ J z ^ 2) highSignedShiftMeasure := by
    refine integrable_highSignedShiftMeasure_bracket_pow_seven.mono'
      (lipschitzWith_japaneseBracket.continuous.measurable.pow_const _).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_right₀ (one_le_japaneseBracket z) (by norm_num)
  have hloc := tendsto_lowPre_nested_localization (Q := fun n j ↦ Q n i j) (q := q)
    (u := fun n ↦ physicalCarrierAngularProfile (u n))
    (v := fun n ↦ physicalCarrierAngularProfile (v n)) hν (measurable_lowPreRadianCut κ)
    (integrable_lowPreRadianCut κ) hχ hχb hL hlog hH hM hqm (fun n j ↦ hQm n i j) hq
    (fun n j t ↦ hQ n i j t) (fun n ↦ hm (hu n).continuous) (fun n ↦ hm (hv n).continuous)
    (fun n ↦ h₂ (hu n) (huc n)) (fun n ↦ h₂ (hv n) (hvc n)) (fun n ↦ h₁ (hu n) (huc n))
    (by
      rw [← Measure.volume_eq_prod] at hu₀ ⊢
      simpa only [(h₀ _).2] using hu₀) hv₀
    (fun n ↦ lowPreCut_physicalCarrierAngularProfile (hu n) (huc n) (hκu n))
    (fun n ↦ lowPreCut_physicalCarrierAngularProfile (hv n) (hvc n) (hκv n))
  dsimp only at hloc
  refine hloc.congr fun n ↦ ?_
  let y : ℝ × Space → ℂ := fun x ↦
    lowSignedWeylPhysicalField p hP hg χ χ₀ (θ n) (H n) (b n) c δ (w n) (lam n) (ext n) i x.1 x.2
  have hyY : timeWeylShiftIntegral highSignedShiftMeasure (Q n i 0)
      (timeWeylShiftIntegral highSignedShiftMeasure (q n) (fun x ↦
        (carrierP χ₀ (H n x.1) x.2 : ℂ) * physicalCarrierAngularProfile (u n) x)) +
      timeWeylShiftIntegral highSignedShiftMeasure (Q n i 1) (fun x ↦
        (carrierP χ₀ (H n x.1) x.2 : ℂ) * physicalCarrierAngularProfile (v n) x) = y := by
    funext x
    simp only [y, lowSignedWeylPhysicalField, lowSignedWeylField, lowWeylTransform,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.real_smul]
    rfl
  rw [hyY]
  have hyL : MemLp y 2 MST := by
    have h := hY n
    rw [← Measure.volume_eq_prod] at h ⊢
    have he : vanishCloseLowTwoPi y = c₃⁻¹ • (y ∘ adjointAngularCoordinates) := rfl
    have h' : MemLp (y ∘ adjointAngularCoordinates) 2 volume := by
      have := (show MemLp (vanishCloseLowTwoPi y) 2 volume from h).const_smul c₃
      rwa [he, smul_smul, mul_inv_cancel₀ lowPre_jacobian_pos.ne', one_smul] at this
    exact memLp_adjointAngularMeasure_iff.1 ((memLp_adjointAngularCoordinates_comp_iff y 2).1 h')
  have hym : Measurable y := by
    rw [← hyY]
    have hP' : Measurable fun x : ℝ × Space ↦ (carrierP χ₀ (H n x.1) x.2 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (hχ.continuous.measurable.comp
        (((hH n).comp measurable_fst).mul
          (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)))
    exact (measurable_timeWeylShiftIntegral (hQm n i 0) (measurable_timeWeylShiftIntegral (hqm n)
      (hP'.mul (hm (hu n).continuous)))).add
        (measurable_timeWeylShiftIntegral (hQm n i 1) (hP'.mul (hm (hv n).continuous)))
  have hCy : MemLp (lowPreCut (lowPreRadianCut κ) y) 2 MST := by
    refine (memLp_timeWeyl_zero (ν := volume)
      ((measurable_lowPreRadianCut κ).comp measurable_snd.fst) hym hyL (W := fun s ↦
        ‖lowPreRadianCut κ s‖) ?_ (fun _ ↦ norm_nonneg _) (fun _ _ _ ↦ le_rfl)).1
    refine (integrable_lowPreRadianCut κ).mono'
      (measurable_lowPreRadianCut κ).norm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket s))
  rw [← (memLp_vanishCloseLowTwoPi (hCy.sub hyL)).2]
  refine congrArg (lpNorm · 2 MST) ?_
  change _ = lowPreCut (𝓕 (κ : Space → ℂ)) (vanishCloseLowTwoPi y) - vanishCloseLowTwoPi y
  rw [lowPreCut_vanishCloseLowTwoPi]
  funext x
  simp only [vanishCloseLowTwoPi, Pi.sub_apply, smul_sub]

end NLW
