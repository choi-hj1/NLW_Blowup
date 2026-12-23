module

public import NLW.Acoustic.LogFaceRescaledMeasure
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

/-! # Exclusion of finite magnitudes on the logarithmic face

Steps 1 and 3 of the proof of Proposition 8.1, at finite `k` and at bounded finite `k̂`. On the part
of the limiting measure where the magnitude coordinate `k` is finite and bounded below, the
transport identity has action rate `(2c + 𝔢) v`, whose sign is not controlled. Weighting the measure
by `1 / k` turns the radial term `k (δ + 𝔢) v` into a change of action rate, which becomes `(2c - δ)
v`, as in (7.27). Class growth of `∫ v` along admissible rays then gives positive action growth, and
the ray exclusion forces the weighted measure, hence the measure, to vanish.

* `integral_div_magnitude_transport_of_ae`: the `1 / k` transport, with the magnitude
  rate only required almost everywhere.
* `finiteMagnitude_measure_eq_zero`: the exclusion at finite magnitude.

Not proved here: the passage from the graph-join failure sequence to the limiting
measure in ray coordinates with its transport identity (`hweak`), and the
resulting convergence of the remainder on packets with `H |ξ|` bounded.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace NLW

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The `1 / k` weighting of the transport identity (7.6), which is tested with `f / k`, with the
magnitude rate `Z k = k (δ + 𝔢) v` required only almost everywhere. Its use for class
(i) corresponds to (7.27). -/
theorem integral_div_magnitude_transport_of_ae {μ : Measure E} {Z : E → E}
    {v e k : E → ℝ} {δ c : ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ x, 0 < k x)
    (hrate : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) = k x * ((δ + e x) * v x))
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (Z x) + (2 * c + e x) * v x * f x ∂μ = 0)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∫ x, (fderiv ℝ f x (Z x) + (2 * c - δ) * v x * f x) / k x ∂μ = 0 := by
  let g := fun x ↦ f x / k x
  have hg : ContDiff ℝ ∞ g := hf.div hk fun x ↦ (hk0 x).ne'
  have hfg : f = fun x ↦ g x * k x := funext fun x ↦ (div_mul_cancel₀ _ (hk0 x).ne').symm
  rw [← hweak g hg]
  refine integral_congr_ae ?_
  filter_upwards [hrate] with x hx
  have hd : HasFDerivAt (fun x ↦ g x * k x) (g x • fderiv ℝ k x + k x • fderiv ℝ g x) x :=
    ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt).mul
      ((hk.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have hkx := (hk0 x).ne'
  have hf' : fderiv ℝ f x (Z x) =
      g x * (k x * ((δ + e x) * v x)) + k x * fderiv ℝ g x (Z x) := by
    rw [hfg, hd.fderiv]
    change g x * fderiv ℝ k x (Z x) + k x * fderiv ℝ g x (Z x) = _
    rw [hx]
  have hfx : f x = g x * k x := (div_mul_cancel₀ _ hkx).symm
  rw [hf', hfx, div_eq_iff hkx]
  ring

end Weight

/-- A smooth function bounded below by `m / 2` that is the identity above `m`. -/
private theorem exists_smooth_magnitude {m : ℝ} (hm : 0 < m) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, m / 2 ≤ ρ s) ∧ ∀ s, m < s → ρ s = s := by
  refine ⟨fun s ↦ m / 2 + Real.smoothTransition (2 * s / m - 1) * (s - m / 2), ?_, ?_, ?_⟩
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const m).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))
  · intro s
    dsimp only
    rcases le_or_gt (m / 2) s with h | h
    · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
    · have h0 : 2 * s / m - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hm]
        linarith
      rw [Real.smoothTransition.zero_of_nonpos h0, zero_mul, add_zero]
  · intro s hs
    dsimp only
    have h1 : 1 ≤ 2 * s / m - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hm]
      linarith
    rw [Real.smoothTransition.one_of_one_le h1]
    ring

private theorem abs_integral_div_le {v : ℝ → ℝ} {C : ℝ} (hv : ∀ᵐ t ∂volume, |v t| ≤ C)
    {b T : ℝ} (hT : 0 < T) (hb : |b| = T) : |(∫ t in 0..b, v t) / T| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := b) (C := C)
    (f := v) (hv.mono fun t ht _ ↦ by simpa only [Real.norm_eq_abs] using ht)
  rw [Real.norm_eq_abs, sub_zero, hb] at h
  rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
  exact h

private theorem limsup_mul_pos_of_liminf_pos_of_bound {g : ℝ → ℝ} {κ C : ℝ} (hκ : 0 < κ)
    (hb : ∀ T > 0, |g T| ≤ C) (h : 0 < liminf g atTop) :
    0 < limsup (fun T ↦ κ * g T) atTop := by
  have hlow : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (a := -C)
      ((eventually_gt_atTop 0).mono fun T hT ↦ (abs_le.mp (hb T hT)).1)
  have hup : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ κ * g T) :=
    isBoundedUnder_of_eventually_le (a := κ * C)
      ((eventually_gt_atTop 0).mono fun T hT ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (hb T hT)).2 hκ.le)
  obtain ⟨ε, hε, hεl⟩ := exists_between h
  have hev := eventually_lt_of_lt_liminf hεl hlow
  have hle : κ * ε ≤ limsup (fun T ↦ κ * g T) atTop :=
    le_limsup_of_frequently_le
      (hev.mono fun T hT ↦ mul_le_mul_of_nonneg_left hT.le hκ.le).frequently hup
  exact (mul_pos hκ hε).trans_le hle

section Exclusion

variable {n : ℕ}

/-- The controlled field of the weighted measure `μ / k`: the same velocity as `A`,
with action rate `r w`. -/
@[expose] noncomputable def finiteMagnitudeField
    (A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)) (r : ℝ) (x : Fin n → ℝ) :
    ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ) :=
  (AffineMap.fst.comp (A x)).prod (r • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap

theorem finiteMagnitudeField_apply (A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ))
    (r : ℝ) (x : Fin n → ℝ) (w : ℝ) :
    finiteMagnitudeField A r x w = ((A x w).1, r * w) := rfl

/-- Exclusion of finite magnitudes (steps 1 and 3 of the proof of Proposition 8.1). Let `μ` be a
finite measure in ray coordinates carried by a compact set `K` on which the magnitude coordinate `x
i₀` is at least `k₀ > 0`, with a control of modulus at most `C`. Assume the transport identity for a
continuous affine controlled field whose magnitude component is `k (δ + 𝔢) v` on `K` and whose
action rate is `(2c + 𝔢) v`, with `2c - δ > 0`. If class (i) gives positive linear growth of `∫ w`
at one end of every admissible ray in `K`, then `μ = 0`. The proof weights `μ` by `1 / k`, which
changes the action rate to `(2c - δ) v`. -/
theorem finiteMagnitude_measure_eq_zero {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (i₀ : Fin n) {K : Set (Fin n → ℝ)} (hK : IsCompact K) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hKk : ∀ x ∈ K, k₀ ≤ x i₀)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A z.1 z.2))
    {e : (Fin n → ℝ) → ℝ} {δ c C : ℝ} (hcoeff : 0 < 2 * c - δ)
    (hrad : ∀ x ∈ K, ∀ w, (A x w).1 i₀ = x i₀ * ((δ + e x) * w))
    (hact : ∀ x w, (A x w).2 = (2 * c + e x) * w)
    {v : (Fin n → ℝ) → ℝ} (hv : AEMeasurable v μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ |v x| ≤ C)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (v x)).1 + (A x (v x)).2 * f x ∂μ = 0)
    (hclass : ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop) :
    μ = 0 := by
  obtain ⟨ρ, hρ, hρpos, hρeq⟩ := exists_smooth_magnitude (half_pos hk₀)
  let k : (Fin n → ℝ) → ℝ := fun x ↦ ρ (x i₀)
  have hk : ContDiff ℝ ∞ k := hρ.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i₀)
  have hq : 0 < k₀ / 2 / 2 := by positivity
  have hk0 (x : Fin n → ℝ) : 0 < k x := hq.trans_le (hρpos _)
  have hkK (x : Fin n → ℝ) (hx : x ∈ K) : k x = x i₀ := hρeq _ (by linarith [hKk x hx])
  have hdk (x : Fin n → ℝ) (hx : x ∈ K) :
      fderiv ℝ k x = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀ := by
    have hev : k =ᶠ[𝓝 x] fun y ↦ y i₀ := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply i₀)).mem_nhds
        (show k₀ / 2 < x i₀ by linarith [hKk x hx])] with y hy
      exact hρeq _ hy
    rw [hev.fderiv_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).fderiv
  have hrate : ∀ᵐ x ∂μ, fderiv ℝ k x (A x (v x)).1 = k x * ((δ + e x) * v x) := by
    filter_upwards [hsupp] with x hx
    rw [hdk x hx.1, ContinuousLinearMap.proj_apply, hrad x hx.1, hkK x hx.1]
  have htrans (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :=
    integral_div_magnitude_transport_of_ae (μ := μ) (Z := fun x ↦ (A x (v x)).1)
      (v := v) (e := e) (δ := δ) (c := c) hk hk0 hrate
      (fun f hf ↦ by simpa only [hact] using hweak f hf) hf
  let d : (Fin n → ℝ) → ℝ≥0 := fun x ↦ Real.toNNReal (k x)⁻¹
  have hd : Measurable d :=
    (hk.continuous.inv₀ fun x ↦ (hk0 x).ne').measurable.real_toNNReal
  have hac : (μ.withDensity fun x ↦ (d x : ℝ≥0∞)) ≪ μ := withDensity_absolutelyContinuous _ _
  have hlin : ∫⁻ x, (d x : ℝ≥0∞) ∂μ ≤ ((Real.toNNReal (k₀ / 2 / 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * μ univ :=
    (lintegral_mono fun x ↦ ENNReal.coe_le_coe.mpr
      (Real.toNNReal_le_toNNReal (inv_anti₀ hq (hρpos _)))).trans_eq (lintegral_const _)
  have : IsFiniteMeasure (μ.withDensity fun x ↦ (d x : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ univ)) hlin)
  let A' := finiteMagnitudeField A (2 * c - δ)
  let S : Set ((Fin n → ℝ) × ℝ) := K ×ˢ Icc (-C) C
  have hA' : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A' z.1 z.2) :=
    (continuous_fst.comp hA).prodMk (continuous_const.mul continuous_snd)
  have hinj (x : Fin n → ℝ) : A' x 1 ≠ A' x 0 := by
    intro h
    have h2 := congrArg Prod.snd h
    simp only [A', finiteMagnitudeField_apply, mul_one, mul_zero] at h2
    exact hcoeff.ne' h2
  have hS (x : Fin n → ℝ) {w : ℝ} (hw : w ∈ controlInterval S x) : |w| ≤ C := by
    obtain ⟨lo, hi, hlo, hhi, hl, hh⟩ := hw
    exact abs_le.mpr ⟨hlo.2.1.trans hl, hh.trans hhi.2.2⟩
  have hμ₁ : ∀ᵐ x ∂(μ.withDensity fun x ↦ (d x : ℝ≥0∞)),
      x ∈ K ∧ v x ∈ controlInterval S x :=
    hac.ae_le (hsupp.mono fun x hx ↦ ⟨hx.1, subset_controlIntervalGraph (S := S)
      (show (x, v x) ∈ S from ⟨hx.1, abs_le.mp hx.2⟩)⟩)
  have hμ₂ : ∀ᵐ x ∂(0 : Measure (Fin n → ℝ)), x ∈ K ∧ v x ∈ controlInterval S x := by
    rw [ae_zero]
    exact Filter.eventually_bot
  have hweak' (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ x, fderiv ℝ f x (A' x (v x)).1 + (A' x (v x)).2 * f x
        ∂(μ.withDensity fun x ↦ (d x : ℝ≥0∞))) +
      (∫ x, fderiv ℝ f x (A' x (v x)).1 + (A' x (v x)).2 * f x
        ∂(0 : Measure (Fin n → ℝ))) = 0 := by
    rw [integral_zero_measure, add_zero, integral_withDensity_eq_integral_smul hd,
      ← htrans f hf]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [A', finiteMagnitudeField_apply, NNReal.smul_def, smul_eq_mul, d,
      Real.coe_toNNReal _ (inv_nonneg.mpr (hk0 x).le)]
    ring
  have hzero := measures_eq_zero_of_summed_ambient_weak_stationarity (μ₂ := 0) (u₂ := v)
    hK (hK.prod isCompact_Icc) hA' (continuous_rayTubeControlRecovery hA' hinj).continuousOn
    (fun x w _ ↦ rayTubeControlRecovery_apply A' hinj x w) (hv.mono_ac hac)
    aemeasurable_zero_measure hμ₁ hμ₂ hweak' (by
      intro L x I w hlip hx hw _ _ hd _
      have hctrl : ∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t :=
        hd.mono fun t ht ↦ ⟨hS _ ht.1, ht.2.1⟩
      have hC : ∀ᵐ t ∂volume, |w t| ≤ C := hctrl.mono fun _ h ↦ h.1
      have hI (b : ℝ) : ∫ s in 0..b, (A' (x s) (w s)).2 = (2 * c - δ) * ∫ s in 0..b, w s := by
        simp only [A', finiteMagnitudeField_apply, intervalIntegral.integral_const_mul]
      have hf₁ : (fun T ↦ (∫ s in 0..T, (A' (x s) (w s)).2) / T) =
          fun T ↦ (2 * c - δ) * ((∫ s in 0..T, w s) / T) :=
        funext fun T ↦ by rw [hI, mul_div_assoc]
      have hf₂ : (fun T ↦ (∫ s in 0..(-T), (A' (x s) (w s)).2) / T) =
          fun T ↦ (2 * c - δ) * ((∫ s in 0..(-T), w s) / T) :=
        funext fun T ↦ by rw [hI, mul_div_assoc]
      rcases hclass (1 * L) x w (LipschitzWith.prod_fst.comp hlip) hx hw hctrl with h | h
      · left
        rw [hf₁]
        exact limsup_mul_pos_of_liminf_pos_of_bound hcoeff
          (fun T hT ↦ abs_integral_div_le hC hT (abs_of_pos hT)) h
      · right
        rw [hf₂]
        exact limsup_mul_pos_of_liminf_pos_of_bound hcoeff
          (fun T hT ↦ abs_integral_div_le hC hT (by rw [abs_neg, abs_of_pos hT])) h)
  have hae := (withDensity_eq_zero_iff hd.coe_nnreal_ennreal.aemeasurable).mp hzero.1
  have hfalse : ∀ᵐ _ ∂μ, False := hae.mono fun x hx ↦ by
    have hne : (d x : ℝ≥0∞) ≠ 0 := by
      simp only [d, ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le, inv_pos]
      exact hk0 x
    exact hne hx
  exact ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hfalse)

end Exclusion

end NLW
