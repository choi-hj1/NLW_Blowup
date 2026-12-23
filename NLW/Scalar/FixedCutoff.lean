module

public import NLW.Scalar.CarrierLow
public import NLW.Angular.ConeCounting
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Fixed spatial frequencies of the second carrier amplitude (Corollary 8.4) -/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace NLW

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a fixed cutoff the spatial and commutator terms cost one factor of the first
amplitude. The remaining terms are controlled by the residual and forcing scales. -/
theorem norm_sq_fixed_cutoff_le
    (A : E → E) (P H : E →ₗ[ℝ] E) (u v r spatial forcing : E) (c δ : ℝ)
    {CP C S R F V h η : ℝ} (hCP : 0 ≤ CP)
    (hself : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP : ∀ x, ‖P x‖ ≤ CP * ‖x‖) (hv : ‖v‖ ≤ V)
    (hfirst : A u = v + H r)
    (hsecond : A v - δ • v = forcing - spatial)
    (hadjoint : ⟪A v - δ • v, P (P u)⟫_ℝ =
      ⟪v, (2 * c) • P (P u) - A (P (P u))⟫_ℝ)
    (hcomm : ‖A (P (P u)) - P (P (A u))‖ ≤ C * ‖u‖)
    (hresidual : ‖P (P (H r))‖ ≤ R * h)
    (hspatial : |⟪spatial, P (P u)⟫_ℝ| ≤ S * ‖u‖)
    (hforcing : |⟪forcing, P (P u)⟫_ℝ| ≤ F * η) :
    ‖P v‖ ^ 2 ≤ S * ‖u‖ + F * η + ((|2 * c| * (CP * CP) + C) * ‖u‖ + R * h) * V := by
  have hP₂ : ‖P (P u)‖ ≤ (CP * CP) * ‖u‖ := by
    rw [mul_assoc]
    exact (hP (P u)).trans (mul_le_mul_of_nonneg_left (hP u) hCP)
  have hshift : ‖(2 * c) • P (P u)‖ ≤ |2 * c| * (CP * CP) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hP₂ (abs_nonneg _)
  let err := (2 * c) • P (P u) - (A (P (P u)) - P (P (A u))) - P (P (H r))
  have herr : ‖err‖ ≤ (|2 * c| * (CP * CP) + C) * ‖u‖ + R * h := by
    change ‖_ - _ - _‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
      (add_le_add (add_le_add hshift hcomm) hresidual))
  have herrPair := (real_inner_le_norm v err).trans
    (mul_le_mul hv herr (norm_nonneg _) ((norm_nonneg _).trans hv))
  rw [mul_comm V] at herrPair
  rw [carrier_cutoff_pairing A P H u v r spatial forcing c δ hself hfirst hsecond hadjoint,
    sub_eq_add_neg]
  exact add_le_add (add_le_add ((le_abs_self _).trans hspatial)
    ((neg_le_abs _).trans hforcing)) herrPair

/-- Small first amplitudes, bounded second amplitudes and the fixed-cutoff error
bounds imply strong decay of the cutoff of the second amplitudes. -/
theorem tendsto_norm_fixed_cutoff_zero {ι : Type*} {l : Filter ι}
    (A : ι → E → E) (P : E →ₗ[ℝ] E) (H : ι → E →ₗ[ℝ] E)
    (u v r spatial forcing : ι → E) (c δ : ℝ) (h η : ι → ℝ)
    {CP C S R F V : ℝ} (hCP : 0 ≤ CP)
    (hself : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP : ∀ x, ‖P x‖ ≤ CP * ‖x‖)
    (hu : Tendsto (fun i => ‖u i‖) l (𝓝 0))
    (hh : Tendsto h l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ V)
    (hfirst : ∀ᶠ i in l, A i (u i) = v i + H i (r i))
    (hsecond : ∀ᶠ i in l, A i (v i) - δ • v i = forcing i - spatial i)
    (hadjoint : ∀ᶠ i in l, ⟪A i (v i) - δ • v i, P (P (u i))⟫_ℝ =
      ⟪v i, (2 * c) • P (P (u i)) - A i (P (P (u i)))⟫_ℝ)
    (hcomm : ∀ᶠ i in l, ‖A i (P (P (u i))) - P (P (A i (u i)))‖ ≤ C * ‖u i‖)
    (hresidual : ∀ᶠ i in l, ‖P (P (H i (r i)))‖ ≤ R * h i)
    (hspatial : ∀ᶠ i in l, |⟪spatial i, P (P (u i))⟫_ℝ| ≤ S * ‖u i‖)
    (hforcing : ∀ᶠ i in l, |⟪forcing i, P (P (u i))⟫_ℝ| ≤ F * η i) :
    Tendsto (fun i => ‖P (v i)‖) l (𝓝 0) := by
  let B := fun i => S * ‖u i‖ + F * η i + ((|2 * c| * (CP * CP) + C) * ‖u i‖ + R * h i) * V
  have hB : Tendsto B l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((hu.const_mul S).add (hη.const_mul F)).add
        (((hu.const_mul (|2 * c| * (CP * CP) + C)).add (hh.const_mul R)).mul_const V)
  have hsqrt : Tendsto (fun i => Real.sqrt (B i)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Eventually.of_forall fun i => norm_nonneg (P (v i)))
  filter_upwards [hv, hfirst, hsecond, hadjoint, hcomm, hresidual, hspatial, hforcing]
    with i hvi h₁ h₂ ha hc hr hs hf
  exact Real.le_sqrt_of_sq_le
    (norm_sq_fixed_cutoff_le (A i) P (H i) (u i) (v i) (r i) (spatial i) (forcing i)
      c δ hCP hself hP hvi h₁ h₂ ha hc hr hs hf)

end Pairing

section Spatial

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

local notation "SpatialL2" => Lp ℂ 2 (volume : Measure X)
local notation "TimeSpatialL2" => Lp SpatialL2 2 μ

/-- A fixed spatial Fourier multiplier as a continuous linear map on spatial L². -/
noncomputable def fixedFourierCutoffCLM (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ ξ, |j ξ| ≤ 1) : SpatialL2 →L[ℂ] SpatialL2 :=
  LinearMap.mkContinuous
    { toFun := l2FourierCutoff j hj hb
      map_add' := l2FourierCutoff_add j hj hb
      map_smul' := fun z f => by
        let U := Lp.fourierTransformₗᵢ X ℂ
        apply U.injective
        rw [RingHom.id_apply, U.map_smul]
        apply Lp.ext
        filter_upwards [fourierTransform_l2FourierCutoff_ae j hj hb (z • f),
          fourierTransform_l2FourierCutoff_ae j hj hb f,
          Lp.coeFn_smul z (U f), Lp.coeFn_smul z (U (l2FourierCutoff j hj hb f))]
          with ξ h₁ h₂ h₃ h₄
        change U (l2FourierCutoff j hj hb (z • f)) ξ =
          (z • U (l2FourierCutoff j hj hb f)) ξ
        rw [h₁, h₄]
        dsimp only [U] at h₃ ⊢
        simp only [Pi.smul_apply] at h₃ ⊢
        rw [h₂, (Lp.fourierTransformₗᵢ X ℂ).map_smul, h₃, smul_comm] }
    1 fun f => by
      change ‖l2FourierCutoff j hj hb f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_l2FourierCutoff_le j hj hb f

/-- Apply the same spatial Fourier multiplier on almost every time slice. -/
noncomputable def fixedSpatialCutoff (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ ξ, |j ξ| ≤ 1) : TimeSpatialL2 →L[ℂ] TimeSpatialL2 :=
  (fixedFourierCutoffCLM j hj hb).compLpL 2 μ

/-- The lifted cutoff agrees with the spatial Fourier multiplier on almost every time slice. -/
theorem ae_fixedSpatialCutoff (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ ξ, |j ξ| ≤ 1) (v : TimeSpatialL2) :
    fixedSpatialCutoff j hj hb v =ᵐ[μ] fun t => l2FourierCutoff j hj hb (v t) :=
  ContinuousLinearMap.coeFn_compLpL _ v

/-- The lifted spatial Fourier cutoff is contractive in spacetime L². -/
theorem norm_fixedSpatialCutoff_le (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ ξ, |j ξ| ≤ 1) (v : TimeSpatialL2) :
    ‖fixedSpatialCutoff j hj hb v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ae_fixedSpatialCutoff j hj hb v] with t ht
  rw [ht]
  exact norm_l2FourierCutoff_le j hj hb (v t)

/-- A real symbol gives a symmetric operator for the spacetime complex pairing. -/
theorem inner_fixedSpatialCutoff_left (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ ξ, |j ξ| ≤ 1) (u v : TimeSpatialL2) :
    ⟪fixedSpatialCutoff j hj hb u, v⟫_ℂ = ⟪u, fixedSpatialCutoff j hj hb v⟫_ℂ := by
  conv_lhs => rw [L2.inner_def]
  conv_rhs => rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_fixedSpatialCutoff j hj hb u, ae_fixedSpatialCutoff j hj hb v]
    with t hu hv
  rw [hu, hv]
  exact inner_l2FourierCutoff_left j hj hb (u t) (v t)

omit [MeasurableSpace X] [BorelSpace X] in
/-- A fixed smooth compactly supported multiplier can equal one on any bounded spatial set. -/
theorem exists_smooth_fixed_cutoff {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ j : X → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) j ∧ HasCompactSupport j ∧
      (∀ ξ, |j ξ| ≤ 1) ∧ (∀ ξ ∈ B, j ξ = 1) := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : X)
  let b : ContDiffBump (0 : X) :=
    { rIn := max 1 r
      rOut := max 1 r + 1
      rIn_pos := zero_lt_one.trans_le (le_max_left _ _)
      rIn_lt_rOut := lt_add_of_pos_right _ zero_lt_one }
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun ξ => ?_, fun ξ hξ => ?_⟩
  · rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · apply b.one_of_mem_closedBall
    exact Metric.closedBall_subset_closedBall (le_max_right 1 r) (hr hξ)

/-- Plancherel bounds the norm of the sharp spatial restriction by the norm of
a fixed cutoff whose symbol is one on the target set. -/
theorem norm_fixedSpatialRestriction_le {B : Set X} (hB : MeasurableSet B)
    (j : X → ℝ) (hj : Measurable j) (hb : ∀ ξ, |j ξ| ≤ 1)
    (hone : ∀ ξ ∈ B, j ξ = 1) (v : TimeSpatialL2) :
    ‖fixedSpatialCutoff (B.indicator fun _ => 1) (measurable_const.indicator hB)
      (abs_indicator_le_one fun _ => abs_one.le) v‖ ≤ ‖fixedSpatialCutoff j hj hb v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ae_fixedSpatialCutoff (B.indicator fun _ => 1)
    (measurable_const.indicator hB) (abs_indicator_le_one fun _ => abs_one.le) v,
    ae_fixedSpatialCutoff j hj hb v] with t ht hcut
  rw [ht, hcut]
  let U := Lp.fourierTransformₗᵢ X ℂ
  let k : X → ℝ := B.indicator fun _ => 1
  have hk : Measurable k := measurable_const.indicator hB
  have hk₁ : ∀ ξ, |k ξ| ≤ 1 := abs_indicator_le_one fun _ => abs_one.le
  change ‖l2FourierCutoff k hk hk₁ (v t)‖ ≤ ‖l2FourierCutoff j hj hb (v t)‖
  rw [← U.norm_map (l2FourierCutoff k hk hk₁ (v t)), ← U.norm_map (l2FourierCutoff j hj hb (v t))]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fourierTransform_l2FourierCutoff_ae k hk hk₁ (v t),
    fourierTransform_l2FourierCutoff_ae j hj hb (v t)] with ξ hξ hξ'
  change ‖U (l2FourierCutoff k hk hk₁ (v t)) ξ‖ ≤ ‖U (l2FourierCutoff j hj hb (v t)) ξ‖
  rw [hξ, hξ']
  dsimp only [k]
  by_cases hmem : ξ ∈ B
  · rw [Set.indicator_of_mem hmem, hone ξ hmem]
  · simpa only [Set.indicator_of_notMem hmem, Complex.ofReal_zero, zero_smul, norm_zero]
      using norm_nonneg ((j ξ : ℂ) • U (v t) ξ)

/-- Decay for fixed smooth compactly supported spatial cutoffs transfers to every
fixed bounded measurable spatial frequency set over the entire time domain. -/
theorem tendsto_norm_fixedSpatialRestriction_zero {ι : Type*} {l : Filter ι}
    (v : ι → TimeSpatialL2) {B : Set X} (hB : MeasurableSet B) (hbound : Bornology.IsBounded B)
    (hcut : ∀ (j : X → ℝ) (hj : ContDiff ℝ (↑(⊤ : ℕ∞)) j), HasCompactSupport j →
      ∀ hb : ∀ ξ, |j ξ| ≤ 1,
        Tendsto (fun i => ‖fixedSpatialCutoff j hj.continuous.measurable hb (v i)‖) l (𝓝 0)) :
    Tendsto (fun i => ‖fixedSpatialCutoff (B.indicator fun _ => 1) (measurable_const.indicator hB)
      (abs_indicator_le_one fun _ => abs_one.le) (v i)‖) l (𝓝 0) := by
  obtain ⟨j, hj, hsupp, hb, hone⟩ := exists_smooth_fixed_cutoff hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcut j hj hsupp hb)
    (fun _ => norm_nonneg _) (fun i =>
      norm_fixedSpatialRestriction_le hB j hj.continuous.measurable hb hone (v i))

private theorem real_inner_l2_eq_re {Y G : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [InnerProductSpace ℂ G]
    (h : ∀ x y : G, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_ℂ) (f g : Lp G 2 ν) :
    ⟪f, g⟫_ℝ = RCLike.re ⟪f, g⟫_ℂ := by
  rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℂ),
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f g)]
  exact integral_congr_ae (Eventually.of_forall fun y => h (f y) (g y))

/-- The fixed-cutoff carrier estimate implies strong decay on every bounded measurable
spatial frequency set. The adjoint and error bounds may depend on the smooth symbol. -/
theorem tendsto_norm_spatialRestriction_zero_of_carrier {ι : Type*} {l : Filter ι}
    {B : Set X} (hB : MeasurableSet B) (hbound : Bornology.IsBounded B)
    (A : ι → TimeSpatialL2 → TimeSpatialL2) (H : ι → TimeSpatialL2 →ₗ[ℝ] TimeSpatialL2)
    (u v r spatial forcing : ι → TimeSpatialL2) (c δ : ℝ) (h η : ι → ℝ) {V : ℝ}
    (hu : Tendsto (fun i => ‖u i‖) l (𝓝 0))
    (hh : Tendsto h l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ V)
    (hfirst : ∀ᶠ i in l, A i (u i) = v i + H i (r i))
    (hsecond : ∀ᶠ i in l, A i (v i) - δ • v i = forcing i - spatial i)
    (hest : ∀ (j : X → ℝ) (hj : ContDiff ℝ (↑(⊤ : ℕ∞)) j), HasCompactSupport j →
      ∀ hb : ∀ ξ, |j ξ| ≤ 1,
        let P : TimeSpatialL2 →L[ℂ] TimeSpatialL2 :=
          fixedSpatialCutoff j hj.continuous.measurable hb
        ∃ C S R F : ℝ, ∀ᶠ i in l,
          ⟪A i (v i) - δ • v i, P (P (u i))⟫_ℝ =
            ⟪v i, (2 * c) • P (P (u i)) - A i (P (P (u i)))⟫_ℝ ∧
          ‖A i (P (P (u i))) - P (P (A i (u i)))‖ ≤ C * ‖u i‖ ∧
          ‖P (P (H i (r i)))‖ ≤ R * h i ∧
          |⟪spatial i, P (P (u i))⟫_ℝ| ≤ S * ‖u i‖ ∧
          |⟪forcing i, P (P (u i))⟫_ℝ| ≤ F * η i) :
    Tendsto (fun i => ‖fixedSpatialCutoff (B.indicator fun _ => 1) (measurable_const.indicator hB)
      (abs_indicator_le_one fun _ => abs_one.le) (v i)‖) l (𝓝 0) := by
  apply tendsto_norm_fixedSpatialRestriction_zero v hB hbound
  intro j hj hsupp hb
  obtain ⟨C, S, R, F, he⟩ := hest j hj hsupp hb
  let P : TimeSpatialL2 →ₗ[ℝ] TimeSpatialL2 :=
    (fixedSpatialCutoff j hj.continuous.measurable hb).toLinearMap.restrictScalars ℝ
  have hself (x y : TimeSpatialL2) : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    have hspace (f g : SpatialL2) : ⟪f, g⟫_ℝ = RCLike.re ⟪f, g⟫_ℂ :=
      real_inner_l2_eq_re (fun _ _ => rfl) f g
    rw [real_inner_l2_eq_re hspace, real_inner_l2_eq_re hspace]
    exact congrArg RCLike.re (inner_fixedSpatialCutoff_left j hj.continuous.measurable hb x y)
  have hP (x : TimeSpatialL2) : ‖P x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact norm_fixedSpatialCutoff_le j hj.continuous.measurable hb x
  exact tendsto_norm_fixed_cutoff_zero A P H u v r spatial forcing c δ h η zero_le_one
    hself hP hu hh hη hv hfirst hsecond (he.mono fun _ hi => hi.1)
    (he.mono fun _ hi => hi.2.1) (he.mono fun _ hi => hi.2.2.1)
    (he.mono fun _ hi => hi.2.2.2.1) (he.mono fun _ hi => hi.2.2.2.2)

end Spatial

end NLW
