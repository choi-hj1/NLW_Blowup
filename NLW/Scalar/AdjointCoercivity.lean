module

public import NLW.Scalar.AdjointEnergy
public import NLW.Scalar.AdjointTimeRebase
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelTimeCutoff
import NLW.Scalar.ShiftConstant
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-! # Sequential reduction for the scalar adjoint estimates -/

public section

namespace NLW

open MeasureTheory Filter Set
open scoped ContDiff FourierTransform Topology

noncomputable section

variable {n : ℕ}
local notation "CT" => ScalarCoordinates n
local notation "FT" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "N₂" => scalarL2Norm

/-- Smooth compact tests in the specified spatial region, strictly after time zero. -/
@[expose] def IsAdjointTest (U : Set (Fin n → ℝ)) (w : CT → ℂ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    ∀ x ∈ tsupport w, 0 < x.1 ∧ x.2 ∈ U

/-- The full spatial bracket norm in the adjoint estimates. -/
@[expose] def adjointBracketNorm (w : CT → ℂ) : ℝ :=
  N₂ (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)

/-- The physical inverse-scale norm. -/
@[expose] def adjointInverseScaleNorm (H : ℝ → ℝ) (w : CT → ℂ) : ℝ :=
  N₂ (fun x ↦ (H x.1)⁻¹ • w x)

/-- The inverse-scale norm restricted to the closed low-frequency range. -/
@[expose] def adjointLowNorm (H : ℝ → ℝ) (w : CT → ℂ) : ℝ :=
  N₂ (fun z : FT ↦ (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
    scalarSpatialFourier w z)

/-- The large-shift left side on compact tests. -/
@[expose] def adjointLargeNorm (H : ℝ → ℝ) (w : CT → ℂ) : ℝ :=
  adjointBracketNorm w + N₂ (scalarTimeDeriv w) + adjointInverseScaleNorm H w

/-- The truncated time derivative in the basic adjoint estimate. -/
@[expose] def adjointTruncatedTimeNorm (H : ℝ → ℝ) (w : CT → ℂ) : ℝ :=
  N₂ (fun z : FT ↦ min 1 (H z.1 * scalarBracketFrequency z.2) •
    scalarSpatialFourier (scalarTimeDeriv w) z)

/-- Drift, spatial matrix and slow potential as functions of the scale,
angle, and spatial point, together with the rapid oscillator potential. -/
structure AdjointProfiles (n : ℕ) (T : ℝ) where
  drift : ℝ → (Fin 2 → AddCircle T) → (Fin n → ℝ) → Fin n → ℝ
  metric : ℝ → (Fin 2 → AddCircle T) → (Fin n → ℝ) → Fin n → Fin n → ℝ
  slowPotential : ℝ → (Fin 2 → AddCircle T) → (Fin n → ℝ) → ℝ
  rapidPotential : ℝ → ℝ

variable {T : ℝ}
local notation "Θ" => Fin 2 → AddCircle T

/-- Linear evolution of the two slow angles from an arbitrary starting point. -/
@[expose] def adjointAngle (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Θ) (a : ℝ) : Θ :=
  θ + fun i ↦ (↑(Ω i * a / ε) : AddCircle T)

namespace AdjointProfiles

variable (F : AdjointProfiles n T) (δ : ℝ) (Ω : Fin 2 → ℝ) (ε : ℝ)
local notation "H" => carrierScale

/-- The evaluated drift coefficients. -/
@[expose] def B (h : ℝ) (θ : Θ) (i : Fin n) (x : CT) : ℝ :=
  F.drift (H h δ x.1) (adjointAngle Ω ε θ x.1) x.2 i

/-- The evaluated spatial matrix. -/
@[expose] def b (h : ℝ) (θ : Θ) (i j : Fin n) (x : CT) : ℝ :=
  F.metric (H h δ x.1) (adjointAngle Ω ε θ x.1) x.2 i j

/-- The bounded factor of the inverse-square part of the potential. -/
@[expose] def V₀ (h : ℝ) (a : ℝ) : ℝ :=
  F.rapidPotential (1 / (δ * H h δ a))

/-- The evaluated slow potential. -/
@[expose] def W₀ (h : ℝ) (θ : Θ) (x : CT) : ℝ :=
  F.slowPotential (H h δ x.1) (adjointAngle Ω ε θ x.1) x.2

/-- The constant-shift scalar adjoint on the evaluated profiles. -/
@[expose] def operator (h : ℝ) (θ : Θ) (c : ℝ) (w : CT → ℂ) : CT → ℂ :=
  scalarShiftedOperator (F.B δ Ω ε h θ) (F.b δ Ω ε h θ)
    (fun x ↦ (H h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x) c w

/-- Smoothness and uniform coefficient bounds used by the real-energy identity. -/
structure EnergyBounds (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  smooth_drift : ∀ h > 0, ∀ θ i, ContDiff ℝ ∞ (F.B δ Ω ε h θ i)
  smooth_metric : ∀ h > 0, ∀ θ i j, ContDiff ℝ ∞ (F.b δ Ω ε h θ i j)
  drift_bound : ∀ h > 0, ∀ θ i x, |F.B δ Ω ε h θ i x| ≤ K
  divergence_bound : ∀ h > 0, ∀ θ x,
    |(∑ i, fderiv ℝ (F.B δ Ω ε h θ i) x (scalarSpatialDirection i)) / 2| ≤ K
  metric_bound : ∀ h > 0, ∀ θ i j x, |F.b δ Ω ε h θ i j x| ≤ K
  continuous_rapid : Continuous F.rapidPotential
  continuous_slow : ∀ h > 0, ∀ θ, Continuous (F.W₀ δ Ω ε h θ)
  rapid_bound : ∀ s, |F.rapidPotential s| ≤ K
  slow_bound : ∀ h > 0, ∀ θ x, |F.W₀ δ Ω ε h θ x| ≤ K

end AdjointProfiles

private theorem scale_continuous (h δ : ℝ) : Continuous (carrierScale h δ) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem scale_pos {h : ℝ} (hh : 0 < h) (δ a : ℝ) : 0 < carrierScale h δ a :=
  mul_pos hh (Real.exp_pos _)

private theorem tendsto_zero_of_le {u v : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (huv : ∀ j, u j ≤ v j) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv hu huv

/-- Failure at threshold 1/(j+1) and constant j+1 gives a normalized
counterexample at every index. All terms on the right scale together. -/
theorem exists_normalized_counterexample_seq {ι : Type*} {E : Type*} [SMul ℝ E]
    {eligible : ℝ → ι → E → Prop} {L R : ι → E → ℝ}
    (hscale : ∀ h i w (t : ℝ), eligible h i w → 0 < t → eligible h i (t • w))
    (hL : ∀ i w t, 0 < t → L i (t • w) = t * L i w)
    (hR : ∀ i w t, 0 < t → R i (t • w) = t * R i w)
    (hR₀ : ∀ i w, 0 ≤ R i w)
    (hfail : ¬ ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h, 0 < h → h < η → ∀ i w, eligible h i w → L i w ≤ C * R i w) :
    ∃ (h : ℕ → ℝ) (i : ℕ → ι) (w : ℕ → E), ∀ j,
      0 < h j ∧ h j < 1 / ((j : ℝ) + 1) ∧ eligible (h j) (i j) (w j) ∧
      L (i j) (w j) = 1 ∧ R (i j) (w j) < 1 / ((j : ℝ) + 1) := by
  have hj (j : ℕ) : ∃ h i w, 0 < h ∧ h < 1 / ((j : ℝ) + 1) ∧ eligible h i w ∧
      L i w = 1 ∧ R i w < 1 / ((j : ℝ) + 1) := by
    have hp : 0 < (j : ℝ) + 1 := by positivity
    have hb : ¬ ∀ h : ℝ, 0 < h → h < 1 / ((j : ℝ) + 1) → ∀ i w,
        eligible h i w → L i w ≤ ((j : ℝ) + 1) * R i w :=
      fun he ↦ hfail ⟨_, one_div_pos.mpr hp, _, hp, he⟩
    push Not at hb
    obtain ⟨h, hh, hη, i, w, hw, hbad⟩ := hb
    have hl : 0 < L i w := (mul_nonneg hp.le (hR₀ i w)).trans_lt hbad
    refine ⟨h, i, (L i w)⁻¹ • w, hh, hη, hscale _ _ _ _ hw (inv_pos.mpr hl), ?_, ?_⟩
    · rw [hL _ _ _ (inv_pos.mpr hl), inv_mul_cancel₀ hl.ne']
    · rw [hR _ _ _ (inv_pos.mpr hl), ← div_eq_inv_mul, div_lt_div_iff₀ hl hp]
      simpa only [one_mul, mul_comm ((j : ℝ) + 1)] using hbad
  choose h i w hw using hj
  exact ⟨h, i, w, hw⟩

private theorem l2_smul {X : Type*} [MeasureSpace X] (t : ℝ) (f : X → ℂ) :
    N₂ (t • f) = |t| * N₂ f := by
  simp only [scalarL2Norm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    integral_const_mul, Real.sqrt_mul (sq_nonneg |t|), Real.sqrt_sq (abs_nonneg t)]

private theorem fourier_smul_real (t : ℝ) (w : CT → ℂ) :
    scalarSpatialFourier (t • w) = t • scalarSpatialFourier w := by
  funext z
  change (𝓕 ((t • w) ∘ scalarSliceMap z.1)) z.2 =
    t • (𝓕 (w ∘ scalarSliceMap z.1)) z.2
  simp only [Real.fourier_eq', Function.comp_apply, Pi.smul_apply, smul_comm _ t, integral_smul]

private theorem mul_l2_smul {X : Type*} [MeasureSpace X] (m : X → ℝ) (t : ℝ) (f : X → ℂ) :
    N₂ (fun x ↦ m x • (t • f) x) = |t| * N₂ (fun x ↦ m x • f x) := by
  rw [show (fun x ↦ m x • (t • f) x) = t • (fun x ↦ m x • f x) by
    funext x; exact smul_comm (m x) t (f x), l2_smul]

private theorem adjointTest_smul {U : Set (Fin n → ℝ)} {w : CT → ℂ}
    (hw : IsAdjointTest U w) (t : ℝ) : IsAdjointTest U (t • w) :=
  ⟨hw.1.const_smul t, hw.2.1.smul_left, fun x hx ↦
    hw.2.2 x (tsupport_smul_subset_right (fun _ : CT ↦ t) w hx)⟩

private theorem scalarTransport_smul_const (B : Fin n → CT → ℝ) (t : ℝ) (w : CT → ℂ) :
    scalarTransport B (t • w) = t • scalarTransport B w := by
  funext x
  simp only [scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    fderiv_const_smul_field, smul_apply, smul_add, Finset.smul_sum]
  congr 2
  funext i
  rw [show B i • (t • w) = t • (B i • w) by funext y; exact smul_comm (B i y) t (w y)]
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply, Pi.smul_apply', smul_apply]
  rw [smul_comm (B i x) t]
  simp only [smul_comm (1 / 2 : ℝ) t]

private theorem scalarDivergence_smul_const (b : Fin n → Fin n → CT → ℝ) (t : ℝ) (w : CT → ℂ) :
    scalarDivergenceOperator b (t • w) = t • scalarDivergenceOperator b w := by
  have hflux (i : Fin n) :
      (∑ j, b i j • fun y ↦ fderiv ℝ (t • w) y (scalarSpatialDirection j)) =
        t • (∑ j, b i j • fun y ↦ fderiv ℝ w y (scalarSpatialDirection j)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, fderiv_const_smul_field,
      smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (b i j x) t _
  funext x
  simp only [scalarDivergenceOperator, hflux]
  simp only [fderiv_const_smul_field, Pi.neg_apply, Finset.sum_apply,
    smul_apply, Pi.smul_apply, smul_neg]
  rw [Finset.smul_sum]

private theorem scalarShiftedOperator_smul_const (B : Fin n → CT → ℝ)
    (b : Fin n → Fin n → CT → ℝ) (V : CT → ℝ) (c t : ℝ) (w : CT → ℂ) :
    scalarShiftedOperator B b V c (t • w) = t • scalarShiftedOperator B b V c w := by
  have h (u : CT → ℂ) : scalarTransport B (t • u) + c • (t • u) =
      t • (scalarTransport B u + c • u) := by
    rw [scalarTransport_smul_const, smul_comm c t, smul_add]
  unfold scalarShiftedOperator
  dsimp only
  rw [h, h, scalarDivergence_smul_const]
  simp only [smul_add, show V • (t • w) = t • (V • w) by funext x; exact smul_comm (V x) t (w x)]

private theorem bracket_smul (w : CT → ℂ) (t : ℝ) :
    adjointBracketNorm (t • w) = |t| * adjointBracketNorm w := by
  simp only [adjointBracketNorm, fourier_smul_real, mul_l2_smul]

private theorem large_smul (H : ℝ → ℝ) (w : CT → ℂ) (t : ℝ) :
    adjointLargeNorm H (t • w) = |t| * adjointLargeNorm H w := by
  have ht : scalarTimeDeriv (t • w) = t • scalarTimeDeriv w := by
    funext x
    simp only [scalarTimeDeriv, fderiv_const_smul_field, smul_apply, Pi.smul_apply]
  simp only [adjointLargeNorm, adjointInverseScaleNorm, bracket_smul, ht, mul_l2_smul, l2_smul, mul_add]

private theorem low_smul (H : ℝ → ℝ) (w : CT → ℂ) (t : ℝ) :
    adjointLowNorm H (t • w) = |t| * adjointLowNorm H w := by
  simp only [adjointLowNorm, fourier_smul_real, mul_l2_smul]

private theorem l2_rebase {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    [BorelSpace X] [SFinite (volume : Measure X)]
    (a : ℝ) (f : ℝ × X → ℂ) :
    N₂ (f ∘ adjointTimeRebase a) = N₂ f := by
  unfold scalarL2Norm
  rw [Measure.volume_eq_prod]
  congr 1
  exact (measurePreserving_adjointTimeRebase volume a).integral_comp
    (adjointTimeRebase a).toMeasurableEquiv.measurableEmbedding (fun x ↦ ‖f x‖ ^ 2)

private theorem scalarFourier_rebase (a : ℝ) (w : CT → ℂ) :
    scalarSpatialFourier (w ∘ adjointTimeRebase a) =
      scalarSpatialFourier w ∘ adjointTimeRebase a :=
  adjointSpatialFourier_adjointTimeRebase a w

/-- Time translation preserves admissibility and all three terms of the large-shift
left side and the low-frequency term, with the initial scale changed at the origin. -/
theorem adjoint_test_rebase {U : Set (Fin n → ℝ)} {w : CT → ℂ} {a h δ : ℝ}
    (hw : IsAdjointTest U w) (ha : ∀ x ∈ tsupport w, a < x.1) :
    let h' := carrierScale h δ a
    let w' := w ∘ adjointTimeRebase a
    IsAdjointTest U w' ∧ adjointLargeNorm (carrierScale h' δ) w' =
      adjointLargeNorm (carrierScale h δ) w ∧
      adjointLowNorm (carrierScale h' δ) w' = adjointLowNorm (carrierScale h δ) w ∧
      N₂ w' = N₂ w := by
  dsimp only
  obtain ⟨hs, hc, hp⟩ := adjointTimeRebase_test hw.1 hw.2.1 ha
  refine ⟨⟨hs, hc, fun x hx ↦ ⟨hp x hx, ?_⟩⟩, ?_, ?_, l2_rebase a w⟩
  · rw [tsupport_comp_eq_preimage] at hx
    exact (hw.2.2 _ hx).2
  · have ht : scalarTimeDeriv (w ∘ adjointTimeRebase a) =
        scalarTimeDeriv w ∘ adjointTimeRebase a := by
      funext x
      exact congrArg (fun f : CT →L[ℝ] ℂ ↦ f (1, 0)) (fderiv_comp_adjointTimeRebase a w x)
    simp only [adjointLargeNorm, adjointBracketNorm, adjointInverseScaleNorm, scalarFourier_rebase, ht]
    rw [l2_rebase a (scalarTimeDeriv w)]
    have hb : (fun z : FT ↦ scalarBracketFrequency z.2 •
        (scalarSpatialFourier w ∘ adjointTimeRebase a) z) =
        (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ∘
          adjointTimeRebase a := rfl
    have hI : (fun x : CT ↦ (carrierScale (carrierScale h δ a) δ x.1)⁻¹ •
        (w ∘ adjointTimeRebase a) x) =
        (fun x : CT ↦ (carrierScale h δ x.1)⁻¹ • w x) ∘ adjointTimeRebase a := by
      funext x
      change (carrierScale (carrierScale h δ a) δ x.1)⁻¹ • w (x.1 + a, x.2) =
        (carrierScale h δ (x.1 + a))⁻¹ • w (x.1 + a, x.2)
      rw [carrierScale_adjointTimeRebase]
      rfl
    rw [hb, hI, l2_rebase, l2_rebase]
  · unfold adjointLowNorm
    rw [scalarFourier_rebase]
    have he : (fun z : FT ↦ (if carrierScale (carrierScale h δ a) δ z.1 *
        scalarBracketFrequency z.2 ≤ 2 then (carrierScale (carrierScale h δ a) δ z.1)⁻¹ else 0) •
          (scalarSpatialFourier w ∘ adjointTimeRebase a) z) =
        (fun z : FT ↦ (if carrierScale h δ z.1 * scalarBracketFrequency z.2 ≤ 2
          then (carrierScale h δ z.1)⁻¹ else 0) • scalarSpatialFourier w z) ∘
          adjointTimeRebase a := by
      funext z
      simp only [Function.comp_apply, adjointTimeRebase_apply, carrierScale_adjointTimeRebase]
      rfl
    rw [he, l2_rebase]

/-- Rebasing the profile operator translates the starting angle by the slow phase
at the new origin. The constant-shift residual keeps its original norm. -/
theorem AdjointProfiles.residual_rebase (F : AdjointProfiles n T)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε a h : ℝ) (θ : Θ) (c : ℝ) (w : CT → ℂ) :
    N₂ (F.operator δ Ω ε (carrierScale h δ a) (adjointAngle Ω ε θ a)
      c (w ∘ adjointTimeRebase a)) = N₂ (F.operator δ Ω ε h θ c w) := by
  have hAngle (t : ℝ) : adjointAngle Ω ε θ (t + a) =
      adjointAngle Ω ε (adjointAngle Ω ε θ a) t := by
    unfold adjointAngle
    rw [adjoint_torus_angle_rebase T Ω ε a t, add_assoc]
  let V : CT → ℝ := fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 *
    F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x
  have hEq := scalarShiftedOperator_adjointTimeRebase a (F.B δ Ω ε h θ) (F.b δ Ω ε h θ) V c w
  have hB : (fun i ↦ F.B δ Ω ε h θ i ∘ adjointTimeRebase a) =
      F.B δ Ω ε (carrierScale h δ a) (adjointAngle Ω ε θ a) := by
    funext i x
    simp only [Function.comp_apply, adjointTimeRebase_apply, AdjointProfiles.B,
      carrierScale_adjointTimeRebase, hAngle]
    rfl
  have hb : (fun i j ↦ F.b δ Ω ε h θ i j ∘ adjointTimeRebase a) =
      F.b δ Ω ε (carrierScale h δ a) (adjointAngle Ω ε θ a) := by
    funext i j x
    simp only [Function.comp_apply, adjointTimeRebase_apply, AdjointProfiles.b,
      carrierScale_adjointTimeRebase, hAngle]
    rfl
  have hV : V ∘ adjointTimeRebase a = fun x ↦
      (carrierScale (carrierScale h δ a) δ x.1)⁻¹ ^ 2 *
        F.V₀ δ (carrierScale h δ a) x.1 +
          F.W₀ δ Ω ε (carrierScale h δ a) (adjointAngle Ω ε θ a) x := by
    funext x
    simp only [V, Function.comp_apply, adjointTimeRebase_apply, AdjointProfiles.V₀,
      AdjointProfiles.W₀, carrierScale_adjointTimeRebase, hAngle]
    rfl
  rw [hB, hb, hV] at hEq
  have hh : F.operator δ Ω ε (carrierScale h δ a) (adjointAngle Ω ε θ a) c
      (w ∘ adjointTimeRebase a) = F.operator δ Ω ε h θ c w ∘ adjointTimeRebase a := hEq
  rw [hh, l2_rebase]

private theorem l2_eq_lpNorm {X : Type*} [MeasureSpace X]
    {f : X → ℂ} (hf : AEStronglyMeasurable f volume) :
    N₂ f = lpNorm f 2 volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, scalarL2Norm,
    show ENNReal.toReal 2 = 2 by norm_num, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

private theorem l2_add_le {X : Type*} [MeasureSpace X]
    {f g : X → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    N₂ (f + g) ≤ N₂ f + N₂ g := by
  rw [l2_eq_lpNorm (hf.add hg).aestronglyMeasurable, l2_eq_lpNorm hf.aestronglyMeasurable,
    l2_eq_lpNorm hg.aestronglyMeasurable]
  exact lpNorm_add_le hf (by norm_num)

private theorem bracket_bounds {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    N₂ w ≤ adjointBracketNorm w ∧
      (∑ i, N₂ (scalarSpatialDeriv i w) ^ 2) ≤ adjointBracketNorm w ^ 2 := by
  have he := (scalarBracketFrequency_plancherel hw hc).2
  change adjointBracketNorm w ^ 2 = _ at he
  constructor
  · apply (sq_le_sq₀ (scalarL2Norm_nonneg w) (show 0 ≤ adjointBracketNorm w from scalarL2Norm_nonneg _)).mp
    rw [he]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The Euclidean spatial gradient norm on spacetime. -/
@[expose] def adjointGradientNorm (w : CT → ℂ) : ℝ :=
  Real.sqrt (∑ i, N₂ (scalarSpatialDeriv i w) ^ 2)

private theorem gradient_le_bracket {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    adjointGradientNorm w ≤ adjointBracketNorm w := by
  unfold adjointGradientNorm
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (show 0 ≤ adjointBracketNorm w from scalarL2Norm_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact (bracket_bounds hw hc).2

private theorem bracket_tendsto {w : ℕ → CT → ℂ}
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) (hc : ∀ j, HasCompactSupport (w j))
    (h₀ : Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0))
    (h₁ : Tendsto (fun j ↦ adjointGradientNorm (w j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ adjointBracketNorm (w j)) atTop (𝓝 0) := by
  have he (j : ℕ) : adjointBracketNorm (w j) =
      Real.sqrt (N₂ (w j) ^ 2 + adjointGradientNorm (w j) ^ 2) := by
    rw [adjointGradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      ← (scalarBracketFrequency_plancherel (hw j) (hc j)).2]
    exact (Real.sqrt_sq (scalarL2Norm_nonneg _)).symm
  simp_rw [he]
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero] using
    ((h₀.pow 2).add (h₁.pow 2)).sqrt

private theorem scale_smooth (h δ : ℝ) : ContDiff ℝ ∞ (carrierScale h δ) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem inverse_le_low_add_bracket {w : CT → ℂ} {H : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hpos : ∀ a, 0 < H a) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    adjointInverseScaleNorm H w ≤ adjointLowNorm H w + (1 / 2) * adjointBracketNorm w := by
  let f : CT → ℂ := fun x ↦ (H x.1)⁻¹ • w x
  let g : FT → ℂ := fun z ↦ (H z.1)⁻¹ • scalarSpatialFourier w z
  let A : Set FT := {z | H z.1 * scalarBracketFrequency z.2 ≤ 2}
  have hfs : ContDiff ℝ ∞ f :=
    (((hH.inv (fun a ↦ (hpos a).ne')).comp contDiff_fst).smul hw)
  have hfc : HasCompactSupport f := hc.smul_left (f := fun x : CT ↦ (H x.1)⁻¹)
  have hg : scalarSpatialFourier f = g := by
    funext z
    change (𝓕 (f ∘ scalarSliceMap z.1)) z.2 = (H z.1)⁻¹ • scalarSpatialFourier w z
    simp only [Real.fourier_eq', scalarSpatialFourier, f, scalarSliceMap, Function.comp_apply,
      smul_comm _ ((H z.1)⁻¹), integral_smul]
  have hgData := integral_spatialFourier_sq hfs hfc
  rw [hg] at hgData
  have hgm : Measurable g := hg ▸ measurable_scalarSpatialFourier hfs.continuous
  have hAS : MeasurableSet A := measurableSet_le
    ((hH.continuous.measurable.comp measurable_fst).mul (by
      apply Continuous.measurable
      unfold scalarBracketFrequency
      fun_prop)) measurable_const
  have hi : MemLp g 2 := (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr hgData.1
  have hsplit : g = A.indicator g + scalarComplementaryFrequency H (scalarSpatialFourier w) := by
    funext z
    by_cases hz : z ∈ A
    · have hn : ¬ 2 < H z.1 * scalarBracketFrequency z.2 := not_lt_of_ge hz
      simp [A, scalarComplementaryFrequency, g, show H z.1 * scalarBracketFrequency z.2 ≤ 2 from hz,
        hn]
    · have ht : 2 < H z.1 * scalarBracketFrequency z.2 := lt_of_not_ge hz
      simp [A, scalarComplementaryFrequency, g, show ¬ H z.1 * scalarBracketFrequency z.2 ≤ 2 from hz,
        ht]
  have hlow : N₂ (A.indicator g) = adjointLowNorm H w := by
    unfold adjointLowNorm
    congr 1
    funext z
    by_cases hz : z ∈ A
    · simp [A, g, show H z.1 * scalarBracketFrequency z.2 ≤ 2 from hz]
    · simp [A, show ¬ H z.1 * scalarBracketFrequency z.2 ≤ 2 from hz]
  obtain ⟨hhigh, hbound⟩ := scalarComplementaryFrequency_l2_le hH.continuous.measurable hpos
    (measurable_scalarSpatialFourier hw.continuous) (scalarBracketFrequency_plancherel hw hc).1
  change N₂ f ≤ _
  rw [scalarL2Norm, ← hgData.2, ← scalarL2Norm, hsplit]
  exact (l2_add_le (hi.indicator hAS.nullMeasurableSet) hhigh).trans (add_le_add hlow.le hbound)

private theorem physical_le_scale_inverse {H : ℝ → ℝ} {q : ℝ} {w : CT → ℂ}
    (hH : Continuous H) (hpos : ∀ a, 0 < H a) (hq : 0 ≤ q)
    (hsmall : ∀ x ∈ tsupport w, H x.1 ≤ q) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : N₂ w ≤ q * adjointInverseScaleNorm H w := by
  let f : CT → ℂ := fun x ↦ (H x.1)⁻¹ • w x
  have hfc : Continuous f :=
    ((hH.comp continuous_fst).inv₀ (fun x ↦ (hpos x.1).ne')).smul hw.continuous
  have hfs : HasCompactSupport f := hc.smul_left (f := fun x : CT ↦ (H x.1)⁻¹)
  have hi := integrable_sq_of_continuous_compact (hfc.const_smul q) (hfs.smul_left (f := fun _ : CT ↦ q))
  have hj := integrable_sq_of_continuous_compact hw.continuous hc
  have hb : N₂ w ≤ N₂ (q • f) := by
    rw [← sq_le_sq₀ (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _),
      scalarL2Norm_sq, scalarL2Norm_sq]
    apply integral_mono hj hi
    intro x
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hq]
    by_cases hx : w x = 0
    · rw [hx, norm_zero]
      exact mul_nonneg hq (norm_nonneg _)
    · have hb := hsmall x (subset_tsupport w hx)
      have hn : 1 ≤ q * (H x.1)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (hpos _), one_mul]
        exact hb
      simp only [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos _).le), ← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg (w x))
  rwa [l2_smul, abs_of_nonneg hq] at hb

/-- Constant-shift perturbation in spacetime. The two coefficients are the same
ones in the shift-freezing identity for transport paths. -/
theorem scalarShiftedOperator_const_sub {B : Fin n → CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (b : Fin n → Fin n → CT → ℝ) (V : CT → ℝ)
    (c d : ℝ) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) :
    scalarShiftedOperator B b V c w - scalarShiftedOperator B b V d w =
      (2 * (c - d)) • scalarTransport B w + (c ^ 2 - d ^ 2) • w := by
  have hD := differentiable_scalarTransport hB hw
  have hlin (s : ℝ) (x : CT) :
      scalarTransport B (scalarTransport B w + s • w) x =
        scalarTransport B (scalarTransport B w) x + s • scalarTransport B w x := by
    exact (scalarTransport_add_at (fun i ↦ (hB i).differentiable (by simp) x) (hD x)
      ((hw.const_smul s).differentiable (by simp) x)).trans
        (by
          change scalarTransport B _ x + scalarTransport B (s • w) x = _
          rw [scalarTransport_smul_const, Pi.smul_apply])
  funext x
  -- Only the zeroth and first transport jets survive cancellation of the common square.
  let f : ℝ → ℂ := fun t ↦ w x + t • scalarTransport B w x
  let Z : ℝ → ℂ →ₗ[ℝ] ℂ := fun _ ↦ 0
  have hf (t : ℝ) : HasDerivAt f (scalarTransport B w x) t := by
    simpa only [f, id_eq, one_smul] using
      ((hasDerivAt_id t).smul_const (scalarTransport B w x)).const_add (w x)
  have hdf : deriv f = fun _ ↦ scalarTransport B w x := funext fun t ↦ (hf t).deriv
  have hf' : DifferentiableAt ℝ (deriv f) 0 := by rw [hdf]; exact differentiableAt_const _
  have hZ : DifferentiableAt ℝ (fun t ↦ Z t (f t)) 0 := by
    simpa only [Z, LinearMap.zero_apply] using differentiableAt_const (c := (0 : ℂ))
  have hs := shifted_transport_path_operator_freeze_sub Z Z c
    (differentiableAt_const (c := d)) (fun t ↦ (hf t).differentiableAt) hf' hZ
  have hpath (s : ℝ) : shiftedTransportPathOperator Z Z (fun _ ↦ s) f 0 =
      (2 * s) • scalarTransport B w x + (s ^ 2) • w x := by
    rw [shiftedTransportPathOperator, shifted_path_operator_apply Z (differentiableAt_const _)
      (hf 0).differentiableAt hf']
    simp only [Z, hdf, f, LinearMap.zero_apply, deriv_const, zero_smul, smul_zero, add_zero, zero_add]
  rw [hpath c, hpath d] at hs
  simp only [transportPathDeriv, Z, LinearMap.zero_apply, hdf, f, zero_smul, add_zero,
    deriv_const, sub_zero] at hs
  calc
    _ = ((2 * c) • scalarTransport B w x + (c ^ 2) • w x) -
        ((2 * d) • scalarTransport B w x + (d ^ 2) • w x) := by
      simp only [scalarShiftedOperator, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
        hlin, smul_add, smul_smul]
      module
    _ = _ := hs

private theorem potential_integral_le {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {c c₁ K : ℝ}
    (hHn : Continuous (fun x : CT ↦ (H x.1)⁻¹)) (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    (hVK : ∀ a, |V₀ a| ≤ K) (hWK : ∀ x, |W₀ x| ≤ K) (hc₀ : 0 ≤ c) (hc : c ≤ c₁)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    (∫ x : CT, (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2) ≤
      (c₁ ^ 2 + K) * N₂ w ^ 2 + K * N₂ (fun x : CT ↦ (H x.1)⁻¹ • w x) ^ 2 := by
  have hi := integrable_sq_of_continuous_compact hw.continuous hwc
  have hj := integrable_sq_of_continuous_compact (hHn.smul hw.continuous)
    (hwc.smul_left (f := fun x ↦ (H x.1)⁻¹))
  have hj' : Integrable (fun x : CT ↦ (H x.1)⁻¹ ^ 2 * ‖w x‖ ^ 2) := by
    simpa only [Pi.smul_apply', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hj
  simp only [scalarL2Norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [ ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj'.const_mul _)]
  have hpot : Continuous (fun x : CT ↦
      (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2) :=
    ((continuous_const.add ((hHn.pow 2).mul (hV₀.comp continuous_fst))).add hW₀).mul
      (hw.continuous.norm.pow 2)
  apply integral_mono (hpot.integrable_of_hasCompactSupport
    (hwc.mono fun _ hx hz ↦ hx (by simp [hz]))) ((hi.const_mul _).add (hj'.const_mul _))
  intro x
  have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hVK x.1))
    (sq_nonneg (H x.1)⁻¹)
  have h2 := (le_abs_self _).trans (hWK x)
  have h3 := pow_le_pow_left₀ hc₀ hc 2
  calc
    _ ≤ (c₁ ^ 2 + K + K * (H x.1)⁻¹ ^ 2) * ‖w x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [h1, h2, h3]) (sq_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; ring

/-- Uniform unweighted time recovery from the real-energy pairing, using only
the common coefficient bounds and nonnegative bounded constant shifts. -/
theorem AdjointProfiles.transport_time_sq_le (F : AdjointProfiles n T)
    {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K c₀ c₁ : ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω ε K) (hc₀ : 0 ≤ c₀) :
    ∃ C > (0 : ℝ), ∀ h > 0, ∀ θ c, c ∈ Icc c₀ c₁ → ∀ w : CT → ℂ,
      ContDiff ℝ ∞ w → HasCompactSupport w →
      N₂ (scalarTransport (F.B δ Ω ε h θ) w) ^ 2 + N₂ (scalarTimeDeriv w) ^ 2 ≤
        C * (adjointBracketNorm w ^ 2 + adjointInverseScaleNorm (carrierScale h δ) w ^ 2 +
          N₂ (F.operator δ Ω ε h θ c w) * N₂ w) := by
  let A : ℝ := 1 + (n : ℝ) * K + c₁ ^ 2 + K
  let M : ℝ := 4 * A + 3 * K ^ 2 * ((n : ℝ) + 1)
  have hK := hF.nonneg
  have hA : 1 ≤ A := by dsimp [A]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hK, sq_nonneg c₁]
  have hM : 0 < M := by dsimp [M]; nlinarith [show 0 ≤ 3 * K ^ 2 * ((n : ℝ) + 1) by positivity]
  refine ⟨M, hM, ?_⟩
  intro h hh θ c hc w hw hwc
  let H := carrierScale h δ
  let B := F.B δ Ω ε h θ
  let b := F.b δ Ω ε h θ
  let V₀ := F.V₀ δ h
  let W₀ := F.W₀ δ Ω ε h θ
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  let P := F.operator δ Ω ε h θ c w
  let D := scalarTransport B w
  let L := adjointBracketNorm w ^ 2
  let J := adjointInverseScaleNorm H w ^ 2
  let S := N₂ P * N₂ w
  have ht : IsTest w := ⟨hw, hwc⟩
  have hB := hF.smooth_drift h hh θ
  have hb := hF.smooth_metric h hh θ
  have hH := scale_continuous h δ
  have hHp := scale_pos hh δ
  have hV₀ : Continuous V₀ := hF.continuous_rapid.comp
    (continuous_const.div (continuous_const.mul hH) (fun x ↦ (mul_pos hδ (hHp x)).ne'))
  have hW₀ := hF.continuous_slow h hh θ
  have hHn : Continuous (fun x : CT ↦ (H x.1)⁻¹) :=
    (hH.comp continuous_fst).inv₀ (fun x ↦ (hHp x.1).ne')
  have hV : Continuous V := ((hHn.pow 2).mul (hV₀.comp continuous_fst)).add hW₀
  have hshift {u : CT → ℂ} (hu : IsTest u) : IsTest (scalarTransport B u + c • u) :=
    (isTest_transport hB hu).add (hu.const_smul c)
  have hP := (hshift (hshift ht)).add (isTest_divergence hb ht)
  have hp := neg_scalarRealPairing_le (hP.1.continuous.add (hV.smul hw.continuous))
    (hP.2.add (hwc.smul_left (f := V))) hw.continuous hwc
  change -scalarRealPairing P w ≤ S at hp
  have he := scalarShiftedOperator_real_energy hB hb hH hHp hV₀ hW₀ hw hwc c
  have hs := integral_scalar_spatial_energy_le hK (fun i j ↦ (hb i j).continuous)
    (hF.metric_bound h hh θ) ht
  have hv := potential_integral_le hHn hV₀ hW₀
    (fun a ↦ hF.rapid_bound (1 / (δ * H a))) (hF.slow_bound h hh θ) (hc₀.trans hc.1) hc.2 hw hwc
  change _ ≤ (c₁ ^ 2 + K) * N₂ w ^ 2 + K * J at hv
  have hl := bracket_bounds hw hwc
  have hl₀ : N₂ w ^ 2 ≤ L := pow_le_pow_left₀ (scalarL2Norm_nonneg _) hl.1 2
  have hL := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ (n : ℝ) * K by positivity)
  have hW := mul_le_mul_of_nonneg_left hl₀ (show 0 ≤ c₁ ^ 2 + K by positivity)
  have hDL := mul_le_mul_of_nonneg_right (show (n : ℝ) * K + c₁ ^ 2 + K ≤ A by
    dsimp [A]; linarith) (sq_nonneg (adjointBracketNorm w))
  have hDJ := mul_le_mul_of_nonneg_right (show K ≤ A by
    dsimp [A]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hK, sq_nonneg c₁])
    (show 0 ≤ J from sq_nonneg _)
  have hDS := mul_le_mul_of_nonneg_right hA
    (show 0 ≤ S from mul_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _))
  have hD : N₂ D ^ 2 ≤ A * (L + J + S) := by
    change scalarRealPairing P w = -N₂ D ^ 2 + _ + _ at he
    change (n : ℝ) * K * _ ≤ (n : ℝ) * K * L at hL
    change (c₁ ^ 2 + K) * N₂ w ^ 2 ≤ (c₁ ^ 2 + K) * L at hW
    change ((n : ℝ) * K + c₁ ^ 2 + K) * L ≤ A * L at hDL
    linarith only [he, hp, hs, hv, hL, hW, hDL, hDJ, hDS]
  have htime := scalar_time_sq_le hB (hF.drift_bound h hh θ) (hF.divergence_bound h hh θ) ht
  have hg' := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ 3 * K ^ 2 * (n : ℝ) by positivity)
  have hw' := mul_le_mul_of_nonneg_left hl₀ (show 0 ≤ 3 * K ^ 2 by positivity)
  have hsum : L ≤ L + J + S := by
    have hj : 0 ≤ J := sq_nonneg _
    have hs' : 0 ≤ S := mul_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)
    linarith only [hj, hs']
  have hsum' := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 3 * K ^ 2 * ((n : ℝ) + 1) by positivity)
  change N₂ D ^ 2 + N₂ (scalarTimeDeriv w) ^ 2 ≤ M * (L + J + S)
  change N₂ (scalarTimeDeriv w) ^ 2 ≤ 3 * N₂ D ^ 2 + _ + _ at htime
  change _ ≤ 3 * K ^ 2 * (n : ℝ) * L at hg'
  dsimp only [M]
  linarith only [htime, hD, hg', hw', hsum']

private theorem residual_smul (F : AdjointProfiles n T) (δ : ℝ) (Ω : Fin 2 → ℝ)
    (ε h : ℝ) (θ : Θ) (c t : ℝ) (w : CT → ℂ) :
    N₂ (F.operator δ Ω ε h θ c (t • w)) = |t| * N₂ (F.operator δ Ω ε h θ c w) := by
  rw [AdjointProfiles.operator, scalarShiftedOperator_smul_const, l2_smul]
  rfl

/-- The basic spatial estimate from the low-frequency limit of Corollary 8.4 and the gradient limit
of Proposition 8.1. The latter accepts a sequence of arbitrary starting angles. -/
theorem AdjointProfiles.bracket_coercivity_of_sequential
    (F : AdjointProfiles n T) (δ : ℝ) (Ω : Fin 2 → ℝ) (ε : ℝ)
    (U : Set (Fin n → ℝ)) (θ₀ : Θ) (c₀ : ℝ)
    (low : ∀ (h : ℕ → ℝ) (w : ℕ → CT → ℂ), (∀ j, 0 < h j) →
      Tendsto h atTop (𝓝 0) → (∀ j, IsAdjointTest U (w j)) →
      (∃ M : ℝ, ∀ j, N₂ (w j) + adjointGradientNorm (w j) ≤ M) →
      Tendsto (fun j ↦ N₂ (F.operator δ Ω ε (h j) θ₀ c₀ (w j))) atTop (𝓝 0) →
      Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0))
    (high : ∀ (h : ℕ → ℝ) (θ : ℕ → Θ) (w : ℕ → CT → ℂ), (∀ j, 0 < h j) →
      Tendsto h atTop (𝓝 0) → (∀ j, IsAdjointTest U (w j)) →
      (∃ M : ℝ, ∀ j, N₂ (w j) + adjointGradientNorm (w j) ≤ M) →
      Tendsto (fun j ↦ N₂ (F.operator δ Ω ε (h j) (θ j) c₀ (w j))) atTop (𝓝 0) →
      Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0) →
      Tendsto (fun j ↦ adjointGradientNorm (w j)) atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < η → ∀ w : CT → ℂ,
      IsAdjointTest U w → adjointBracketNorm w ≤ C * N₂ (F.operator δ Ω ε h θ₀ c₀ w) := by
  by_contra hfail
  obtain ⟨h, p, w, hp⟩ := exists_normalized_counterexample_seq
    (eligible := fun h k w ↦ k = h ∧ IsAdjointTest U w)
    (L := fun _ ↦ adjointBracketNorm)
    (R := fun k w ↦ N₂ (F.operator δ Ω ε k θ₀ c₀ w))
    (fun _ _ _ t hw _ ↦ ⟨hw.1, adjointTest_smul hw.2 t⟩)
    (fun _ w t ht ↦ by rw [bracket_smul, abs_of_pos ht])
    (fun k w t ht ↦ by rw [residual_smul, abs_of_pos ht]) (fun _ _ ↦ scalarL2Norm_nonneg _)
    (fun he ↦ by
      apply hfail
      obtain ⟨η, hη, C, hC, he⟩ := he
      exact ⟨η, hη, C, hC, fun h hh hηw w hw ↦ he h hh hηw h w ⟨rfl, hw⟩⟩)
  have hh (j : ℕ) := (hp j).1
  have ht := tendsto_zero_of_le (fun j ↦ (hh j).le) (fun j ↦ (hp j).2.1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hw (j : ℕ) := (hp j).2.2.1.2
  have hnorm (j : ℕ) := (hp j).2.2.2.1
  have hr := tendsto_zero_of_le (fun j ↦ scalarL2Norm_nonneg (F.operator δ Ω ε (h j) θ₀ c₀ (w j)))
    (fun j ↦ by
      have hr := (hp j).2.2.2.2.le
      rw [(hp j).2.2.1.1] at hr
      exact hr) tendsto_one_div_add_atTop_nhds_zero_nat
  have hbounded : ∃ M : ℝ, ∀ j, N₂ (w j) + adjointGradientNorm (w j) ≤ M := by
    refine ⟨2, fun j ↦ ?_⟩
    have hs := add_le_add (bracket_bounds (hw j).1 (hw j).2.1).1
      (gradient_le_bracket (hw j).1 (hw j).2.1)
    simpa only [hnorm, one_add_one_eq_two] using hs
  have hlow := low h w hh ht hw hbounded hr
  have hhigh := high h (fun _ ↦ θ₀) w hh ht hw hbounded hr hlow
  have hbracket := bracket_tendsto (fun j ↦ (hw j).1) (fun j ↦ (hw j).2.1) hlow hhigh
  simp only [hnorm] at hbracket
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hbracket)

private theorem residual_const_le (F : AdjointProfiles n T)
    {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K h : ℝ} {θ : Θ}
    (hF : F.EnergyBounds δ Ω ε K) (hh : 0 < h) (hδ : 0 < δ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (c d : ℝ) :
    N₂ (F.operator δ Ω ε h θ c w) ≤ N₂ (F.operator δ Ω ε h θ d w) +
      |c - d| * (2 * N₂ (scalarTransport (F.B δ Ω ε h θ) w) + |c + d| * N₂ w) := by
  let B := F.B δ Ω ε h θ
  let V : CT → ℝ := fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 +
    F.W₀ δ Ω ε h θ x
  let D := scalarTransport B w
  have ht : IsTest w := ⟨hw, hwc⟩
  have hB := hF.smooth_drift h hh θ
  have hD := isTest_transport hB ht
  have hV₀ : Continuous (F.V₀ δ h) := hF.continuous_rapid.comp
    (continuous_const.div (continuous_const.mul (scale_continuous h δ))
      (fun x ↦ (mul_pos hδ (scale_pos hh δ x)).ne'))
  have hV : Continuous V := ((((scale_continuous h δ).comp continuous_fst).inv₀
    (fun x ↦ (scale_pos hh δ x.1).ne')).pow 2).mul (hV₀.comp continuous_fst)
      |>.add (hF.continuous_slow h hh θ)
  have hshift {u : CT → ℂ} (hu : IsTest u) : IsTest (scalarTransport B u + d • u) :=
    (isTest_transport hB hu).add (hu.const_smul d)
  have hP := (hshift (hshift ht)).add (isTest_divergence (hF.smooth_metric h hh θ) ht)
  have hPd : MemLp (F.operator δ Ω ε h θ d w) 2 :=
    memLp_of_continuous_compact (hP.1.continuous.add (hV.smul hw.continuous))
      (hP.2.add (hwc.smul_left (f := V)))
  have hsub : F.operator δ Ω ε h θ c w = F.operator δ Ω ε h θ d w +
      ((2 * (c - d)) • D + (c ^ 2 - d ^ 2) • w) := by
    rw [← scalarShiftedOperator_const_sub hB (F.b δ Ω ε h θ) V c d hw]
    change _ = F.operator δ Ω ε h θ d w + (F.operator δ Ω ε h θ c w -
      F.operator δ Ω ε h θ d w)
    abel
  have hu := (memLp_of_continuous_compact hD.1.continuous hD.2).const_smul (2 * (c - d))
  have hv := (memLp_of_continuous_compact hw.continuous hwc).const_smul (c ^ 2 - d ^ 2)
  rw [hsub]
  refine (l2_add_le hPd (hu.add hv)).trans (add_le_add_right ((l2_add_le hu hv).trans_eq ?_) _)
  rw [l2_smul, l2_smul, show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The constant large-shift estimate from the sequential gradient limit of Proposition 8.1.
Smallness is required only on the test support, and the residual limit input is uniform over
sequences of starting angles. -/
theorem AdjointProfiles.large_coercivity_of_sequential
    (F : AdjointProfiles n T) {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K c₀ c₁ : ℝ}
    (U : Set (Fin n → ℝ)) (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω ε K)
    (hc₀ : 3 / 4 ≤ c₀)
    (high : ∀ c ∈ Icc c₀ c₁, ∀ (h : ℕ → ℝ) (θ : ℕ → Θ) (w : ℕ → CT → ℂ),
      (∀ j, 0 < h j) → Tendsto h atTop (𝓝 0) → (∀ j, IsAdjointTest U (w j)) →
      (∃ M : ℝ, ∀ j, N₂ (w j) + adjointGradientNorm (w j) ≤ M) →
      Tendsto (fun j ↦ N₂ (F.operator δ Ω ε (h j) (θ j) c (w j))) atTop (𝓝 0) →
      Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0) →
      Tendsto (fun j ↦ adjointGradientNorm (w j)) atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h > 0, ∀ θ c, c ∈ Icc c₀ c₁ → ∀ w : CT → ℂ,
      IsAdjointTest U w → (∀ x ∈ tsupport w, carrierScale h δ x.1 < η) →
      adjointLargeNorm (carrierScale h δ) w ≤
        C * (N₂ (F.operator δ Ω ε h θ c w) + adjointLowNorm (carrierScale h δ) w) := by
  by_contra hfail
  let I := ℝ × Θ × ℝ
  let eligible (q : ℝ) (i : I) (w : CT → ℂ) :=
    0 < i.1 ∧ i.2.2 ∈ Icc c₀ c₁ ∧ IsAdjointTest U w ∧
      ∀ x ∈ tsupport w, carrierScale i.1 δ x.1 < q
  let L (i : I) (w : CT → ℂ) := adjointLargeNorm (carrierScale i.1 δ) w
  let R (i : I) (w : CT → ℂ) :=
    N₂ (F.operator δ Ω ε i.1 i.2.1 i.2.2 w) + adjointLowNorm (carrierScale i.1 δ) w
  obtain ⟨q, i, w, hs⟩ := exists_normalized_counterexample_seq (eligible := eligible) (L := L) (R := R)
    (fun _ _ w t hw _ ↦ ⟨hw.1, hw.2.1, adjointTest_smul hw.2.2.1 t, fun x hx ↦
      hw.2.2.2 x (tsupport_smul_subset_right (fun _ : CT ↦ t) w hx)⟩)
    (fun _ _ _ ht ↦ by simp only [L, large_smul, abs_of_pos ht])
    (fun _ _ _ ht ↦ by simp only [R, residual_smul, low_smul, abs_of_pos ht, mul_add])
    (fun _ _ ↦ add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _))
    (fun he ↦ by
      apply hfail
      obtain ⟨η, hη, C, hC, he⟩ := he
      refine ⟨η, hη, C, hC, fun h hh θ c hc w hw hs ↦ ?_⟩
      obtain ⟨q, hq, hqη, hsupport⟩ : ∃ q : ℝ, 0 < q ∧ q < η ∧
          ∀ x ∈ tsupport w, carrierScale h δ x.1 < q := by
        by_cases hn : (tsupport w).Nonempty
        · obtain ⟨x, hx, hmax⟩ := hw.2.1.exists_isMaxOn hn
            (show Continuous (fun x : CT ↦ carrierScale h δ x.1) from
              (scale_continuous h δ).comp continuous_fst).continuousOn
          obtain ⟨q, hq, hqη⟩ := exists_between (hs x hx)
          exact ⟨q, (scale_pos hh δ x.1).trans hq, hqη, fun y hy ↦ (hmax hy).trans_lt hq⟩
        · obtain ⟨q, hq, hqη⟩ := exists_between hη
          exact ⟨q, hq, hqη, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
      exact he q hq hqη (h, θ, c) w ⟨hh, hc, hw, hsupport⟩)
  have hrebased (j : ℕ) : ∃ h θ v, 0 < h ∧ h < 2 * q j ∧ IsAdjointTest U v ∧
      adjointLargeNorm (carrierScale h δ) v = 1 ∧
      N₂ (F.operator δ Ω ε h θ (i j).2.2 v) + adjointLowNorm (carrierScale h δ) v <
        1 / ((j : ℝ) + 1) := by
    obtain ⟨hq, _, htest, hL, hR⟩ := hs j
    obtain ⟨hh, _, hw, hsmall⟩ := htest
    have hn : (tsupport (w j)).Nonempty := by
      by_contra hz
      have hwz : w j = 0 := by
        funext x
        by_contra hx
        exact hz ⟨x, subset_tsupport (w j) hx⟩
      rw [hwz] at hL
      simp [L, adjointLargeNorm, adjointBracketNorm, adjointInverseScaleNorm, scalarTimeDeriv,
        scalarSpatialFourier, scalarL2Norm, Real.fourier_eq'] at hL
    obtain ⟨a, _, ha, hscale⟩ := exists_adjointTimeRebase_scale_lt_two_sSup hh hδ hw.2.1 hn
      (fun x hx ↦ (hw.2.2 x hx).1)
    obtain ⟨hv, hLv, hlowv, _⟩ := adjoint_test_rebase hw ha
    have hsup : sSup ((fun x : CT ↦ carrierScale (i j).1 δ x.1) '' tsupport (w j)) ≤ q j :=
      csSup_le (hn.image _) (fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact (hsmall x hx).le)
    refine ⟨carrierScale (i j).1 δ a, adjointAngle Ω ε (i j).2.1 a, w j ∘ adjointTimeRebase a,
      scale_pos hh δ a, hscale.trans_le (mul_le_mul_of_nonneg_left hsup (by norm_num)), hv,
      hLv.trans hL, ?_⟩
    rw [F.residual_rebase, hlowv]
    exact hR
  choose h θ v hv using hrebased
  have hq : Tendsto q atTop (𝓝 0) := tendsto_zero_of_le (fun j ↦ (hs j).1.le)
    (fun j ↦ (hs j).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto h atTop (𝓝 0) := tendsto_zero_of_le (fun j ↦ (hv j).1.le)
    (fun j ↦ (hv j).2.1.le) (by simpa only [mul_zero] using hq.const_mul 2)
  obtain ⟨c, hc, σ, hσ, hσc⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j ↦ (i j).2.2) (fun j ↦ (hs j).2.2.1.2.1)
  let B (j : ℕ) := adjointBracketNorm (v (σ j))
  let J (j : ℕ) := adjointInverseScaleNorm (carrierScale (h (σ j)) δ) (v (σ j))
  let W (j : ℕ) := N₂ (v (σ j))
  let D (j : ℕ) := N₂ (scalarTransport (F.B δ Ω ε (h (σ j)) (θ (σ j))) (v (σ j)))
  let A (j : ℕ) := N₂ (scalarTimeDeriv (v (σ j)))
  let P (j : ℕ) := N₂ (F.operator δ Ω ε (h (σ j)) (θ (σ j)) (i (σ j)).2.2 (v (σ j)))
  let Q (j : ℕ) := N₂ (F.operator δ Ω ε (h (σ j)) (θ (σ j)) c (v (σ j)))
  let S (j : ℕ) := adjointLowNorm (carrierScale (h (σ j)) δ) (v (σ j))
  have test (j : ℕ) := (hv (σ j)).2.2.1
  have hnorm (j : ℕ) : B j + A j + J j = 1 := (hv (σ j)).2.2.2.1
  have hB (j : ℕ) : B j ≤ 1 := by
    have ha : 0 ≤ A j := scalarL2Norm_nonneg _
    have hj : 0 ≤ J j := scalarL2Norm_nonneg _
    linarith only [hnorm j, ha, hj]
  have hJ (j : ℕ) : J j ≤ 1 := by
    have hb : 0 ≤ B j := scalarL2Norm_nonneg _
    have ha : 0 ≤ A j := scalarL2Norm_nonneg _
    linarith only [hnorm j, hb, ha]
  have hW (j : ℕ) : W j ≤ 1 :=
    (bracket_bounds (test j).1 (test j).2.1).1.trans (hB j)
  have hP (j : ℕ) : P j ≤ 1 := by
    have hp := (hv (σ j)).2.2.2.2
    change P j + S j < _ at hp
    have hs₀ : 0 ≤ S j := scalarL2Norm_nonneg _
    have he : 1 / ((σ j : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (σ j)]
    linarith only [hp, hs₀, he]
  have hsmallR : Tendsto (fun j ↦ 1 / ((σ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have hPt : Tendsto P atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun j ↦ le_trans (le_add_of_nonneg_right (scalarL2Norm_nonneg _)) (hv (σ j)).2.2.2.2.le)
    hsmallR
  have hSt : Tendsto S atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun j ↦ le_trans (le_add_of_nonneg_left (scalarL2Norm_nonneg _)) (hv (σ j)).2.2.2.2.le)
    hsmallR
  obtain ⟨C, hC, henergy⟩ := F.transport_time_sq_le hδ hF (c₁ := c₁)
    (show 0 ≤ c₀ by linarith only [hc₀])
  have hD (j : ℕ) : D j ≤ Real.sqrt (3 * C) := by
    have he := henergy (h (σ j)) (hv (σ j)).1 (θ (σ j)) (i (σ j)).2.2
      (hs (σ j)).2.2.1.2.1 (v (σ j)) (test j).1 (test j).2.1
    change D j ^ 2 + A j ^ 2 ≤ C * (B j ^ 2 + J j ^ 2 + P j * W j) at he
    have hb := pow_le_pow_left₀ (show 0 ≤ B j from scalarL2Norm_nonneg _) (hB j) 2
    have hj := pow_le_pow_left₀ (show 0 ≤ J j from scalarL2Norm_nonneg _) (hJ j) 2
    have hp := mul_le_mul (hP j) (hW j) (show 0 ≤ W j from scalarL2Norm_nonneg _) zero_le_one
    have hu := mul_le_mul_of_nonneg_left
      (show B j ^ 2 + J j ^ 2 + P j * W j ≤ 3 by linarith only [hb, hj, hp]) hC.le
    apply (sq_le_sq₀ (show 0 ≤ D j from scalarL2Norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith only [he, hu, sq_nonneg (A j)]
  have hQt : Tendsto Q atTop (𝓝 0) := by
    have hc_sum (j : ℕ) : |c + (i (σ j)).2.2| ≤ 2 * c₁ := by
      have hi := (hs (σ j)).2.2.1.2.1
      rw [abs_of_nonneg (add_nonneg (by linarith [hc.1]) (by linarith [hi.1]))]
      linarith only [hc.2, hi.2]
    have hc₁ : 0 ≤ c₁ := by linarith [hc.1, hc.2]
    have hbound (j : ℕ) : Q j ≤ P j + |c - (i (σ j)).2.2| *
        (2 * Real.sqrt (3 * C) + 2 * c₁) := by
      have he := residual_const_le F (θ := θ (σ j)) hF (hv (σ j)).1 hδ (test j).1 (test j).2.1 c (i (σ j)).2.2
      change Q j ≤ P j + |c - (i (σ j)).2.2| * (2 * D j + |c + (i (σ j)).2.2| * W j) at he
      refine he.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
      have hz : |c + (i (σ j)).2.2| * W j ≤ 2 * c₁ := by
        have hk : 0 ≤ 2 * c₁ := by positivity
        simpa only [mul_one] using
          mul_le_mul (hc_sum j) (hW j) (show 0 ≤ W j from scalarL2Norm_nonneg _) hk
      exact add_le_add (mul_le_mul_of_nonneg_left (hD j) (by norm_num)) hz
    have hdiff : Tendsto (fun j ↦ |c - (i (σ j)).2.2|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, abs_zero] using
        ((tendsto_const_nhds (x := c)).sub hσc).abs
    exact tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) hbound
      (by simpa only [zero_mul, add_zero] using hPt.add (hdiff.mul_const _))
  have hWt : Tendsto W atTop (𝓝 0) := by
    have hb (j : ℕ) : W j ≤ h (σ j) := by
      have ht := physical_le_scale_inverse (scale_continuous (h (σ j)) δ)
        (scale_pos (hv (σ j)).1 δ) (hv (σ j)).1.le
        (fun x hx ↦ (carrierScale_mem_Icc (hv (σ j)).1.le hδ.le ((test j).2.2 x hx).1.le).2)
        (test j).1 (test j).2.1
      exact ht.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hJ j) (hv (σ j)).1.le)
    exact tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) hb (hh.comp hσ.tendsto_atTop)
  have hg := high c hc (h ∘ σ) (θ ∘ σ) (v ∘ σ) (fun j ↦ (hv (σ j)).1)
    (hh.comp hσ.tendsto_atTop) test
    ⟨2, fun j ↦ by
      have hg := (gradient_le_bracket (test j).1 (test j).2.1).trans (hB j)
      change W j + adjointGradientNorm (v (σ j)) ≤ 2
      linarith only [hg, hW j]⟩ hQt hWt
  have hBt : Tendsto B atTop (𝓝 0) :=
    bracket_tendsto (fun j ↦ (test j).1) (fun j ↦ (test j).2.1) hWt hg
  have hJt : Tendsto J atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun j ↦ inverse_le_low_add_bracket (scale_smooth _ _) (scale_pos (hv (σ j)).1 δ)
      (test j).1 (test j).2.1)
    (by simpa only [mul_zero, add_zero] using hSt.add (hBt.const_mul (1 / 2)))
  have hAt : Tendsto A atTop (𝓝 0) := by
    have ht (j : ℕ) : A j ≤ Real.sqrt (C * (B j ^ 2 + J j ^ 2 + Q j * W j)) := by
      have he := henergy (h (σ j)) (hv (σ j)).1 (θ (σ j)) c hc (v (σ j))
        (test j).1 (test j).2.1
      change D j ^ 2 + A j ^ 2 ≤ C * (B j ^ 2 + J j ^ 2 + Q j * W j) at he
      apply (sq_le_sq₀ (show 0 ≤ A j from scalarL2Norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) he)]
      exact (le_add_of_nonneg_left (sq_nonneg (D j))).trans he
    exact tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) ht (by
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, mul_zero, Real.sqrt_zero] using
        ((((hBt.pow 2).add (hJt.pow 2)).add (hQt.mul hWt)).const_mul C).sqrt)
  have hsum := (hBt.add hAt).add hJt
  simp only [hnorm, add_zero] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum)

private theorem l2_mono {X : Type*} [MeasureSpace X] {f g : X → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : MemLp g 2) (hle : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    MemLp f 2 ∧ N₂ f ≤ N₂ g := by
  have hf' := hg.mono hf (Eventually.of_forall hle)
  have hg' := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hf'' := (memLp_two_iff_integrable_sq_norm hf).mp hf'
  exact ⟨hf', Real.sqrt_le_sqrt (integral_mono hf'' hg' fun x ↦
    pow_le_pow_left₀ (norm_nonneg _) (hle x) 2)⟩

private theorem norm_spatialDrift_le {B : Fin n → CT → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBK : ∀ i x, |B i x| ≤ K)
    (hdiv : ∀ x, |(∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2| ≤ K)
    {w : CT → ℂ} (hw : IsTest w) :
    N₂ (scalarTransport B w - scalarTimeDeriv w) ≤ ((n : ℝ) + 1) * K * adjointBracketNorm w := by
  let U (i : Fin n) := B i • scalarSpatialDeriv i w
  let V : CT → ℂ := fun x ↦ ((∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) • w x
  have hU (i : Fin n) : IsTest (U i) := (hw.direction _).smul (hB i)
  have hV : IsTest V := hw.smul (show ContDiff ℝ ∞ (fun x : CT ↦
      (∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) from
    (ContDiff.sum fun i _ ↦
      ((hB i).fderiv_right (by simp)).clm_apply contDiff_const).div_const _)
  have hrep : scalarTransport B w - scalarTimeDeriv w = (∑ i, U i) + V := by
    funext x
    have he := scalarTransport_apply (fun i ↦ (hB i).differentiable (by simp) x)
      (hw.1.differentiable (by simp) x)
    simp only [Pi.sub_apply, he, Pi.add_apply, U, V, Finset.sum_apply, Pi.smul_apply', scalarTimeDeriv, scalarSpatialDeriv]
    abel
  have hL {u : CT → ℂ} (hu : IsTest u) := memLp_of_continuous_compact hu.1.continuous hu.2
  have hsumLp : MemLp (∑ i, U i) 2 := memLp_finsetSum' _ (fun i _ ↦ hL (hU i))
  have hsum : N₂ (∑ i, U i) ≤ ∑ i, N₂ (U i) := by
    rw [l2_eq_lpNorm hsumLp.aestronglyMeasurable]
    simpa only [l2_eq_lpNorm (hL (hU _)).aestronglyMeasurable] using
      (lpNorm_sum_le (fun i _ ↦ hL (hU i)) (by norm_num : (1 : ENNReal) ≤ 2))
  have hdom {u v : CT → ℂ} {k : CT → ℝ} (hu : IsTest u) (hv : IsTest v)
      (he : ∀ x, u x = k x • v x) (hk : ∀ x, |k x| ≤ K) : N₂ u ≤ K * N₂ v := by
    have hm := l2_mono hu.1.continuous.aestronglyMeasurable ((hL hv).const_smul K)
      (fun x ↦ by
        rw [he x, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hK]
        exact mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _))
    simpa only [l2_smul, abs_of_nonneg hK] using hm.2
  have hBnd (i : Fin n) : N₂ (scalarSpatialDeriv i w) ≤ adjointBracketNorm w := by
    apply (sq_le_sq₀ (scalarL2Norm_nonneg _) (show 0 ≤ adjointBracketNorm w from scalarL2Norm_nonneg _)).mp
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (N₂ (scalarSpatialDeriv j w)))
      (Finset.mem_univ i)).trans (bracket_bounds hw.1 hw.2).2
  have hs : (∑ i, N₂ (U i)) ≤ (n : ℝ) * (K * adjointBracketNorm w) := by
    calc
      _ ≤ ∑ _i : Fin n, K * adjointBracketNorm w := Finset.sum_le_sum fun i _ ↦
        (hdom (hU i) (hw.direction _) (fun _ ↦ rfl) (hBK i)).trans
          (mul_le_mul_of_nonneg_left (hBnd i) hK)
      _ = _ := by simp
  have hv : N₂ V ≤ K * adjointBracketNorm w :=
    (hdom hV hw (fun _ ↦ rfl) hdiv).trans
      (mul_le_mul_of_nonneg_left (bracket_bounds hw.1 hw.2).1 hK)
  rw [hrep]
  exact (l2_add_le hsumLp (hL hV)).trans
    ((add_le_add (hsum.trans hs) hv).trans_eq (by ring))

/-- The norm of `h q₀ D w` in step 1 of the proof of Theorem 5 (`q₀` is the multiplier of Lemma
8.2), in physical Fourier coordinates. -/
@[expose] def adjointCarrierTransportNorm (H : ℝ → ℝ) (B : Fin n → CT → ℝ) (w : CT → ℂ) : ℝ :=
  N₂ (fun z : FT ↦ carrierR (H z.1) ((2 * Real.pi) • z.2) •
    scalarSpatialFourier (scalarTransport B w) z)

private theorem bracket_frequency_eq (ξ : EuclideanSpace ℝ (Fin n)) :
    japaneseBracket ((2 * Real.pi) • ξ) = scalarBracketFrequency ξ := by
  simp only [japaneseBracket, scalarBracketFrequency, norm_smul, Real.norm_of_nonneg
    (show 0 ≤ 2 * Real.pi by positivity), mul_pow]

private theorem scalarFourier_add {u v : CT → ℂ} (hu : IsTest u) (hv : IsTest v) :
    scalarSpatialFourier (u + v) = scalarSpatialFourier u + scalarSpatialFourier v := by
  funext z
  have hs (f : CT → ℂ) (hf : IsTest f) : Integrable (f ∘ scalarSliceMap z.1) :=
    (hf.1.continuous.comp (contDiff_scalarSliceMap z.1).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_scalarSlice f hf.2 z.1)
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, Pi.add_apply, smul_add]
  apply integral_add
  · exact (hs u hu).bdd_smul 1 (by fun_prop)
      (Eventually.of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  · exact (hs v hv).bdd_smul 1 (by fun_prop)
      (Eventually.of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le)

/-- The weighted time derivative is recovered from the norm of `h q₀ D w` (step 1 of the proof of
Theorem 5) and the spatial bracket norm, using saturation and the bounded spatial drift. -/
theorem adjointTruncatedTimeNorm_le {H : ℝ → ℝ} (hH : Continuous H) (hHp : ∀ a, 0 < H a)
    {B : Fin n → CT → ℝ} {K : ℝ} (hK : 0 ≤ K) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBK : ∀ i x, |B i x| ≤ K)
    (hdiv : ∀ x, |(∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2| ≤ K)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    adjointTruncatedTimeNorm H w ≤
      Real.sqrt 2 * adjointCarrierTransportNorm H B w + ((n : ℝ) + 1) * K * adjointBracketNorm w := by
  let D := scalarTransport B w
  let v := scalarTimeDeriv w - D
  let r : FT → ℝ := fun z ↦ min 1 (H z.1 * scalarBracketFrequency z.2)
  let R : FT → ℝ := fun z ↦ carrierR (H z.1) ((2 * Real.pi) • z.2)
  let f (u : CT → ℂ) : FT → ℂ := fun z ↦ r z • scalarSpatialFourier u z
  let g : FT → ℂ := fun z ↦ R z • scalarSpatialFourier D z
  have ht : IsTest w := ⟨hw, hwc⟩
  have hD : IsTest D := isTest_transport hB ht
  have hv : IsTest v := (ht.direction _).add hD.neg
  have hr : Continuous r := continuous_const.min ((hH.comp continuous_fst).mul (by
    unfold scalarBracketFrequency
    fun_prop))
  have hR : Continuous R := by
    unfold R carrierR carrierQ japaneseBracket
    have hb : Continuous (fun z : FT ↦ √(1 + ‖(2 * Real.pi) • z.2‖ ^ 2)) := by fun_prop
    have hz := (hH.comp continuous_fst).mul hb
    exact (hH.comp continuous_fst).mul
      (hb.div ((continuous_const.add (hz.pow 2)).sqrt) (fun z ↦ (Real.sqrt_pos.2
        (by positivity : 0 < 1 + (H z.1 * √(1 + ‖(2 * Real.pi) • z.2‖ ^ 2)) ^ 2)).ne'))
  have hr₀ (z : FT) : 0 ≤ r z :=
    le_min zero_le_one (mul_nonneg (hHp _).le (Real.sqrt_nonneg _))
  have hcmp (z : FT) : r z ≤ Real.sqrt 2 * R z ∧ R z ≤ r z := by
    have he := carrierR_compare (hHp z.1).le ((2 * Real.pi) • z.2)
    rwa [bracket_frequency_eq] at he
  have hR₀ (z : FT) : 0 ≤ R z := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact nonneg_of_mul_nonneg_right ((hr₀ z).trans (hcmp z).1) hs
  have hFourier {u : CT → ℂ} (hu : IsTest u) : MemLp (scalarSpatialFourier u) 2 :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_scalarSpatialFourier hu.1.continuous).aestronglyMeasurable).mpr
      (integral_spatialFourier_sq hu.1 hu.2).1
  have hge : MemLp g 2 := (l2_mono
    (hR.measurable.smul (measurable_scalarSpatialFourier hD.1.continuous)).aestronglyMeasurable
    (hFourier hD) (fun z ↦ by
      change ‖R z • scalarSpatialFourier D z‖ ≤ _
      rw [norm_smul,
        Real.norm_of_nonneg (hR₀ z)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((hcmp z).2.trans (min_le_left _ _)) (norm_nonneg (scalarSpatialFourier D z)))).1
  have hd := l2_mono
    (hr.measurable.smul (measurable_scalarSpatialFourier hD.1.continuous)).aestronglyMeasurable
    (hge.const_smul (Real.sqrt 2)) (fun z ↦ by
      show ‖r z • scalarSpatialFourier D z‖ ≤ ‖Real.sqrt 2 • g z‖
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr₀ z),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), show g z = R z • scalarSpatialFourier D z from rfl,
        norm_smul, Real.norm_of_nonneg (hR₀ z), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcmp z).1 (norm_nonneg _))
  have hve := l2_mono
    (hr.measurable.smul (measurable_scalarSpatialFourier hv.1.continuous)).aestronglyMeasurable
    (hFourier hv) (fun z ↦ by
      show ‖r z • scalarSpatialFourier v z‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hr₀ z)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (min_le_left 1 _) (norm_nonneg (scalarSpatialFourier v z)))
  have hf : f (scalarTimeDeriv w) = f D + f v := by
    have he : scalarTimeDeriv w = D + v := by dsimp [v]; abel
    funext z
    simp only [f, he, scalarFourier_add hD hv, Pi.add_apply, smul_add]
  have hvnorm : N₂ v = N₂ (D - scalarTimeDeriv w) := by
    rw [show v = (-1 : ℝ) • (D - scalarTimeDeriv w) by dsimp [v]; module,
      l2_smul, abs_neg, abs_one, one_mul]
  have hfv : N₂ (scalarSpatialFourier v) = N₂ v := by
    simp only [scalarL2Norm, (integral_spatialFourier_sq hv.1 hv.2).2]
  change N₂ (f (scalarTimeDeriv w)) ≤ Real.sqrt 2 * N₂ g + _
  rw [hf]
  exact (l2_add_le hd.1 hve.1).trans (add_le_add
    (by simpa only [l2_smul, abs_of_nonneg (Real.sqrt_nonneg _)] using hd.2)
    (hve.2.trans (hfv.trans_le (hvnorm.trans_le (norm_spatialDrift_le hK hB hBK hdiv ht)))))

/-- The full basic adjoint estimate follows from the spatial coercivity and the homogeneous bound
for `h q₀ D w` in step 1 of the proof of Theorem 5. -/
theorem AdjointProfiles.basic_coercivity_of_bracket_and_carrier
    (F : AdjointProfiles n T) {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K c₀ : ℝ}
    (hF : F.EnergyBounds δ Ω ε K) (U : Set (Fin n → ℝ)) (θ₀ : Θ)
    (spatial : ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < η → ∀ w : CT → ℂ,
      IsAdjointTest U w → adjointBracketNorm w ≤ C * N₂ (F.operator δ Ω ε h θ₀ c₀ w))
    (carrier : ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < η → ∀ w : CT → ℂ,
      IsAdjointTest U w → adjointCarrierTransportNorm (carrierScale h δ) (F.B δ Ω ε h θ₀) w ≤
        C * (adjointBracketNorm w + N₂ (F.operator δ Ω ε h θ₀ c₀ w))) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < η → ∀ w : CT → ℂ,
      IsAdjointTest U w → adjointBracketNorm w + adjointTruncatedTimeNorm (carrierScale h δ) w ≤
        C * N₂ (F.operator δ Ω ε h θ₀ c₀ w) := by
  obtain ⟨η₁, hη₁, C₁, hC₁, spatial⟩ := spatial
  obtain ⟨η₂, hη₂, C₂, hC₂, carrier⟩ := carrier
  let A := (Real.sqrt 2) * C₂
  let M := ((n : ℝ) + 1) * K
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hC₂.le
  have hM : 0 ≤ M := mul_nonneg (by positivity) hF.nonneg
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, C₁ + A * (C₁ + 1) + M * C₁, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC₁
      (mul_nonneg hA (by positivity))) (mul_nonneg hM hC₁.le)
  intro h hh hη w hw
  have hs := spatial h hh (hη.trans_le (min_le_left _ _)) w hw
  have hc := carrier h hh (hη.trans_le (min_le_right _ _)) w hw
  have ht := adjointTruncatedTimeNorm_le (scale_continuous h δ) (scale_pos hh δ)
    hF.nonneg (hF.smooth_drift h hh θ₀) (hF.drift_bound h hh θ₀)
    (hF.divergence_bound h hh θ₀) hw.1 hw.2.1
  let P := N₂ (F.operator δ Ω ε h θ₀ c₀ w)
  let L := adjointBracketNorm w
  change L ≤ C₁ * P at hs
  change adjointCarrierTransportNorm (carrierScale h δ) (F.B δ Ω ε h θ₀) w ≤ C₂ * (L + P) at hc
  change adjointTruncatedTimeNorm (carrierScale h δ) w ≤
    Real.sqrt 2 * adjointCarrierTransportNorm (carrierScale h δ) (F.B δ Ω ε h θ₀) w + M * L at ht
  have hc' := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 2)
  have hs' := mul_le_mul_of_nonneg_left hs hM
  have hLP := mul_le_mul_of_nonneg_left (add_le_add hs (le_refl P)) hA
  change L + adjointTruncatedTimeNorm (carrierScale h δ) w ≤ _
  dsimp only [A] at hLP ⊢
  linarith only [ht, hc', hs', hLP, hs]

end

end NLW
