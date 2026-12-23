module

public import NLW.Scalar.LevelGapPhysicalEvolution

import all NLW.Scalar.FixedCutoff
import all NLW.Scalar.AnnularCost
import all NLW.Angular.ConeCounting
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Analysis.Calculus.Deriv.Prod

import NLW.Scalar.FourierField
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong spatial derivatives for the annular evolution

A square-integrable envelope for the pointwise velocity gives strong
differentiability of the spatial slices. Fixed spatial compressions then
preserve the strong evolution.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

/-- A pointwise derivative with a uniform square-integrable envelope on a
time neighborhood is the strong derivative of the spatial `L²` curve. -/
theorem hasDerivAt_toLp_of_pointwise {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    {f df : ℝ → X → E} (hf : ∀ t, MemLp (f t) 2 μ)
    {a r : ℝ} (hr : 0 < r) (hdf : MemLp (df a) 2 μ)
    (hd : ∀ x t, t ∈ Icc (a - r) (a + r) → HasDerivAt (fun s ↦ f s x) (df t x) t)
    {g : X → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ x t, t ∈ Icc (a - r) (a + r) → ‖df t x‖ ≤ g x) :
    HasDerivAt (fun t ↦ (hf t).toLp (f t)) (hdf.toLp (df a)) a := by
  let I := Icc (a - r) (a + r)
  have ha : a ∈ I := ⟨by linarith, by linarith⟩
  have hI : I ∈ 𝓝[≠] a :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  let e (t : ℝ) (x : X) := slope (fun s ↦ f s x) a t - df a x
  have he (t : ℝ) : MemLp (e t) 2 μ :=
    (((hf t).sub (hf a)).const_smul (t - a)⁻¹).sub hdf
  have hs (x : X) (t : ℝ) (ht : t ∈ I) : ‖slope (fun s ↦ f s x) a t‖ ≤ g x := by
    rw [slope_def_module, norm_smul, norm_inv]
    rcases eq_or_ne t a with rfl | hne
    · simpa using (norm_nonneg _).trans (hb x t ht)
    · have hle := (convex_Icc (a - r) (a + r)).norm_image_sub_le_of_norm_deriv_le
        (fun s hs ↦ (hd x s hs).differentiableAt)
        (fun s hs ↦ by rw [(hd x s hs).deriv]; exact hb x s hs) ha ht
      have hn : ‖t - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      calc
        _ ≤ ‖t - a‖⁻¹ * (g x * ‖t - a‖) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
        _ = g x := by rw [mul_comm (g x), ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hi : Tendsto (fun t ↦ ∫ x, ‖e t x‖ ^ 2 ∂μ) (𝓝[≠] a) (𝓝 0) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝[≠] a) (F := fun t x ↦ ‖e t x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ ((2 : ℝ) • g x) ^ 2)
      (.of_forall fun t ↦ (he t).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.mono hI fun t ht ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sub_le _ _).trans (by linarith only [hs x t ht, hb x a ha]))
      ((memLp_two_iff_integrable_sq (hg.const_smul (2 : ℝ)).aestronglyMeasurable).mp
        (hg.const_smul (2 : ℝ)))
      (.of_forall fun x ↦ by
        simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (((hd x a ha).tendsto_slope.sub (tendsto_const_nhds (x := df a x))).norm.pow 2))
    simpa only [integral_zero] using hdct
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hre (t : ℝ) :
      slope (fun s ↦ (hf s).toLp (f s)) a t - hdf.toLp (df a) = (he t).toLp (e t) := by
    simp only [slope_def_module]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (he t), MemLp.coeFn_toLp (hf t),
      MemLp.coeFn_toLp (hf a), MemLp.coeFn_toLp hdf,
      Lp.coeFn_sub ((hf t).toLp (f t)) ((hf a).toLp (f a)),
      Lp.coeFn_smul (t - a)⁻¹ ((hf t).toLp (f t) - (hf a).toLp (f a)),
      Lp.coeFn_sub ((t - a)⁻¹ • ((hf t).toLp (f t) - (hf a).toLp (f a))) (hdf.toLp (df a))]
      with x hx hxt hxa hxd hsub hsm herr
    rw [hx]
    simpa only [Pi.sub_apply, Pi.smul_apply, hsub, hxt, hxa, hxd, hsm, e, slope_def_module]
      using herr
  have hnorm (t : ℝ) :
      ‖(he t).toLp (e t)‖ = Real.sqrt (∫ x, ‖e t x‖ ^ 2 ∂μ) := by
    rw [Lp.norm_toLp, toReal_eLpNorm, Real.sqrt_eq_rpow,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        (he t).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  simp_rw [hre, hnorm]
  simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hi


local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

private theorem norm_spacetimeSchwartz_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓢(ST, E)) (t : ℝ) (x : Space) :
    ‖f (t, x)‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) *
        (japaneseBracket x ^ 2)⁻¹ := by
  have hnorm : ‖x‖ ≤ ‖(t, x)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),
    japaneseBracket, Real.sq_sqrt (by positivity), mul_add, mul_one]
  exact add_le_add (f.norm_le_seminorm ℝ _) (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (norm_nonneg _)).trans
        (f.norm_pow_mul_le_seminorm ℝ 2 _))

/-- Spatial slices of a spacetime Schwartz function have square-integrable
representatives, with a common envelope independent of time. -/
theorem memLp_spacetimeSchwartz_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓢(ST, E)) (t : ℝ) :
    MemLp (fun x ↦ f (t, x)) 2 volume := by
  let C := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f
  have hC : 0 ≤ C := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  apply (memLp_inv_japaneseBracket_sq.const_smul C).mono
    (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  filter_upwards [] with x
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  exact norm_spacetimeSchwartz_le f t x

/-- The spatial `L²` representative of a spacetime Schwartz slice. -/
def spacetimeSchwartzSliceL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(ST, E)) (t : ℝ) : Lp E 2 (volume : Measure Space) :=
  (memLp_spacetimeSchwartz_slice f t).toLp (fun x ↦ f (t, x))

open LineDeriv

/-- The spatial slice curve has strong derivative given by the time
directional derivative of the original Schwartz function. -/
theorem hasDerivAt_spacetimeSchwartzSliceL2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓢(ST, E)) (a : ℝ) :
    HasDerivAt (spacetimeSchwartzSliceL2 f)
      (spacetimeSchwartzSliceL2 (lineDerivOpCLM ℝ 𝓢(ST, E) ((1, 0) : ST) f) a) a := by
  let v := lineDerivOpCLM ℝ 𝓢(ST, E) ((1, 0) : ST) f
  let C := SchwartzMap.seminorm ℝ 0 0 v + SchwartzMap.seminorm ℝ 2 0 v
  refine hasDerivAt_toLp_of_pointwise (memLp_spacetimeSchwartz_slice f) zero_lt_one
    (memLp_spacetimeSchwartz_slice v a) (fun x t _ ↦ ?_)
    (memLp_inv_japaneseBracket_sq.const_smul C)
    (fun x t _ ↦ norm_spacetimeSchwartz_le v t x)
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t := by
    simpa only [id_eq] using HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  rw [show v (t, x) = fderiv ℝ f (t, x) (1, 0) from
    SchwartzMap.lineDerivOp_apply_eq_fderiv (1, 0) f (t, x)]
  exact (f.differentiableAt.hasFDerivAt.comp_hasDerivAt t hp)


/-- The enlarged projection at the covector scale (H), as a continuous
linear map on the two-component real Hilbert space. -/
def annularGapSpatialProjection (C H K : ℝ) :
    WithLp 2 (L² × L²) →L[ℝ] WithLp 2 (L² × L²) :=
  let E := enlargedThresholdAnnulus C H K
  let P := (fixedFourierCutoffCLM (E.indicator fun _ ↦ 1)
    (measurable_const.indicator (measurableSet_enlargedThresholdAnnulus C H K))
    (abs_indicator_le_one fun _ ↦ abs_one.le) : L² →L[ℂ] L²).restrictScalars ℝ
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ L² L²
  L.symm.toContinuousLinearMap.comp ((P.prodMap P).comp L.toContinuousLinearMap)

/-- The two rows of the spatial compression use the same sharp annulus. -/
theorem annularGapSpatialProjection_apply (C H K : ℝ) (z : L² × L²) :
    annularGapSpatialProjection C H K (WithLp.toLp 2 z) =
      WithLp.toLp 2 (enlargedThresholdProjection C H K z.1,
        enlargedThresholdProjection C H K z.2) := by
  unfold annularGapSpatialProjection enlargedThresholdProjection l2FourierProjection
    fixedFourierCutoffCLM
  rfl

private theorem hasDerivAt_physical_gap_hill
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (v z₂ : S) (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ)) (y : Space)
    (hz₂ : z₂ y = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) :
    let H := sourceScheduleScale h δ a
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : ScalarCoordinates 3 ↦
      (sourceScheduleScale h δ x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let x := scalarSliceMap a y
    let A := annularPhysicalHillAction H (V₀ a) g₀ g₁
      ((((H⁻¹ : ℝ) : ℂ) • v), z₂)
    let R := annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
      (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
      (0, physicalLevelOperator B g V b w (a, y)) -
      (annularPhysicalDrift B' Z₁ x, annularPhysicalDrift B' Z₂ x)
    HasDerivAt (fun t ↦ (Z₁ (scalarSliceMap t y), Z₂ (scalarSliceMap t y)))
      (H⁻¹ • ((A.1 y).re, (A.2 y).re) + R) a := by
  intro H B' Z₁ Z₂ x A R
  let q : ST → ℝ := fun p ↦ (annularPhysicalMetricCorrection g₁ p.2).re
  have h₀ := hasDerivAt_physical_level_gap_evolution (g := g) (V := V) (b := b) (δ := δ)
    hh hB hw V₀ q x
  have h₁ := physical_level_gap_evolution (g := g) (V := V) (b := b) (δ := δ)
    hh hB hw V₀ q x
  have h₂ := physical_level_gap_evolution_hill_slice (V := V) (b := b) (δ := δ)
    hh hB hg hw V₀ a g₀ g₁ v z₂ hsym hg₁ hv y hz₂
  dsimp only at h₀ h₁ h₂
  rw [← h₁, h₂] at h₀
  change HasDerivAt _ _ a at h₀
  have hr (s : S) : ((((H⁻¹ : ℝ) : ℂ) • s) y).re = H⁻¹ * (s y).re := by
    simp only [smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  change HasDerivAt (fun t ↦ (Z₁ (scalarSliceMap t y), Z₂ (scalarSliceMap t y)))
    ((((((H⁻¹ : ℝ) : ℂ) • A.1) y).re, ((((H⁻¹ : ℝ) : ℂ) • A.2) y).re) +
      annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
      (0, physicalLevelOperator B g V b w (a, y)) -
      (annularPhysicalDrift B' Z₁ x, annularPhysicalDrift B' Z₂ x)) a at h₀
  rw [hr A.1, hr A.2] at h₀
  simpa only [R, Prod.smul_mk, smul_eq_mul, ← add_assoc, add_sub_assoc] using h₀

/-- The real part of a complex Schwartz slice, embedded back into the complex scalars. -/
def annularRealSchwartzPart (v : S) : S :=
  v.postcompCLM (Complex.ofRealCLM.comp Complex.reCLM)

/-- Pointwise evaluation of the real Schwartz part. -/
theorem annularRealSchwartzPart_apply (v : S) (y : Space) :
    annularRealSchwartzPart v y = ((v y).re : ℂ) := by
  rw [annularRealSchwartzPart, SchwartzMap.postcompCLM_apply]
  rfl

local notation "GapL2" => WithLp 2 (L² × L²)

private theorem hasDerivAt_schwartz_time_slice (p : 𝓢(ST, ℂ)) (a : ℝ) (y : Space) :
    HasDerivAt (fun t ↦ p (t, y))
      (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p (a, y)) a := by
  change HasDerivAt _ ((∂_{((1, 0) : ST)} p) (a, y)) a
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hs : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) a := by
    simpa only [id_eq] using HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a y)
  exact p.differentiableAt.hasFDerivAt.comp_hasDerivAt a hs

private theorem slice_deriv_sub_principal_ae (dp : 𝓢(ST, ℂ)) (f : S) (a s : ℝ)
    (r : Space → ℂ) (hd : ∀ y, dp (a, y) = s • f y + r y) :
    ((spacetimeSchwartzSliceL2 dp a - s • f.toLp 2 volume : L²) : Space → ℂ)
      =ᵐ[volume] r := by
  filter_upwards [Lp.coeFn_sub (spacetimeSchwartzSliceL2 dp a) (s • f.toLp 2 volume),
    Lp.coeFn_smul s (f.toLp 2 volume),
    MemLp.coeFn_toLp (memLp_spacetimeSchwartz_slice dp a),
    f.coeFn_toLp two_ne_zero volume] with y hsub hsm hdp hf
  change spacetimeSchwartzSliceL2 dp a y = dp (a, y) at hdp
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hdp, hf, hd, add_sub_cancel_left]

private theorem hasDerivAt_gap_pair (p₁ p₂ : 𝓢(ST, ℂ)) (a : ℝ) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t))
      (WithLp.toLp 2 (spacetimeSchwartzSliceL2
        (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₁) a, spacetimeSchwartzSliceL2
        (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₂) a)) a :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    a (HasDerivAt.prodMk (hasDerivAt_spacetimeSchwartzSliceL2 p₁ a)
      (hasDerivAt_spacetimeSchwartzSliceL2 p₂ a))

private theorem hasDerivAt_gap_compression_of_pointwise (p₁ p₂ : 𝓢(ST, ℂ))
    (a s : ℝ) (P : GapL2 →L[ℝ] GapL2) (f₁ f₂ : S) (R : Space → ℂ × ℂ)
    {ρ : ℝ → ℝ} (hρ : HasDerivAt ρ (deriv ρ a) a)
    (h₁ : ∀ y, HasDerivAt (fun t ↦ p₁ (t, y)) (s • f₁ y + (R y).1) a)
    (h₂ : ∀ y, HasDerivAt (fun t ↦ p₂ (t, y)) (s • f₂ y + (R y).2) a) :
    let Z : ℝ → GapL2 := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let F : GapL2 := WithLp.toLp 2 (f₁.toLp 2 volume, f₂.toLp 2 volume)
    ∃ u : L² × L², (u.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ (R y).1) ∧
      (u.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ (R y).2) ∧
      HasDerivAt (fun t ↦ ρ t • P (Z t))
        (ρ a • (s • P F + P (WithLp.toLp 2 u)) + deriv ρ a • P (Z a)) a := by
  intro Z F
  let dp₁ := lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₁
  let dp₂ := lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₂
  let u₁ := spacetimeSchwartzSliceL2 dp₁ a - s • f₁.toLp 2 volume
  let u₂ := spacetimeSchwartzSliceL2 dp₂ a - s • f₂.toLp 2 volume
  refine ⟨(u₁, u₂), slice_deriv_sub_principal_ae dp₁ f₁ a s _ (fun y ↦
    (hasDerivAt_schwartz_time_slice p₁ a y).unique (h₁ y)),
    slice_deriv_sub_principal_ae dp₂ f₂ a s _ (fun y ↦
      (hasDerivAt_schwartz_time_slice p₂ a y).unique (h₂ y)), ?_⟩
  have he : WithLp.toLp 2 (spacetimeSchwartzSliceL2 dp₁ a, spacetimeSchwartzSliceL2 dp₂ a) =
      s • F + WithLp.toLp 2 (u₁, u₂) := by
    dsimp only [F, u₁, u₂]
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk, Prod.mk_add_mk,
      ← add_sub_assoc, add_sub_cancel_left]
    rw [← add_sub_assoc, add_sub_cancel_left]
  have hz := hasDerivAt_gap_pair p₁ p₂ a
  change HasDerivAt Z (WithLp.toLp 2 (spacetimeSchwartzSliceL2 dp₁ a, spacetimeSchwartzSliceL2 dp₂ a)) a at hz
  rw [he] at hz
  have hpZ := P.hasFDerivAt.comp_hasDerivAt a hz
  change HasDerivAt (fun t ↦ P (Z t)) (P (s • F + WithLp.toLp 2 (u₁, u₂))) a at hpZ
  rw [map_add, map_smul] at hpZ
  exact hρ.smul hpZ

/-- Strong compressed evolution of the two physical rows. The Hill symbol uses the
schedule at the evaluation time. The fixed map may be the enlarged spatial
projection at that scale. The smooth time gate contributes its product-rule term. -/
theorem hasDerivAt_compressed_physical_gap
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (P : GapL2 →L[ℝ] GapL2) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (v z₂ : S) (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (hz₂ : ∀ y, z₂ y = p₂ (a, y))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    let H := sourceScheduleScale h δ a
    let Z : ℝ → GapL2 := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let A := annularPhysicalHillAction H (V₀ a) g₀ g₁
      ((((H⁻¹ : ℝ) : ℂ) • v), z₂)
    let A₂ : GapL2 := WithLp.toLp 2 ((annularRealSchwartzPart A.1).toLp 2, (annularRealSchwartzPart A.2).toLp 2)
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : ScalarCoordinates 3 ↦
      (sourceScheduleScale h δ x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let R (y : Space) : ℝ × ℝ :=
      let x := scalarSliceMap a y
      annularPhysicalRemainder δ b H (V (a, y) - H⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
        (0, physicalLevelOperator B g V b w (a, y)) -
        (annularPhysicalDrift B' Z₁ x, annularPhysicalDrift B' Z₂ x)
    ∃ u : L² × L², (u.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).1 : ℂ)) ∧
      (u.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).2 : ℂ)) ∧
      HasDerivAt (fun t ↦ ρ t • P (Z t))
        (ρ a • (H⁻¹ • P A₂ + P (WithLp.toLp 2 u)) + deriv ρ a • P (Z a)) a := by
  intro H Z A A₂ B' Z₁ Z₂ R
  refine hasDerivAt_gap_compression_of_pointwise p₁ p₂ a H⁻¹ P
    (annularRealSchwartzPart A.1) (annularRealSchwartzPart A.2)
    (fun y ↦ (↑(R y).1, ↑(R y).2)) (hρ.differentiable (by simp)).differentiableAt.hasDerivAt ?_ ?_
  · intro y
    have hp := hasDerivAt_physical_gap_hill (V := V) (δ := δ) (b := b) hh hB hg hw V₀ a g₀ g₁ v z₂
      hsym hg₁ hv y ((hz₂ y).trans (hp₂ a y))
    change HasDerivAt (fun t ↦ (Z₁ (scalarSliceMap t y), Z₂ (scalarSliceMap t y)))
      (H⁻¹ • ((A.1 y).re, (A.2 y).re) + R y) a at hp
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a hp)
    have he (t : ℝ) : p₁ (t, y) = ((Z₁ (scalarSliceMap t y)) : ℂ) := by
      rw [hp₁]
      simp [Z₁, scalarSliceMap, levelPhysicalCoordinates]
    change HasDerivAt (fun t ↦ (↑(Z₁ (scalarSliceMap t y)) : ℂ))
      ((↑(H⁻¹ * (A.1 y).re + (R y).1) : ℂ)) a at hd
    simp_rw [he, annularRealSchwartzPart_apply]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul] using hd
  · intro y
    have hp := hasDerivAt_physical_gap_hill (V := V) (δ := δ) (b := b) hh hB hg hw V₀ a g₀ g₁ v z₂
      hsym hg₁ hv y ((hz₂ y).trans (hp₂ a y))
    change HasDerivAt (fun t ↦ (Z₁ (scalarSliceMap t y), Z₂ (scalarSliceMap t y)))
      (H⁻¹ • ((A.1 y).re, (A.2 y).re) + R y) a at hp
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a hp)
    change HasDerivAt (fun t ↦ (↑(Z₂ (scalarSliceMap t y)) : ℂ))
      ((↑(H⁻¹ * (A.2 y).re + (R y).2) : ℂ)) a at hd
    simp_rw [hp₂, annularRealSchwartzPart_apply]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul] using hd


/-- A compactly supported time gate gives a compactly supported spatial
Hilbert-space curve after any fixed compression. -/
theorem hasCompactSupport_annular_gap_curve (p₁ p₂ : 𝓢(ST, ℂ)) (P : GapL2 →L[ℝ] GapL2)
    {ρ : ℝ → ℝ} (hρ : HasCompactSupport ρ) :
    HasCompactSupport (fun t ↦ ρ t • P (WithLp.toLp 2
      (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t))) :=
  hρ.smul_right

local notation "𝓤" => unitaryAngularFourier
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

private theorem hasTemperateGrowth_scaled_midpoint_coord (H : ℝ) (ξ : Space) (i : Fin 3) :
    Function.HasTemperateGrowth (fun q : Space ↦
      ((H * (ξ - (1 / 2 : ℝ) • q) i : ℝ) : ℂ)) := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hm : Function.HasTemperateGrowth (fun q : Space ↦ ξ - (1 / 2 : ℝ) • q) :=
    (Function.HasTemperateGrowth.const ξ).sub
      ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).smul Function.HasTemperateGrowth.id')
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    ((Function.HasTemperateGrowth.const H).mul (L.hasTemperateGrowth.comp hm))

/-- Each actual midpoint integral of the lower Hill row is absolutely
integrable by Cauchy–Schwarz. The polynomial factors are absorbed in the
Schwartz coefficient and the translated input retains its spatial norm. -/
theorem integrable_annular_gap_hill_midpoint (H : ℝ) (ξ : Space) (i j : Fin 3) (g v : S) :
    Integrable (fun q : Space ↦
      (H * (ξ - (1 / 2 : ℝ) • q) i : ℝ) * (H * (ξ - (1 / 2 : ℝ) • q) j : ℝ) *
        𝓤 g q * 𝓤 v (ξ - q) : Space → ℂ) := by
  let m := (fun q : Space ↦ ((H * (ξ - (1 / 2 : ℝ) • q) i : ℝ) : ℂ)) *
    (fun q : Space ↦ ((H * (ξ - (1 / 2 : ℝ) • q) j : ℝ) : ℂ))
  have hm : m.HasTemperateGrowth := (hasTemperateGrowth_scaled_midpoint_coord H ξ i).mul
    (hasTemperateGrowth_scaled_midpoint_coord H ξ j)
  let f := SchwartzMap.smulLeftCLM ℂ m (𝓤 g)
  have hf := f.memLp 2 two_ne_zero volume
  have hv := ((𝓤 v).memLp 2 two_ne_zero volume).comp_measurePreserving
    ((volume : Measure Space).measurePreserving_sub_left ξ)
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  have hi := hf.integrable_mul hv
  refine hi.congr (.of_forall fun q ↦ ?_)
  change (SchwartzMap.smulLeftCLM ℂ m (𝓤 g)) q * 𝓤 v (ξ - q) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hm]
  rfl

/-- The Fourier profile of the projected lower Hill row is the actual
normalized midpoint action restricted to the enlarged annulus. The
conversion from Mathlib frequency to angular covectors retains the factor
`2π` in the symbol. -/
theorem fourier_projected_annular_gap_hill_snd (C H K V₀ : ℝ)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S) (z : S × S) :
    let T := Lp.fourierTransformₗᵢ Space ℂ
    let A := annularPhysicalHillAction H V₀ g₀ g₁ z
    (fun ξ : Space ↦ (c₃ : ℂ) * T (enlargedThresholdProjection C H K (A.2.toLp 2 volume)) ξ)
      =ᵐ[volume] fun ξ ↦
        let η := (2 * Real.pi) • ξ
        (enlargedThresholdAnnulus C H K).indicator (fun _ ↦ (1 : ℂ)) ξ *
          (-(∑ i : Fin 3, ∑ j : Fin 3, g₀ i j * (H * η i : ℝ) * (H * η j : ℝ) + (V₀ : ℂ)) *
            𝓤 z.1 η -
            ∑ i : Fin 3, ∑ j : Fin 3, (c₃ : ℂ) * ∫ q : Space,
              (H * (η - (1 / 2 : ℝ) • q) i : ℝ) * (H * (η - (1 / 2 : ℝ) • q) j : ℝ) *
                𝓤 (g₁ i j) q * 𝓤 z.1 (η - q)) := by
  intro T A
  filter_upwards [fourierTransform_enlargedThresholdProjection_ae C H K (A.2.toLp 2 volume),
    unitaryAngularFourier_toLp_ae A.2] with ξ hp hu
  dsimp only
  rw [hp, ← fourier_annularPhysicalHillAction_snd H V₀ g₀ g₁ z]
  change _ = _ * 𝓤 A.2 ((2 * Real.pi) • ξ)
  rw [hu]
  by_cases hξ : ξ ∈ enlargedThresholdAnnulus C H K
  · simp [hξ]
  · simp [hξ]

end NLW
