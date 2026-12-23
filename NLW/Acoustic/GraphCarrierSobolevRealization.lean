module

public import NLW.Acoustic.GraphBasicPhysicalCoercivity
public import NLW.Scalar.AdjointLowPair
import all NLW.Acoustic.GraphAdjointExtension
import NLW.Scalar.CarrierResidualClosure
import all NLW.Scalar.AdjointJointSchwartz
import all NLW.Scalar.AdjointLowSpacetime
import Mathlib.Tactic.Positivity

/-! # Spacetime realization of the moving low graph carrier -/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace LineDeriv SchwartzMap Topology

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "ST" => ℝ × Space
local notation "E₀" => WithLp 2 ST
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local instance : (volume : Measure ST).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

local notation "chart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))

private theorem chart_measurePreserving : MeasurePreserving chart volume volume := by
  have h : MeasurePreserving graphTrialProductChart volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 3))
  exact h.comp (WithLp.volume_preserving_ofLp ℝ Space)

private theorem norm_toLp_eq_lpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = lpNorm f 2 μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm]

/-- A bounded measurable factor in the graph pairing acts complex linearly
on the spacetime Lebesgue realization. -/
theorem exists_graph_carrier_multiplier {a : ℝ → ℝ} {D : ℝ}
    (ha : Measurable a) (hD : 0 ≤ D) (hab : ∀ t, |a t| ≤ D) :
    ∃ G : L² →L[ℂ] L², ‖G‖ ≤ D ∧ ∀ v : L²,
      (G v : E₀ → ℂ) =ᵐ[volume] fun x ↦ a (WithLp.ofLp x).1 • v x := by
  let b (x : E₀) : ℂ := a (WithLp.ofLp x).1
  have hb : Measurable b := Complex.continuous_ofReal.measurable.comp
    (ha.comp (measurable_fst.comp (WithLp.volume_preserving_ofLp ℝ Space).measurable))
  have hbound (v : L²) (x : E₀) : ‖b x * v x‖ ≤ D * ‖v x‖ := by
    rw [norm_mul, show ‖b x‖ = |a (WithLp.ofLp x).1| by simp [b]]
    exact mul_le_mul_of_nonneg_right (hab _) (norm_nonneg _)
  let hm (v : L²) : MemLp (fun x ↦ b x * v x) 2 volume :=
    ((Lp.memLp v).norm.const_smul D).mono'
      (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (.of_forall (hbound v))
  let A : L² →ₗ[ℂ] L² :=
    { toFun := fun v ↦ (hm v).toLp _
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c v] with x hx
        simp only [hx, Pi.smul_apply, mul_smul_comm] }
  have hA (v : L²) : ‖A v‖ ≤ D * ‖v‖ := by
    change ‖(hm v).toLp _‖ ≤ _
    rw [norm_toLp_eq_lpNorm]
    calc
      _ ≤ lpNorm (D • fun x ↦ ‖v x‖) 2 volume :=
        lpNorm_mono_real ((Lp.memLp v).norm.const_smul D) (hbound v)
      _ = _ := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hD,
          lpNorm_norm (Lp.aestronglyMeasurable v), ← norm_toLp_eq_lpNorm (Lp.memLp v),
          Lp.toLp_coeFn]
  refine ⟨A.mkContinuous D hA, A.mkContinuous_norm_le hD hA, fun v ↦ ?_⟩
  rw [LinearMap.mkContinuous_apply]
  change ((hm v).toLp _ : E₀ → ℂ) =ᵐ[volume] _
  simpa only [Complex.real_smul, b] using (hm v).coeFn_toLp

/-- A smooth compact graph test has a Lebesgue-class representative in the
Euclidean spacetime chart. -/
theorem exists_graph_test_spacetime_lp {Ω : Set (Fin 3 → ℝ)} {w : CT → ℂ}
    (hw : IsAdjointTest Ω w) : ∃ W : L², (W : E₀ → ℂ) =ᵐ[volume] w ∘ chart := by
  have hm : MemLp w 2 volume := hw.1.continuous.memLp_of_hasCompactSupport hw.2.1
  have hc := hm.comp_measurePreserving chart_measurePreserving
  exact ⟨hc.toLp _, hc.coeFn_toLp⟩

private theorem exists_schwartz_projected_profile {χ H : ℝ → ℝ} {K : ℝ}
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hχ : ContDiff ℝ ∞ χ) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hzero : ∀ a, 2 * K ≤ a → χ a = 0) :
    ∃ F : 𝓢(ST, ℂ), (F : ST → ℂ) = adjointLowFourier χ H u := by
  let e : ST ≃L[ℝ] CT := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  let v := jointSpatialFourier (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (huc.toSchwartzMap hu))
  have hv (z : ST) : v z = scalarSpatialFourier u z := by
    rw [show v z = jointSpatialFourier _ (z.1, z.2) from rfl, jointSpatialFourier_apply]
    rfl
  have hcut : ContDiff ℝ ∞ (fun z : ST ↦ χ (H z.1 * scalarBracketFrequency z.2)) := by
    simp only [← japaneseBracket_adjointAngularFrequency, adjointAngularFrequency_apply]
    exact hχ.comp ((hH.comp contDiff_fst).mul
      (contDiff_japaneseBracket.comp (contDiff_snd.const_smul _)))
  have hf : ContDiff ℝ ∞ (adjointLowFourier χ H u) := by
    have he : adjointLowFourier χ H u =
        fun z ↦ χ (H z.1 * scalarBracketFrequency z.2) • v z := by
      funext z
      rw [hv, adjointLowFourier]
    rw [he]
    exact hcut.smul v.smooth'
  let J := insert (0 : ℝ) (Prod.fst '' tsupport u)
  have hJ : IsCompact J := (huc.image continuous_fst).insert _
  obtain ⟨t, _, hmin⟩ := hJ.exists_isMinOn (insert_nonempty _ _) hH.continuous.continuousOn
  let R := 2 * K / (H t * (2 * Real.pi))
  have hc : HasCompactSupport (adjointLowFourier χ H u) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hJ.prod (isCompact_closedBall (0 : Space) R))
    intro z hz
    have htime : z.1 ∈ J := by
      by_contra ht
      have he : u ∘ scalarSliceMap z.1 = 0 := by
        funext y
        change u (scalarSliceMap z.1 y) = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hy
        exact ht (mem_insert_of_mem _ ⟨scalarSliceMap z.1 y, hy, rfl⟩)
      apply hz
      rw [adjointLowFourier, scalarSpatialFourier, he, Real.fourier_eq']
      simp
    refine ⟨htime, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hr
    have hbr : (2 * Real.pi) * ‖z.2‖ ≤ scalarBracketFrequency z.2 := by
      rw [← japaneseBracket_adjointAngularFrequency, adjointAngularFrequency_apply]
      simpa only [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le] using
        norm_le_japaneseBracket ((2 * Real.pi) • z.2)
    have hscale : 2 * K < H t * ((2 * Real.pi) * ‖z.2‖) := by
      have hb := (div_lt_iff₀ (mul_pos (hHp t) Real.two_pi_pos)).mp hr
      nlinarith only [hb]
    apply hz
    exact (show χ (H z.1 * scalarBracketFrequency z.2) • scalarSpatialFourier u z = 0 by
      rw [hzero _ (hscale.le.trans (mul_le_mul (hmin htime) hbr
        (mul_nonneg Real.two_pi_pos.le (norm_nonneg _)) (hHp _).le)), zero_smul])
  exact ⟨hc.toSchwartzMap hf, rfl⟩

private def liftSpacetime (f : 𝓢(ST, ℂ)) : 𝓢(E₀, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space) f

private theorem liftSpacetime_apply (f : 𝓢(ST, ℂ)) (x : E₀) :
    liftSpacetime f x = f (WithLp.ofLp x) := rfl

private theorem lpNorm_jointSpatialFourierInv (f : 𝓢(ST, ℂ)) :
    lpNorm (jointSpatialFourierInv f) 2 volume = lpNorm f 2 volume := by
  have hn (g : 𝓢(ST, ℂ)) : lpNorm g 2 volume ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp)
      g.continuous.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    rw [← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg ‖g x‖)
  rw [← sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg, hn, hn]
  have hi (g : 𝓢(ST, ℂ)) : Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp
      (g.memLp 2 (by norm_num) volume)
  have hp (g : 𝓢(ST, ℂ)) : (∫ x : ST, ‖g x‖ ^ 2) = ∫ t : ℝ, ∫ y : Space, ‖g (t, y)‖ ^ 2 := by
    have h := hi g
    rw [Measure.volume_eq_prod] at h ⊢
    exact integral_prod _ h
  rw [hp, hp]
  apply integral_congr_ae
  exact .of_forall fun t ↦ by
    let s := spatialSlice f t
    have hs (y : Space) : s y = f (t, y) := rfl
    have hinv (y : Space) : (𝓕⁻ s : 𝓢(Space, ℂ)) y = jointSpatialFourierInv f (t, y) := by
      rw [SchwartzMap.fourierInv_coe, jointSpatialFourierInv_apply, funext hs]
    simp_rw [← hinv, ← hs]
    exact (SchwartzMap.integral_norm_sq_fourier (𝓕⁻ s)).symm.trans
      (congrArg (fun v : 𝓢(Space, ℂ) ↦ ∫ y, ‖v y‖ ^ 2)
        (FourierTransform.fourier_fourierInv_eq s))

private theorem lpNorm_liftSpacetime (f : 𝓢(ST, ℂ)) :
    lpNorm (liftSpacetime f) 2 volume = lpNorm f 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable
      (WithLp.volume_preserving_ofLp ℝ Space))

private theorem fourier_liftSpacetime (f : 𝓢(ST, ℂ)) (x : E₀) :
    (𝓕 (liftSpacetime f) : 𝓢(E₀, ℂ)) x =
      𝓕 (fun t : ℝ ↦ jointSpatialFourier f (t, (WithLp.ofLp x).2)) (WithLp.ofLp x).1 := by
  let t := (WithLp.ofLp x).1
  let ξ := (WithLp.ofLp x).2
  let phase (a : ℝ) : ℂ := Complex.exp ((↑(-2 * Real.pi * a) : ℂ) * Complex.I)
  let K (z : ST) : ℂ := phase (inner ℝ z.1 t) • phase (inner ℝ z.2 ξ) • f z
  have hK : Integrable K volume := by
    apply (f.integrable (μ := volume)).norm.mono' (Continuous.aestronglyMeasurable (by
      unfold K phase
      fun_prop))
    exact .of_forall fun z ↦ by
      simp only [K, phase, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
  have h₁ : (𝓕 (liftSpacetime f) : 𝓢(E₀, ℂ)) x = ∫ z : ST, K z := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ←
      (WithLp.volume_preserving_ofLp ℝ Space).integral_comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.measurableEmbedding K]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      dsimp only
      rw [WithLp.prod_inner_apply, liftSpacetime_apply]
      simp only [K, phase, t, ξ, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [h₁, Measure.volume_eq_prod ℝ Space]
  rw [Measure.volume_eq_prod ℝ Space] at hK
  rw [integral_prod _ hK, Real.fourier_eq']
  apply integral_congr_ae
  exact .of_forall fun a ↦ by
    dsimp only
    rw [jointSpatialFourier_apply, Real.fourier_eq', ← integral_smul]

private theorem jointSpatialFourier_jointSpatialFourierInv
    (f : 𝓢(ST, ℂ)) : jointSpatialFourier (jointSpatialFourierInv f) = f := by
  ext z
  rw [show jointSpatialFourier (jointSpatialFourierInv f) z =
      jointSpatialFourier (jointSpatialFourierInv f) (z.1, z.2) from rfl, jointSpatialFourier_apply]
  let s := spatialSlice f z.1
  have hs : (fun ξ ↦ jointSpatialFourierInv f (z.1, ξ)) = (𝓕⁻ s : 𝓢(Space, ℂ)) := by
    funext y
    rw [jointSpatialFourierInv_apply, SchwartzMap.fourierInv_coe]
    rfl
  rw [hs, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rfl

private theorem norm_fullFourier_of_profile (f : 𝓢(ST, ℂ)) :
    lpNorm (𝓕 (liftSpacetime (jointSpatialFourierInv f)) : 𝓢(E₀, ℂ)) 2 volume =
      lpNorm f 2 volume := by
  let v := liftSpacetime (jointSpatialFourierInv f)
  have norm_lp (g : 𝓢(E₀, ℂ)) : ‖g.toLp 2‖ = lpNorm g 2 volume :=
    SchwartzMap.norm_toLp.trans (toReal_eLpNorm ..)
  change lpNorm (𝓕 v : 𝓢(E₀, ℂ)) 2 volume = _
  rw [← norm_lp, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq, norm_lp,
    lpNorm_liftSpacetime, lpNorm_jointSpatialFourierInv]

private def timeSlice (f : 𝓢(ST, ℂ)) (ξ : Space) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun a : ℝ ↦ (a, ξ))
    (by
      have he : (fun a : ℝ ↦ (a, ξ)) =
          (fun _ : ℝ ↦ ((0 : ℝ), ξ)) + (ContinuousLinearMap.inl ℝ ℝ Space : ℝ → ST) := by
        ext a <;> simp
      rw [he]
      exact (Function.HasTemperateGrowth.const _).add
        (ContinuousLinearMap.inl ℝ ℝ Space).hasTemperateGrowth)
    (K := 1) (by
      intro a b
      simpa only [ENNReal.coe_one, one_mul, Prod.edist_eq, edist_self, max_zero] using
        (le_rfl : edist a b ≤ edist a b))) f

private theorem hasDerivAt_timeSlice (f : 𝓢(ST, ℂ)) (a : ℝ) (ξ : Space) :
    HasDerivAt (fun t ↦ f (t, ξ)) ((∂_{((1, 0) : ST)} f : 𝓢(ST, ℂ)) (a, ξ)) a := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (f.hasFDerivAt (a, ξ)).comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a ξ))

private theorem fourier_timeSlice_deriv (f : 𝓢(ST, ℂ)) (t : ℝ) (ξ : Space) :
    𝓕 (fun a ↦ (∂_{((1, 0) : ST)} f : 𝓢(ST, ℂ)) (a, ξ)) t =
      (2 * Real.pi * Complex.I * t) • 𝓕 (fun a ↦ f (a, ξ)) t := by
  have he : deriv (fun a ↦ f (a, ξ)) =
      fun a ↦ (∂_{((1, 0) : ST)} f : 𝓢(ST, ℂ)) (a, ξ) :=
    funext fun a ↦ (hasDerivAt_timeSlice f a ξ).deriv
  have h := Real.fourier_deriv (f := fun a ↦ f (a, ξ)) (timeSlice f ξ).integrable
    (fun a ↦ (hasDerivAt_timeSlice f a ξ).differentiableAt)
    (he.symm ▸ (timeSlice (∂_{((1, 0) : ST)} f) ξ).integrable)
  rw [he] at h
  exact congrFun h t

private theorem spacetime_bracket_le (x : E₀) :
    japaneseBracket x ≤ scalarBracketFrequency (WithLp.ofLp x).2 +
      (2 * Real.pi) * |(WithLp.ofLp x).1| := by
  have hp : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hp' : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hp
  have h (v : ℝ) : v ^ 2 ≤ (2 * Real.pi) ^ 2 * v ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hp'
  let t := (WithLp.ofLp x).1
  let ξ := (WithLp.ofLp x).2
  have hsq : japaneseBracket x ^ 2 = 1 + |t| ^ 2 + ‖ξ‖ ^ 2 := by
    unfold japaneseBracket
    rw [Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, add_assoc]
    rfl
  have hbr : scalarBracketFrequency ξ ^ 2 = 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
    unfold scalarBracketFrequency
    exact Real.sq_sqrt (by positivity)
  apply (sq_le_sq₀ (japaneseBracket_pos _).le (by unfold scalarBracketFrequency; positivity)).mp
  change japaneseBracket x ^ 2 ≤ (scalarBracketFrequency ξ + (2 * Real.pi) * |t|) ^ 2
  rw [hsq]
  have hcross : 0 ≤ scalarBracketFrequency ξ * (2 * Real.pi * |t|) :=
    mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  nlinarith only [h |t|, h ‖ξ‖, hbr, hcross]

/-- Spatial and fixed-frequency temporal bounds for the moving carrier give an
actual spacetime Fourier bound. The spatial profile is in cycles coordinates
and the derivative symbol carries the factor `2 * π`. -/
theorem exists_spacetime_lp_physicalCarrierLow {χ : ℝ → ℝ} {h δ K : ℝ}
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hh : 0 < h) (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ a, 2 * K ≤ a → χ a = 0) :
    let H := carrierScale h δ
    ∃ U : L², (U : E₀ → ℂ) =ᵐ[volume] physicalCarrierLow χ H u ∘ chart ∧
      MemLp (carrierWeightedFourier 1 U) 2 volume ∧
      lpNorm (carrierWeightedFourier 1 U) 2 volume ≤
        lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z) 2 volume +
          lpNorm (adjointLowFourierTime χ h δ u) 2 volume := by
  intro H
  obtain ⟨F, hF⟩ := exists_schwartz_projected_profile hu huc hχ (contDiff_carrierScale h δ)
    (fun _ ↦ mul_pos hh (Real.exp_pos _)) hzero
  let v := liftSpacetime (jointSpatialFourierInv F)
  let U := v.toLp 2
  have hv : (v : E₀ → ℂ) = physicalCarrierLow χ H u ∘ chart := by
    funext x
    rw [liftSpacetime_apply]
    change jointSpatialFourierInv F ((WithLp.ofLp x).1, (WithLp.ofLp x).2) = _
    rw [jointSpatialFourierInv_apply, hF]
    rfl
  let m (z : ST) := scalarBracketFrequency z.2
  have hm : m.HasTemperateGrowth := by
    let L : ST →L[ℝ] Space := (2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ Space
    have hj : (japaneseBracket : Space → ℝ).HasTemperateGrowth := by
      change (fun ξ : Space ↦ Real.sqrt (1 + ‖ξ‖ ^ 2)).HasTemperateGrowth
      simpa only [Real.sqrt_eq_rpow] using
        Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (1 / 2)
    change (fun z : ST ↦ scalarBracketFrequency z.2).HasTemperateGrowth
    rw [show (fun z : ST ↦ scalarBracketFrequency z.2) = japaneseBracket ∘ L from
      funext fun z ↦ (japaneseBracket_adjointAngularFrequency z.2).symm]
    exact hj.comp L.hasTemperateGrowth
  let Fsp := SchwartzMap.smulLeftCLM ℂ m F
  let Ft := (∂_{((1, 0) : ST)} F : 𝓢(ST, ℂ))
  have hFsp : (Fsp : ST → ℂ) =
      fun z ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z := by
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, congrFun hF z]
  have hFt : (Ft : ST → ℂ) = adjointLowFourierTime χ h δ u := by
    funext z
    have hd := hasDerivAt_timeSlice F z.1 z.2
    simp_rw [congrFun hF] at hd
    exact hd.unique (hasDerivAt_adjointLowFourierTime
      (hχ.differentiable (by simp)) hu huc z.1 z.2)
  let A := (𝓕 (liftSpacetime (jointSpatialFourierInv Fsp)) : 𝓢(E₀, ℂ))
  let T := (𝓕 (liftSpacetime (jointSpatialFourierInv Ft)) : 𝓢(E₀, ℂ))
  let Q := (𝓕 v : 𝓢(E₀, ℂ))
  have hfour (f : 𝓢(ST, ℂ)) (x : E₀) :
      (𝓕 (liftSpacetime (jointSpatialFourierInv f)) : 𝓢(E₀, ℂ)) x =
        𝓕 (fun a ↦ f (a, (WithLp.ofLp x).2)) (WithLp.ofLp x).1 := by
    rw [fourier_liftSpacetime, jointSpatialFourier_jointSpatialFourierInv]
  have hA (x : E₀) : A x = scalarBracketFrequency (WithLp.ofLp x).2 • Q x := by
    change (𝓕 (liftSpacetime (jointSpatialFourierInv Fsp)) : 𝓢(E₀, ℂ)) x = _
    rw [hfour, show Q x = _ from hfour F x]
    simp_rw [show ∀ z, Fsp z = m z • F z from
      SchwartzMap.smulLeftCLM_apply_apply hm F]
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
    apply integral_congr_ae
    exact .of_forall fun a ↦ smul_comm _ _ _
  have hT (x : E₀) : T x = (2 * Real.pi * Complex.I * (WithLp.ofLp x).1) • Q x := by
    change (𝓕 (liftSpacetime (jointSpatialFourierInv Ft)) : 𝓢(E₀, ℂ)) x = _
    rw [hfour, show Q x = _ from hfour F x]
    exact fourier_timeSlice_deriv F _ _
  have hAe (x : E₀) : ‖A x‖ = scalarBracketFrequency (WithLp.ofLp x).2 * ‖Q x‖ := by
    rw [hA, norm_smul, Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency (WithLp.ofLp x).2 from Real.sqrt_nonneg _)]
  have hTe (x : E₀) : ‖T x‖ = (2 * Real.pi) * |(WithLp.ofLp x).1| * ‖Q x‖ := by
    rw [hT]
    simp only [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, Complex.norm_two, mul_one]
  let B (x : E₀) := japaneseBracket x • Q x
  have hb (x : E₀) : ‖B x‖ ≤ ‖A x‖ + ‖T x‖ := by
    rw [show ‖B x‖ = japaneseBracket x * ‖Q x‖ by
      rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos x).le], hAe, hTe, ← add_mul]
    exact mul_le_mul_of_nonneg_right (spacetime_bracket_le x) (norm_nonneg _)
  have hA₂ := (A.memLp 2 (by norm_num) volume).norm
  have hT₂ := (T.memLp 2 (by norm_num) volume).norm
  have hB : MemLp B 2 volume := (hA₂.add hT₂).mono'
    ((lipschitzWith_japaneseBracket.continuous.smul Q.continuous).aestronglyMeasurable)
    (.of_forall hb)
  have hU : carrierWeightedFourier 1 U =ᵐ[volume] B := by
    have h := Q.coeFn_toLp (p := 2) (by norm_num) volume
    rw [← SchwartzMap.toLp_fourier_eq] at h
    filter_upwards [h] with x hx
    simp only [carrierWeightedFourier, pow_one, U, hx, B]
  refine ⟨U, hv ▸ v.coeFn_toLp (by norm_num) volume, hB.ae_eq hU.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hU, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (fun x ↦ ‖A x‖ + ‖T x‖) 2 volume := lpNorm_mono_real (hA₂.add hT₂) hb
    _ ≤ lpNorm A 2 volume + lpNorm T 2 volume := by
      change lpNorm ((fun x ↦ ‖A x‖) + (fun x ↦ ‖T x‖)) 2 volume ≤ _
      simpa only [lpNorm_norm A.continuous.aestronglyMeasurable,
        lpNorm_norm T.continuous.aestronglyMeasurable] using
        lpNorm_add_le (g := fun x ↦ ‖T x‖) hA₂ (by norm_num)
    _ = _ := by
      rw [norm_fullFourier_of_profile, norm_fullFourier_of_profile, hFsp, hFt]

/-- The actual graph carrier and its multiplier realize the reconstruction
and the full Fourier bound with constants uniform in the small scale. -/
theorem exists_graph_carrier_sobolev_realization
    {t₀ η r R K δ c : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {V : ST → ℝ} {θ : ℝ → ℝ},
      ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R) →
      (∀ a, HasDerivAt θ ((carrierScale h δ a)⁻¹) a) →
      (∀ z : ST, t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) (P ∘ θ) z| ≤ K) →
      ∀ {Ω : Set (Fin 3 → ℝ)} {w : CT → ℂ}, IsAdjointTest Ω w →
      let H := carrierScale h δ
      let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ graphTrialProductChart.symm
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let A := adjointBracketNorm w +
        scalarL2Norm (graphBasicPhysicalOperator t₀ hr hrR p ψ V H (P ∘ θ) c w)
      let err := fun x : CT ↦ w x - g (θ x.1) • physicalCarrierLow χ H u x
      ∃ (W U : L²) (G : L² →L[ℂ] L²),
        (W : E₀ → ℂ) =ᵐ[volume] w ∘ chart ∧
        (U : E₀ → ℂ) =ᵐ[volume] physicalCarrierLow χ H u ∘ chart ∧
        (∀ v : L², (G v : E₀ → ℂ) =ᵐ[volume] fun x ↦ g (θ (WithLp.ofLp x).1) • v x) ∧
        ‖G‖ ≤ Real.sqrt (smallHillEnergy p P g) ∧
        MemLp (carrierWeightedFourier 1 U) 2 volume ∧
        lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ C * A ∧
        MemLp err 2 volume ∧ scalarL2Norm err ≤ C * h * A := by
  obtain ⟨C, hC, hclose⟩ := physical_carrier_closure_of_graph (c := c)
    hη hstart hr hrR hn hψ hs hd hslo hdlo hp ho hP hg h₀ hK hPK hδ hmK
    hK₀ (hχ.of_le (by simp)) hχb hone hzero hL hlog
  let b' (i : Fin 3) (x : CT) := graphGlobalDrift t₀ η hr hrR ψ (graphTrialProductChart.symm x) i
  have hsmooth := (contDiff_graph_global_metric hη hr hrR (graph_fixed_smooth hψ)
    (fun z hz ↦ hs.trans_le (hslo z hz)) (fun z hz ↦ hd.trans_le (hdlo z hz))).1
  have hb' (i : Fin 3) : ContDiff ℝ ∞ (b' i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (hsmooth.comp graphTrialProductChart.symm.contDiff)
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ V θ hV hθ hVK Ω w hw H b u A err
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hθc : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ a).deriv]
    exact hH.inv fun a ↦ (hHp a).ne'
  let O : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have hbe (i : Fin 3) : EqOn (b' i) (b i) O := by
    intro x hx
    simp only [b', b, graph_global_drift_apply, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact graph_coefficient_time_eq hη hx.1.le
  have htransport : scalarTransport b' w = scalarTransport b w :=
    (scalar_adjoint_images_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_univ)
      (fun x hx ↦ ⟨hstart.trans (hw.2.2 x hx).1, mem_univ _⟩) c hbe
      (b := fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) (V := fun _ ↦ 0) (fun _ _ ↦ rfl)).1
  have hu : ContDiff ℝ ∞ u := by
    simpa only [u, physicalCarrierAmplitudes, htransport] using
      (physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
        hP hg hH (fun a ↦ (hHp a).ne') hθc hb' hw.1).1.1
  have hc := hclose hh hh₁ hV hθ hVK hw.1 hw.2.1 (fun x hx ↦ (hw.2.2 x hx).1.le)
  have hγ : Continuous (g ∘ θ) := (continuous_iff_continuousAt.mpr fun a ↦ (hg a).continuousAt).comp hθc.continuous
  obtain ⟨W, hW⟩ := exists_graph_test_spacetime_lp hw
  obtain ⟨U, hU, hSob, hSobB⟩ := exists_spacetime_lp_physicalCarrierLow hu hc.1 hh hχ hzero
  obtain ⟨G, hGbound, hG⟩ := exists_graph_carrier_multiplier hγ.measurable (Real.sqrt_nonneg _)
    (fun a ↦ (carrier_oscillator_bounds hp ho hP hg (θ a)).1)
  obtain ⟨he, herror⟩ := scalarL2Norm_physical_carrier_reconstruction hχ hzero
    hH.continuous.measurable hHp hγ.measurable hw.1 hw.2.1 hu hc.1 hc.2.2.2.2.2.1
  refine ⟨W, U, G, hW, hU, hG, hGbound, hSob, hSobB.trans ?_, he, ?_⟩
  · exact le_trans (le_add_of_nonneg_left (add_nonneg lpNorm_nonneg (scalarL2Norm_nonneg _)))
      (by simpa only [add_assoc, A, adjointBracketNorm, graphBasicPhysicalOperator, H] using
        hc.2.2.2.2.2.2.1)
  · exact herror.trans_le (by simpa only [A, adjointBracketNorm, graphBasicPhysicalOperator, H, u, b,
      Function.comp_apply] using
      hc.2.2.2.2.2.2.2)

/-- The physical graph projection estimate implies displacement convergence.
The test pairing is expressed directly as a Lebesgue integral, and the
carrier realization supplies the Fourier and multiplication bounds. -/
theorem tendsto_graph_displacement_of_physical_carrier_projection
    {t₀ η r R K δ c : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L)
    {Ω : Set (Fin 3 → ℝ)} {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    {V : ℕ → ST → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ j, 0 < h j) (hh₁ : ∀ j, h j ≤ 1) (ht : Tendsto h atTop (𝓝 0))
    (hV : ∀ j, ContDiffOn ℝ ∞ (V j) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθ : ∀ j a, HasDerivAt (θ j) ((carrierScale (h j) δ a)⁻¹) a)
    (hVK : ∀ j z, t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V j) (carrierScale (h j) δ)
        (P ∘ θ j) z| ≤ K)
    (hw : ∀ j, IsAdjointTest Ω (w j))
    {B C : ℝ} (hC : 0 ≤ C) :
    let residual j := scalarL2Norm (graphBasicPhysicalOperator t₀ hr hrR p ψ (V j)
      (carrierScale (h j) δ) (P ∘ θ j) c (w j))
    (∀ j, adjointBracketNorm (w j) + residual j ≤ B) →
    Tendsto residual atTop (𝓝 0) →
    (∀ j (v : L²), MemLp (carrierWeightedFourier 40 v) 2 volume →
      ‖∫ x : E₀, inner ℂ (w j (chart x)) (g (θ j (WithLp.ofLp x).1) • v x)‖ ≤
        C * (residual j + h j) * lpNorm (carrierWeightedFourier 40 v) 2 volume) →
    Tendsto (fun j ↦ scalarL2Norm (w j)) atTop (𝓝 0) := by
  intro residual hbudget hres hproj
  obtain ⟨D, hD, hreal⟩ := exists_graph_carrier_sobolev_realization (c := c)
    hη hstart hr hrR hn hψ hs hd hslo hdlo hp ho hP hg h₀ hK hPK hδ hmK
    hK₀ hχ hχb hone hzero hL hlog
  choose W U G hW hU hG hGB hSob hSobB he herr using
    fun j ↦ hreal (hh j) (hh₁ j) (hV j) (hθ j) (hVK j) (hw j)
  have hr₀ (j : ℕ) : 0 ≤ residual j := scalarL2Norm_nonneg _
  have hWB (j : ℕ) : scalarL2Norm (w j) ≤ B := by
    have hnorm := (scalarBracketFrequency_plancherel (hw j).1 (hw j).2.1).2
    change adjointBracketNorm (w j) ^ 2 = _ at hnorm
    have hle : scalarL2Norm (w j) ≤ adjointBracketNorm (w j) := by
      apply (sq_le_sq₀ (scalarL2Norm_nonneg _)
        (show 0 ≤ adjointBracketNorm (w j) from scalarL2Norm_nonneg _)).mp
      rw [hnorm]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact hle.trans ((le_add_of_nonneg_right (hr₀ j)).trans (hbudget j))
  refine tendsto_graph_displacement_of_carrier_projection hh ht hr₀ hres
    (fun j ↦ (hw j).1.continuous) W U G hW hU hG hC hGB hWB hSob
    (M := D * B) (A := D * B) (fun j ↦ (hSobB j).trans
      (mul_le_mul_of_nonneg_left (hbudget j) hD)) (fun j ↦ ⟨he j, ?_⟩) ?_
  · exact (herr j).trans ((mul_le_mul_of_nonneg_left (hbudget j) (mul_nonneg hD (hh j).le)).trans_eq
      (by ring))
  · intro j v hv
    rw [MeasureTheory.L2.inner_def]
    have hp :
        (∫ x : E₀, inner ℂ (W j x) (G j v x)) =
          ∫ x : E₀, inner ℂ (w j (chart x)) (g (θ j (WithLp.ofLp x).1) • v x) := by
      apply integral_congr_ae
      filter_upwards [hW j, hG j v] with x hx hy
      rw [hx, hy]
      rfl
    rw [hp]
    exact hproj j v hv

end

end NLW
