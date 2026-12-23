module

public import NLW.Scalar.BackwardBesselMap

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Ring

/-! # Weighted Fourier coordinates of spacetime tests -/

public section

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped Topology ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

variable {z : ST → ℂ}

/-- The time derivative of a spacetime test, taken at fixed spatial position. -/
@[expose] def backwardTestTimeDeriv (z : ST → ℂ) : ST → ℂ :=
  fun p ↦ fderiv ℝ z p (1, 0)

/-- The time derivative of a smooth test is smooth. -/
theorem contDiff_backwardTestTimeDeriv (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (backwardTestTimeDeriv z) :=
  (hz.fderiv_right (by simp)).clm_apply contDiff_const

/-- The time derivative of a compactly supported test has compact support. -/
theorem hasCompactSupport_backwardTestTimeDeriv (hz : HasCompactSupport z) :
    HasCompactSupport (backwardTestTimeDeriv z) :=
  hz.fderiv_apply ℝ (1, 0)

private theorem test_slice_smooth (hz : ContDiff ℝ ∞ z) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Space ↦ z (t, x)) :=
  hz.comp (contDiff_const.prodMk contDiff_id)

private theorem test_slice_zero_of_notMem_snd (t : ℝ) {x : Space}
    (hx : x ∉ Prod.snd '' tsupport z) : z (t, x) = 0 := by
  by_contra hn
  exact hx ⟨(t, x), subset_closure hn, rfl⟩

/-- The spatial slice of a smooth spacetime test as a Schwartz function. -/
def backwardTestSlice (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z) (t : ℝ) : S :=
  (HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
    (fun _x hx ↦ by_contra fun hn ↦ hx (test_slice_zero_of_notMem_snd t hn))).toSchwartzMap
    (test_slice_smooth hz t)

/-- A spatial Schwartz slice evaluates to the original test at that spacetime point. -/
@[simp] theorem backwardTestSlice_apply (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z)
    (t : ℝ) (x : Space) : backwardTestSlice hz hc t x = z (t, x) := by
  unfold backwardTestSlice
  rfl

private def testWeight (j : ℤ) (ξ : Space) : ℂ :=
  ((1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) : ℝ)

private theorem testWeight_growth (j : ℤ) : (testWeight j).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space ((j : ℝ) / 2))

private def testCoordinatesCLM (j : ℤ) : S →L[ℝ] L² :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)) ∘L
    (SchwartzMap.smulLeftCLM ℂ (testWeight j)) ∘L fourierCLM ℂ S).restrictScalars ℝ

/-- The order-`j` weighted spatial Fourier coordinates of the test at time `t`. -/
def backwardTestCoordinates (j : ℤ) (hz : ContDiff ℝ ∞ z) (hc : HasCompactSupport z)
    (t : ℝ) : L² :=
  testCoordinatesCLM j (backwardTestSlice hz hc t)

/-- The coordinates are represented almost everywhere by the bracket-weighted Fourier slice. -/
theorem backwardTestCoordinates_ae (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) (t : ℝ) :
    backwardTestCoordinates j hz hc t =ᵐ[volume]
      fun ξ ↦ japaneseBracket ξ ^ j • (𝓕 (backwardTestSlice hz hc t) : S) ξ := by
  let f := SchwartzMap.smulLeftCLM ℂ (testWeight j) (𝓕 (backwardTestSlice hz hc t))
  change f.toLp 2 volume =ᵐ[volume] _
  filter_upwards [f.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
  rw [hξ]
  change SchwartzMap.smulLeftCLM ℂ (testWeight j) _ ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (testWeight_growth j)]
  have hw : japaneseBracket ξ ^ j = (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hw, Complex.real_smul]
  rfl

/-- Reconstruction in the order-`j` chart recovers the spatial test slice. -/
theorem backwardBesselReconstruct_testCoordinates (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) (t : ℝ) :
    backwardBesselReconstruct (j : ℝ) (backwardTestCoordinates j hz hc t) =
      (backwardTestSlice hz hc t : 𝓢'(Space, ℂ)) := by
  let f := backwardTestSlice hz hc t
  let g := SchwartzMap.smulLeftCLM ℂ (testWeight j) (𝓕 f)
  have h : TemperedDistribution.besselPotential Space ℂ (j : ℝ) (f : 𝓢'(Space, ℂ)) =
      (𝓕⁻ (backwardTestCoordinates j hz hc t) : L²) := by
    rw [backwardTestCoordinates]
    change TemperedDistribution.besselPotential Space ℂ (j : ℝ) (f : 𝓢'(Space, ℂ)) =
      ((𝓕⁻ (g.toLp 2 volume) : L²) : 𝓢'(Space, ℂ))
    rw [← Lp.fourierInv_toTemperedDistribution_eq, Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq,
      TemperedDistribution.besselPotential]
    change TemperedDistribution.fourierMultiplierCLM ℂ (testWeight j) (f : 𝓢'(Space, ℂ)) = _
    rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (testWeight_growth j),
      SchwartzMap.fourierMultiplierCLM_apply]
  rw [← besselPotential_backwardBesselReconstruct (j : ℝ)] at h
  have hh := congrArg (TemperedDistribution.besselPotential Space ℂ (-(j : ℝ))) h
  simpa only [TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using hh.symm

/-- On Schwartz tests the reconstructed slice acts by integration against the physical test. -/
theorem backwardBesselReconstruct_testCoordinates_apply (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) (t : ℝ) (φ : S) :
    backwardBesselReconstruct (j : ℝ) (backwardTestCoordinates j hz hc t) φ =
      ∫ x : Space, φ x • z (t, x) := by
  rw [backwardBesselReconstruct_testCoordinates]
  exact (SchwartzMap.toTemperedDistributionCLM_apply_apply volume
    (backwardTestSlice hz hc t) φ).trans
      (integral_congr_ae (Eventually.of_forall fun x ↦
        congrArg (φ x • ·) (backwardTestSlice_apply hz hc t x)))

private theorem test_spatial_jet (hz : ContDiff ℝ ∞ z) (n : ℕ) (p : ST) :
    iteratedFDeriv ℝ n (fun x ↦ z (p.1, x)) p.2 =
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin n ↦ ContinuousLinearMap.inr ℝ ℝ Space) (iteratedFDeriv ℝ n z p) := by
  let A := ContinuousLinearMap.inr ℝ ℝ Space
  let G := fun y : ST ↦ z ((p.1, 0) + y)
  have hG : ContDiff ℝ n G := (hz.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have he : (fun x : Space ↦ z (p.1, x)) = G ∘ A := by
    funext x
    change z (p.1, x) = z ((p.1, 0) + (0, x))
    simp
  rw [he, A.iteratedFDeriv_comp_right hG p.2 le_rfl]
  simp only [G, iteratedFDeriv_comp_add_left]
  congr 2
  change (p.1, (0 : Space)) + (0, p.2) = p
  simp

private theorem continuous_test_spatial_jet (hz : ContDiff ℝ ∞ z) (n : ℕ) :
    Continuous (fun p : ST ↦ iteratedFDeriv ℝ n (fun x ↦ z (p.1, x)) p.2) := by
  simp only [test_spatial_jet hz]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n ↦ ContinuousLinearMap.inr ℝ ℝ Space)).continuous.comp
      (hz.continuous_iteratedFDeriv (by simp))

-- Move the time direction through the spatial jets using symmetry of the second derivative.
private theorem iteratedFDeriv_testTimeDeriv (hz : ContDiff ℝ ∞ z) (n : ℕ) (p : ST) :
    iteratedFDeriv ℝ n (backwardTestTimeDeriv z) p =
      fderiv ℝ (iteratedFDeriv ℝ n z) p (1, 0) := by
  induction n generalizing p with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ ST ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    change e (backwardTestTimeDeriv z p) = fderiv ℝ (e ∘ z) p (1, 0)
    rw [e.fderiv_comp_left (hz.differentiable (by simp) p)]
    rfl
  | succ n ih =>
    let H := iteratedFDeriv ℝ n z
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) ↦ ST) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hH : ContDiff ℝ ∞ H := hz.iteratedFDeriv_right (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ H) p :=
      (hH.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiable (by simp) p
    have hcomp : (iteratedFDeriv ℝ n (backwardTestTimeDeriv z)) =
        fun q ↦ fderiv ℝ H q (1, 0) := funext ih
    ext m
    rw [iteratedFDeriv_succ_apply_left, hcomp, fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
    rw [iteratedFDeriv_succ_eq_comp_left]
    change (fderiv ℝ (fderiv ℝ H) p (m 0) (1, 0)) (Fin.tail m) =
      (fderiv ℝ (e ∘ fderiv ℝ H) p (1, 0)) m
    rw [e.fderiv_comp_left hd]
    change (fderiv ℝ (fderiv ℝ H) p (m 0) (1, 0)) (Fin.tail m) =
      (fderiv ℝ (fderiv ℝ H) p (1, 0) (m 0)) (Fin.tail m)
    rw [hH.contDiffAt.isSymmSndFDerivAt (by simp) (m 0) (1, 0)]

private theorem hasDerivAt_test_spatial_jet (hz : ContDiff ℝ ∞ z)
    (n : ℕ) (t : ℝ) (x : Space) :
    HasDerivAt (fun s ↦ iteratedFDeriv ℝ n (fun y ↦ z (s, y)) x)
      (iteratedFDeriv ℝ n (fun y ↦ backwardTestTimeDeriv z (t, y)) x) t := by
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin n ↦ ContinuousLinearMap.inr ℝ ℝ Space)
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ n z (s, x))
      (fderiv ℝ (iteratedFDeriv ℝ n z) (t, x) (1, 0)) t :=
    (hz.differentiable_iteratedFDeriv (m := n) (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp
  have h := R.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s ↦ R (iteratedFDeriv ℝ n z (s, x)))
    (R (fderiv ℝ (iteratedFDeriv ℝ n z) (t, x) (1, 0))) t at h
  rw [← iteratedFDeriv_testTimeDeriv hz n] at h
  have he : (fun s ↦ iteratedFDeriv ℝ n (fun y ↦ z (s, y)) x) =
      fun s ↦ R (iteratedFDeriv ℝ n z (s, x)) :=
    funext fun s ↦ test_spatial_jet hz n (s, x)
  rw [he, test_spatial_jet (contDiff_backwardTestTimeDeriv hz) n (t, x)]
  exact h

private theorem test_spatial_jet_zero {K : Set Space} (hK : IsClosed K)
    (h : ∀ t x, x ∉ K → z (t, x) = 0) (n : ℕ) (t : ℝ)
    {x : Space} (hx : x ∉ K) :
    iteratedFDeriv ℝ n (fun y ↦ z (t, y)) x = 0 := by
  by_contra hn
  apply hx
  refine closure_minimal (s := Function.support (fun y ↦ z (t, y))) ?_ hK
    (support_iteratedFDeriv_subset n hn)
  intro y hy
  by_contra hyK
  exact hy (h t y hyK)

-- A common compact spatial support reduces each seminorm estimate to a uniform bound.
private theorem tendsto_slope_backwardTestSlice (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) (t : ℝ) :
    Tendsto (slope (backwardTestSlice hz hc) t) (𝓝[≠] t)
      (𝓝 (backwardTestSlice (contDiff_backwardTestTimeDeriv hz)
        (hasCompactSupport_backwardTestTimeDeriv hc) t)) := by
  let hz' := contDiff_backwardTestTimeDeriv hz
  let hc' := hasCompactSupport_backwardTestTimeDeriv hc
  let K := Prod.snd '' tsupport z
  let J := Icc (t - 1) (t + 1)
  have hK : IsCompact K := hc.image continuous_snd
  have htJ : t ∈ J := ⟨(sub_lt_self t zero_lt_one).le, (lt_add_of_pos_right t zero_lt_one).le⟩
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
  have hzs (u : ℝ) (x : Space) (hx : x ∉ K) : z (u, x) = 0 :=
    test_slice_zero_of_notMem_snd u hx
  have hzs' (u : ℝ) (x : Space) (hx : x ∉ K) : backwardTestTimeDeriv z (u, x) = 0 := by
    by_contra hne
    exact hx ⟨(u, x), tsupport_fderiv_apply_subset ℝ (1, 0) (subset_closure hne), rfl⟩
  apply ((schwartz_withSeminorms ℝ Space ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k, n⟩ ε hε
  let W (p : ST) := ‖p.2‖ ^ k • iteratedFDeriv ℝ n (fun x ↦ z (p.1, x)) p.2
  let V (p : ST) := ‖p.2‖ ^ k • iteratedFDeriv ℝ n (fun x ↦ backwardTestTimeDeriv z (p.1, x)) p.2
  have hV : Continuous V :=
    (continuous_snd.norm.pow k).smul (continuous_test_spatial_jet hz' n)
  have hJK : IsCompact (J ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨r, hr, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hJK.uniformContinuousOn_of_continuous hV.continuousOn) (ε / 2) (half_pos hε)
  have hlocal : J ∩ Metric.ball t r ∈ 𝓝[≠] t :=
    nhdsWithin_le_nhds (inter_mem hJ (Metric.ball_mem_nhds t hr))
  have hne : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  filter_upwards [hlocal, hne] with s hs hst
  change SchwartzMap.seminorm ℝ k n
    (slope (backwardTestSlice hz hc) t s - backwardTestSlice hz' hc' t) < ε
  refine (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  have hsfun {f : ST → ℂ} (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f) (u : ℝ) :
      (backwardTestSlice hf hf' u : Space → ℂ) = fun y ↦ f (u, y) :=
    funext (backwardTestSlice_apply hf hf' u)
  simp only [slope_def_module, FunLike.coe_sub, FunLike.coe_smul, hsfun]
  have h1 := (test_slice_smooth hz s).of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have h2 := (test_slice_smooth hz t).of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have h3 := (test_slice_smooth hz' t).of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hsub : ContDiff ℝ n ((fun y ↦ z (s, y)) - (fun y ↦ z (t, y))) := h1.sub h2
  have h12 : ContDiff ℝ n ((s - t)⁻¹ • ((fun y ↦ z (s, y)) - (fun y ↦ z (t, y)))) :=
    hsub.const_smul ((s - t)⁻¹)
  rw [iteratedFDeriv_sub_apply h12.contDiffAt h3.contDiffAt,
    iteratedFDeriv_const_smul_apply (a := (s - t)⁻¹) hsub.contDiffAt,
    iteratedFDeriv_sub_apply h1.contDiffAt h2.contDiffAt]
  by_cases hx : x ∈ K
  · let F (u : ℝ) := W (u, x) - (u - t) • V (t, x)
    have hFd (u : ℝ) : HasDerivAt F (V (u, x) - V (t, x)) u := by
      have hd := (hasDerivAt_test_spatial_jet hz n u x).const_smul (‖x‖ ^ k)
      have hlin := ((hasDerivAt_id u).sub (hasDerivAt_const u t)).smul_const (V (t, x))
      exact hd.sub (by simpa only [Pi.sub_apply, id_eq, sub_zero, one_smul] using hlin)
    have hbound (u : ℝ) (hu : u ∈ J ∩ Metric.ball t r) :
        ‖V (u, x) - V (t, x)‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]
      exact (hnear (u, x) ⟨hu.1, hx⟩ (t, x) ⟨htJ, hx⟩ (by
        simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
          Metric.mem_ball.mp hu.2)).le
    have hmv := ((convex_Icc _ _).inter (convex_ball t r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hFd u).hasDerivWithinAt) hbound
      ⟨htJ, Metric.mem_ball_self hr⟩ hs
    have hres : (s - t)⁻¹ • (F s - F t) =
        ‖x‖ ^ k • ((s - t)⁻¹ •
          (iteratedFDeriv ℝ n (fun y ↦ z (s, y)) x -
            iteratedFDeriv ℝ n (fun y ↦ z (t, y)) x) -
          iteratedFDeriv ℝ n (fun y ↦ backwardTestTimeDeriv z (t, y)) x) := by
      simp only [F, W, V, sub_self, zero_smul, sub_zero]
      rw [smul_comm (s - t) (‖x‖ ^ k), ← smul_sub, ← smul_sub,
        smul_comm (s - t)⁻¹ (‖x‖ ^ k), sub_right_comm, smul_sub,
        inv_smul_smul₀ (sub_ne_zero.mpr hst)]
    have hpos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst)
    rw [← Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k), ← norm_smul, ← hres,
      norm_smul, norm_inv, inv_mul_eq_div]
    exact (div_le_iff₀ hpos).mpr hmv
  · rw [test_spatial_jet_zero hK.isClosed hzs n s hx,
      test_spatial_jet_zero hK.isClosed hzs n t hx,
      test_spatial_jet_zero hK.isClosed hzs' n t hx, sub_self, smul_zero, sub_zero,
      norm_zero, mul_zero]
    exact (half_pos hε).le

/-- The weighted Fourier curve is norm differentiable, with coordinates of the time derivative. -/
theorem hasDerivAt_backwardTestCoordinates (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) (t : ℝ) :
    HasDerivAt (backwardTestCoordinates j hz hc)
      (backwardTestCoordinates j (contDiff_backwardTestTimeDeriv hz)
        (hasCompactSupport_backwardTestTimeDeriv hc) t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := (testCoordinatesCLM j).continuous.continuousAt.tendsto.comp
    (tendsto_slope_backwardTestSlice hz hc t)
  rw [show slope (backwardTestCoordinates j hz hc) t =
      (testCoordinatesCLM j) ∘ slope (backwardTestSlice hz hc) t from by
    funext s
    simp only [slope_def_module, Function.comp_apply, backwardTestCoordinates,
      ContinuousLinearMap.map_smul, map_sub]]
  exact h

/-- The weighted Fourier curve is continuous in the spatial `L²` norm. -/
theorem continuous_backwardTestCoordinates (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) : Continuous (backwardTestCoordinates j hz hc) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_backwardTestCoordinates j hz hc t).continuousAt

/-- The weighted Fourier curve is continuously differentiable in the spatial `L²` norm. -/
theorem contDiff_one_backwardTestCoordinates (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) : ContDiff ℝ 1 (backwardTestCoordinates j hz hc) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_backwardTestCoordinates j hz hc t).differentiableAt, ?_⟩
  rw [show deriv (backwardTestCoordinates j hz hc) =
      backwardTestCoordinates j (contDiff_backwardTestTimeDeriv hz)
        (hasCompactSupport_backwardTestTimeDeriv hc) from
    funext fun t ↦ (hasDerivAt_backwardTestCoordinates j hz hc t).deriv]
  exact continuous_backwardTestCoordinates j _ _

/-- The time support of the weighted Fourier curve lies in the time projection of the test support. -/
theorem tsupport_backwardTestCoordinates_subset (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) :
    tsupport (backwardTestCoordinates j hz hc) ⊆ Prod.fst '' tsupport z := by
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  intro t ht
  by_contra hn
  apply ht
  have hs : backwardTestSlice hz hc t = 0 := by
    ext x
    rw [backwardTestSlice_apply, zero_apply]
    by_contra hx
    exact hn ⟨(t, x), subset_closure hx, rfl⟩
  rw [backwardTestCoordinates, hs, map_zero]

/-- The weighted Fourier curve has compact time support. -/
theorem hasCompactSupport_backwardTestCoordinates (j : ℤ) (hz : ContDiff ℝ ∞ z)
    (hc : HasCompactSupport z) : HasCompactSupport (backwardTestCoordinates j hz hc) :=
  (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_backwardTestCoordinates_subset j hz hc)

end NLW
