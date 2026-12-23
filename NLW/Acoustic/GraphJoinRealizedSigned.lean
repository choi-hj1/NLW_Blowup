module

public import NLW.Acoustic.GraphJoinRealizedLarge
public import NLW.Scalar.HighSeparatedPhysicalTransport

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.WeylJointExtraction
import Mathlib.MeasureTheory.Measure.Sub
import NLW.Scalar.WeylCompactLimit
import NLW.Scalar.PositiveVelocityTightness
import Mathlib.Tactic.Linarith

/-! # Two Fourier fields of the realized large-shift obstruction -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal FourierTransform Topology RealInnerProductSpace InnerProductSpace ComplexOrder Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "ν" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "N₂" => scalarL2Norm

/-- Smoothly keep the high part of the physical bracket, removing only
frequencies in the closed low region of the large-shift estimate. -/
@[expose] def graphJoinSignedCutoff (H : ℝ) (ξ : Space) : ℝ :=
  Real.smoothTransition (H * scalarBracketFrequency ξ - 1)

private theorem graph_join_signed_cutoff_mem (H : ℝ) (ξ : Space) :
    graphJoinSignedCutoff H ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem graph_join_signed_cutoff_zero {H : ℝ} {ξ : Space}
    (h : H * scalarBracketFrequency ξ ≤ 1) : graphJoinSignedCutoff H ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

private theorem graph_join_signed_cutoff_one {H : ℝ} {ξ : Space}
    (h : 2 ≤ H * scalarBracketFrequency ξ) : graphJoinSignedCutoff H ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

private theorem continuous_graph_join_signed_cutoff :
    Continuous (fun z : ℝ × Space ↦ graphJoinSignedCutoff z.1 z.2) := by
  unfold graphJoinSignedCutoff scalarBracketFrequency
  fun_prop

private theorem graph_join_signed_lipschitz_cutoff :
    ∃ L : ℝ≥0, 0 ≤ (L : ℝ) ∧ ∀ (H : ℝ), 0 ≤ H → ∀ x y : Space,
      |graphJoinSignedCutoff H x - graphJoinSignedCutoff H y| ≤
        (L : ℝ) * H * ‖x - y‖ := by
  let χ (s : ℝ) := Real.smoothTransition (s - 1)
  have hs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (x : ℝ) : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hz (x : ℝ) (hx : x ≤ 1) : χ x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)
  have ho (x : ℝ) (hx : 2 ≤ x) : χ x = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hx])
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hs hχb hz ho
  refine ⟨L * ⟨2 * Real.pi, Real.two_pi_pos.le⟩, NNReal.coe_nonneg _, fun H hH x y ↦ ?_⟩
  have hd := hL.dist_le_mul (H * scalarBracketFrequency x) (H * scalarBracketFrequency y)
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hH] at hd
  refine hd.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (graph_join_large_bracket_lipschitz x y) hH) L.coe_nonneg).trans_eq ?_)
  change (L : ℝ) * (H * (2 * Real.pi * ‖x - y‖)) = ((L : ℝ) * (2 * Real.pi)) * H * ‖x - y‖
  ring

private theorem graph_join_signed_high_error
    {h δ : ℝ} (hh : 0 < h) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    let H := carrierScale h δ
    let U := scalarSpatialFourier v
    let Z := fun z : ST ↦ scalarBracketFrequency z.2 • U z
    let Z₁ := fun z : ST ↦ graphJoinSignedCutoff (H z.1) z.2 • Z z
    MemLp Z₁ 2 ν ∧ lpNorm Z₁ 2 ν ≤ adjointBracketNorm v ∧
      lpNorm (Z - Z₁) 2 ν ≤ 2 * adjointLowNorm H v := by
  intro H U Z Z₁
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hZ : MemLp Z 2 ν := hν ▸ (scalarBracketFrequency_plancherel hv hvc).1
  have hbr : Continuous (fun z : ST ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hZm : Measurable Z := hbr.measurable.smul (measurable_scalarSpatialFourier hv.continuous)
  have hχ : Measurable (fun z : ST ↦ graphJoinSignedCutoff (H z.1) z.2) :=
    (continuous_graph_join_signed_cutoff.comp
      (((scale_continuous h δ).comp continuous_fst).prodMk continuous_snd)).measurable
  have hZn : lpNorm Z 2 ν = adjointBracketNorm v := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm hZm.aestronglyMeasurable]
    rfl
  obtain ⟨hZ₁, hn⟩ := memLp_and_lpNorm_le_of_bound (show AEStronglyMeasurable Z₁ ν from (hχ.smul hZm).aestronglyMeasurable)
    hZ zero_le_one (fun z ↦ by
      simp only [Z₁, norm_smul, Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1]
      exact mul_le_mul_of_nonneg_right (graph_join_signed_cutoff_mem _ _).2 (norm_nonneg _))
  refine ⟨hZ₁, by simpa only [one_mul, hZn] using hn, ?_⟩
  let V := fun z : ST ↦
    (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) • U z
  have hV : MemLp V 2 ν := hν ▸ memLp_adjointLowMultiplier (scale_smooth h δ) (scale_pos hh δ) hv hvc
  have hVn : lpNorm V 2 ν = adjointLowNorm H v := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm (hν.symm ▸ hV.aestronglyMeasurable)]
    rfl
  refine ((memLp_and_lpNorm_le_of_bound (show AEStronglyMeasurable (Z - Z₁) ν from (hZm.sub (hχ.smul hZm)).aestronglyMeasurable) hV zero_le_two
    (fun z ↦ ?_)).2).trans_eq (by rw [hVn])
  by_cases hz : H z.1 * scalarBracketFrequency z.2 ≤ 2
  · have hHp := scale_pos hh δ z.1
    have hfreq : scalarBracketFrequency z.2 ≤ 2 * (H z.1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hHp]
      rwa [mul_comm]
    change ‖Z z - graphJoinSignedCutoff (H z.1) z.2 • Z z‖ ≤ 2 * ‖V z‖
    rw [show Z z - graphJoinSignedCutoff (H z.1) z.2 • Z z =
      (1 - graphJoinSignedCutoff (H z.1) z.2) • Z z by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (graph_join_signed_cutoff_mem _ _).2)]
    have hdiff := sub_le_self (1 : ℝ) (graph_join_signed_cutoff_mem (H z.1) z.2).1
    refine (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans ?_
    rw [one_mul, show V z = (H z.1)⁻¹ • U z by
      change (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) • U z = _
      rw [ite_eq_left hz]]
    change ‖scalarBracketFrequency z.2 • U z‖ ≤ 2 * ‖(H z.1)⁻¹ • U z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHp.le),
      Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfreq (norm_nonneg (U z))
  · change ‖Z z - graphJoinSignedCutoff (H z.1) z.2 • Z z‖ ≤ 2 * ‖V z‖
    simp only [graph_join_signed_cutoff_one (le_of_lt (not_le.mp hz)),
      one_smul, sub_self, norm_zero]
    positivity


private theorem graph_join_signed_atom_plateau {r A D : ℝ} {v : CT → ℂ}
    (hv : IsAdjointTest (graphJoinTestBall r) v) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (m : ST → ℝ) (hm : Measurable m)
    (hmA : ∀ t x, |m (t, x)| ≤ A * (1 + ‖x‖))
    (hmD : ∀ t x y, |m (t, x) - m (t, y)| ≤ D * ‖x - y‖)
    (χ : SchwartzMap Space ℂ) (hχ : ∀ x ∈ ball (0 : Space) r, χ x = 1) :
    let Z := fun z : ST ↦ m z • scalarSpatialFourier v z
    lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) Z - Z) 2 ν ≤
      D * (∫ x, ‖x‖ * ‖𝓕 (χ : Space → ℂ) x‖) * N₂ v := by
  intro Z
  let μ := Measure.dirac (0 : Space)
  let a (z : ℝ × Space × Space) : ℂ := (m (z.1, z.2.2) : ℂ)
  have ha : Measurable a := (hm.comp (measurable_fst.prodMk measurable_snd.snd)).complex_ofReal
  have haA (t : ℝ) (q x : Space) : ‖a (t, q, x)‖ ≤ A * (1 + ‖q‖ + ‖x‖) := by
    change ‖(m (t, x) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hmA t x).trans (mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg q]) hA)
  have haD (t : ℝ) (q x y : Space) : ‖a (t, q, x) - a (t, q, y)‖ ≤ D * ‖x - y‖ := by
    change ‖(m (t, x) : ℂ) - (m (t, y) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hmD t x y
  let w (t : ℝ) : SchwartzMap Space ℂ :=
    (hasCompactSupport_scalarSlice v hv.2.1 t).toSchwartzMap (hv.1.comp (contDiff_scalarSliceMap t))
  have hwχ (t : ℝ) (x : Space) : χ x * w t x = w t x := by
    change χ x * v (scalarSliceMap t x) = v (scalarSliceMap t x)
    by_cases hx : v (scalarSliceMap t x) = 0
    · rw [hx, mul_zero]
    · have hb := (hv.2.2 _ (subset_tsupport v hx)).2
      have hx' : x ∈ ball (0 : Space) r := by
        change (levelPhysicalCoordinates (0, (scalarSliceMap t x).2)).2 ∈ ball (0 : Space) r at hb
        simpa only [scalarSliceMap, levelPhysicalCoordinates, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.refl_apply, PiLp.continuousLinearEquiv_symm_apply,
          WithLp.toLp_ofLp] using hb
      rw [hχ x hx', one_mul]
  have hwm : Measurable (fun p : ST ↦ w p.1 p.2) :=
    (hv.1.continuous.comp levelPhysicalCoordinates.symm.continuous).measurable
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hlp : MemLp (spatialFourierSlices (fun p : ST ↦ w p.1 p.2)) 2 ν :=
    hν ▸ memLp_scalarSpatialFourier_test hv.1 hv.2.1
  have he : timeWeylShiftIntegral μ a (spatialFourierSlices (fun p : ST ↦ w p.1 p.2)) = Z := by
    funext z
    simp only [μ, a, Z, timeWeylShiftIntegral, weylShiftIntegral, integral_dirac, smul_zero,
      sub_zero, Complex.real_smul]
    rfl
  have hμ : Integrable (fun x : Space ↦ 1 + ‖x‖) μ := integrable_dirac (by simp)
  have h := (memLp_timeWeyl_output_sub_spatial_cutoff (τ := (volume : Measure ℝ))
    (μ := μ) ha hA hD haA haD hμ χ w hwχ hwm hlp).2
  rw [he] at h
  have hmass : μ.real univ = 1 := by simp [μ, Measure.real_def]
  rw [hmass, one_mul] at h
  rw [← carrier_plancherel_lpNorm hv.1 hv.2.1, hν]
  have hn : lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) Z - Z) 2 ν =
      lpNorm (Z - timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) Z) 2 ν := by
    rw [← lpNorm_neg, neg_sub]
  exact hn.trans_le h


private theorem graph_join_signed_cut_bracket_lipschitz {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hχ : ∀ x y : Space, |graphJoinSignedCutoff H x - graphJoinSignedCutoff H y| ≤ L * H * ‖x - y‖)
    (x y : Space) :
    |graphJoinSignedCutoff H x * scalarBracketFrequency x -
      graphJoinSignedCutoff H y * scalarBracketFrequency y| ≤ (2 * L + 2 * Real.pi) * ‖x - y‖ := by
  wlog hxy : scalarBracketFrequency x ≤ scalarBracketFrequency y generalizing x y with ih
  · simpa only [abs_sub_comm, norm_sub_rev] using ih y x (le_of_not_ge hxy)
  let X := scalarBracketFrequency x
  let Y := scalarBracketFrequency y
  let a := graphJoinSignedCutoff H x
  let b := graphJoinSignedCutoff H y
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hb : b ∈ Icc (0 : ℝ) 1 := graph_join_signed_cutoff_mem _ _
  have ha : |(a - b) * X| ≤ 2 * L * ‖x - y‖ := by
    by_cases hi : 2 ≤ H * X
    · have hj : 2 ≤ H * Y := hi.trans (mul_le_mul_of_nonneg_left hxy hH)
      change |(graphJoinSignedCutoff H x - graphJoinSignedCutoff H y) * X| ≤ _
      rw [graph_join_signed_cutoff_one hi, graph_join_signed_cutoff_one hj, sub_self, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_of_nonneg hX]
      calc
        _ ≤ (L * H * ‖x - y‖) * X := mul_le_mul_of_nonneg_right (hχ x y) hX
        _ = (H * X) * (L * ‖x - y‖) := by ring
        _ ≤ 2 * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right (le_of_not_ge hi) (mul_nonneg hL (norm_nonneg _))
        _ = _ := by ring
  have hbb : |b * (X - Y)| ≤ (2 * Real.pi) * ‖x - y‖ := by
    rw [abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans
      (graph_join_large_bracket_lipschitz x y)
  change |a * X - b * Y| ≤ _
  rw [show a * X - b * Y = (a - b) * X + b * (X - Y) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha hbb)

private theorem graph_join_signed_fourier_zero {r : ℝ} {v : CT → ℂ}
    (hv : IsAdjointTest (graphJoinTestBall r) v) {z : ST} (hz : z.1 ≤ 0) :
    scalarSpatialFourier v z = 0 := by
  have h (x : Space) : v (scalarSliceMap z.1 x) = 0 := by
    by_contra hc
    exact (not_lt_of_ge hz) ((hv.2.2 _ (subset_tsupport v hc)).1)
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, h, smul_zero, integral_zero]

private theorem graph_join_signed_cut_atom_local {r h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall r) v)
    {L : ℝ≥0} (hL : ∀ (H : ℝ), 0 ≤ H → ∀ x y : Space,
      |graphJoinSignedCutoff H x - graphJoinSignedCutoff H y| ≤ (L : ℝ) * H * ‖x - y‖)
    (χ : SchwartzMap Space ℂ) (hχ : ∀ x ∈ ball (0 : Space) r, χ x = 1) :
    let Z := fun z : ST ↦ graphJoinSignedCutoff (carrierScale h δ z.1) z.2 • scalarSpatialFourier v z
    lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) Z - Z) 2 ν ≤
      ((L : ℝ) * h) * (∫ x, ‖x‖ * ‖𝓕 (χ : Space → ℂ) x‖) * N₂ v := by
  intro Z
  let H (t : ℝ) := carrierScale h δ (max t 0)
  have hH (t : ℝ) := carrierScale_mem_Icc hh.le hδ (le_max_right t 0)
  let m (z : ST) := graphJoinSignedCutoff (H z.1) z.2
  have hm : Measurable m :=
    (continuous_graph_join_signed_cutoff.comp
      (((scale_continuous h δ).comp (continuous_fst.max continuous_const)).prodMk continuous_snd)).measurable
  have hA (t : ℝ) (x : Space) : |m (t, x)| ≤ 1 * (1 + ‖x‖) := by
    rw [abs_of_nonneg (graph_join_signed_cutoff_mem _ _).1, one_mul]
    exact (graph_join_signed_cutoff_mem _ _).2.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hD (t : ℝ) (x y : Space) : |m (t, x) - m (t, y)| ≤ (L : ℝ) * h * ‖x - y‖ :=
    (hL _ (hH t).1 x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hH t).2 L.coe_nonneg) (norm_nonneg _))
  have he : (fun z : ST ↦ m z • scalarSpatialFourier v z) = Z := by
    funext z
    by_cases hz : 0 ≤ z.1
    · simp only [m, H, max_eq_left hz, Z]
    · simp only [graph_join_signed_fourier_zero hv (le_of_not_ge hz), smul_zero, Z]
  simpa only [he] using graph_join_signed_atom_plateau hv zero_le_one (mul_nonneg L.coe_nonneg hh.le)
    m hm hA hD χ hχ

private theorem graph_join_signed_cut_bracket_atom_local {r h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall r) v)
    {L : ℝ≥0} (hL : ∀ (H : ℝ), 0 ≤ H → ∀ x y : Space,
      |graphJoinSignedCutoff H x - graphJoinSignedCutoff H y| ≤ (L : ℝ) * H * ‖x - y‖)
    (χ : SchwartzMap Space ℂ) (hχ : ∀ x ∈ ball (0 : Space) r, χ x = 1) :
    let Z := fun z : ST ↦ graphJoinSignedCutoff (carrierScale h δ z.1) z.2 •
      (scalarBracketFrequency z.2 • scalarSpatialFourier v z)
    lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) Z - Z) 2 ν ≤
      (2 * (L : ℝ) + 2 * Real.pi) * (∫ x, ‖x‖ * ‖𝓕 (χ : Space → ℂ) x‖) * N₂ v := by
  intro Z
  let H (t : ℝ) := carrierScale h δ (max t 0)
  have hH (t : ℝ) := carrierScale_mem_Icc hh.le hδ (le_max_right t 0)
  let m (z : ST) := graphJoinSignedCutoff (H z.1) z.2 * scalarBracketFrequency z.2
  have hbr : Continuous (fun z : ST ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hm : Measurable m :=
    ((continuous_graph_join_signed_cutoff.comp
      (((scale_continuous h δ).comp (continuous_fst.max continuous_const)).prodMk continuous_snd)).mul
      hbr).measurable
  have hA (t : ℝ) (x : Space) : |m (t, x)| ≤ (1 + 2 * Real.pi) * (1 + ‖x‖) := by
    have hz : scalarBracketFrequency (0 : Space) = 1 := by simp [scalarBracketFrequency]
    have hh := (le_abs_self (scalarBracketFrequency x - scalarBracketFrequency 0)).trans
      (graph_join_large_bracket_lipschitz x 0)
    rw [hz, sub_zero] at hh
    change |graphJoinSignedCutoff (H t) x * scalarBracketFrequency x| ≤ _
    rw [abs_of_nonneg (mul_nonneg (graph_join_signed_cutoff_mem _ _).1
      (show 0 ≤ scalarBracketFrequency x from Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (show 0 ≤ scalarBracketFrequency x from Real.sqrt_nonneg _)
      (graph_join_signed_cutoff_mem _ _).2).trans (by linarith only [hh, norm_nonneg x, Real.two_pi_pos])
  have hD (t : ℝ) (x y : Space) : |m (t, x) - m (t, y)| ≤ (2 * (L : ℝ) + 2 * Real.pi) * ‖x - y‖ :=
    graph_join_signed_cut_bracket_lipschitz L.coe_nonneg (hH t).1 (hL _ (hH t).1) x y
  have he : (fun z : ST ↦ m z • scalarSpatialFourier v z) = Z := by
    funext z
    by_cases hz : 0 ≤ z.1
    · simp only [m, H, max_eq_left hz, Z, mul_smul]
    · simp only [graph_join_signed_fourier_zero hv (le_of_not_ge hz), smul_zero, Z]
  simpa only [he] using graph_join_signed_atom_plateau hv (A := 1 + 2 * Real.pi)
    (by positivity) (by positivity) m hm hA hD χ hχ


private theorem graph_join_signed_cutoff_escape
    {δ : ℝ} (hδ : 0 ≤ δ) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → ST → ℂ} (hvm : ∀ n, Measurable (v n))
    (hv : ∀ n, MemLp (v n) 2 ν) {C : ℝ} (hC : ∀ n, lpNorm (v n) 2 ν ≤ C)
    (hpos : ∀ n z, z.1 ≤ 0 → v n z = 0) :
    free_of_bounded_frequencies ν
      (fun n (z : ST) ↦ graphJoinSignedCutoff (carrierScale (h n) δ z.1) z.2 • v n z) := by
  let X n (z : ST) := graphJoinSignedCutoff (carrierScale (h n) δ z.1) z.2 • v n z
  have hXm (n : ℕ) : Measurable (X n) :=
    (continuous_graph_join_signed_cutoff.comp
      (((scale_continuous (h n) δ).comp continuous_fst).prodMk continuous_snd)).measurable.smul (hvm n)
  have huv (n : ℕ) : MemLp (X n) 2 ν ∧ lpNorm (X n) 2 ν ≤ lpNorm (v n) 2 ν := by
    simpa only [one_mul] using memLp_and_lpNorm_le_of_bound (hXm n).aestronglyMeasurable
      (hv n) zero_le_one (fun z ↦ by
        change ‖graphJoinSignedCutoff (carrierScale (h n) δ z.1) z.2 • v n z‖ ≤ 1 * ‖v n z‖
        rw [norm_smul, Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1]
        exact mul_le_mul_of_nonneg_right (graph_join_signed_cutoff_mem _ _).2 (norm_nonneg _))
  refine ⟨fun n ↦ (huv n).1, ⟨C, fun n ↦ (huv n).2.trans (hC n)⟩, fun R ↦ ?_⟩
  let B := Real.sqrt (1 + (2 * Real.pi) ^ 2 * (max 0 R) ^ 2)
  have hB (ξ : Space) (hξ : japaneseBracket ξ ≤ R) : scalarBracketFrequency ξ ≤ B := by
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_japaneseBracket ξ).trans
        (hξ.trans (le_max_right _ _))) _) (sq_nonneg _))
  have hlim : Tendsto (fun n ↦ h n * B) atTop (𝓝 0) :=
    by simpa only [zero_mul] using hh₀.mul_const B
  have he : ∀ᶠ n in atTop, h n * B < 1 := hlim.eventually (gt_mem_nhds zero_lt_one)
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  have hf : {z : ST | japaneseBracket z.2 ≤ R}.indicator (X n) = 0 := by
    funext z
    by_cases hz : japaneseBracket z.2 ≤ R
    · rw [indicator_of_mem hz]
      by_cases ht : z.1 ≤ 0
      · change _ • v n z = _
        rw [hpos n z ht, smul_zero, Pi.zero_apply]
      · have hH := carrierScale_mem_Icc (hh n).le hδ (le_of_not_ge ht : 0 ≤ z.1)
        have hu : carrierScale (h n) δ z.1 * scalarBracketFrequency z.2 ≤ 1 :=
          (mul_le_mul hH.2 (hB z.2 hz) (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _)
            (hh n).le).trans hn.le
        change graphJoinSignedCutoff (carrierScale (h n) δ z.1) z.2 • v n z = _
        rw [graph_join_signed_cutoff_zero hu, zero_smul, Pi.zero_apply]
    · rw [indicator_of_notMem (show z ∉ {z : ST | japaneseBracket z.2 ≤ R} from hz), Pi.zero_apply]
  rw [hf, lpNorm_zero]

local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)

/-- The moving high cutoff applied to the spatial bracket and to the actual
transport velocity of the test. The first entry uses the ordinary physical
bracket, rather than the Weyl square root of the variable metric. -/
@[expose] def graphJoinSignedBracketPair (F : Ftest) (δ h : ℝ) (v : CT → ℂ) :
    (ST → ℂ) × (ST → ℂ) :=
  (fun z ↦ graphJoinSignedCutoff (carrierScale h δ z.1) z.2 •
      (scalarBracketFrequency z.2 • scalarSpatialFourier v z),
    fun z ↦ graphJoinSignedCutoff (carrierScale h δ z.1) z.2 •
      scalarSpatialFourier (scalarTransport (F.B δ 0 1 h 0) v) z)

/-- The two high fields of a fixed-shift obstruction both escape bounded
frequencies and are spatially localized by any common plateau. The
displacement field retains the nonzero bracket mass. -/
theorem graph_join_realized_signed_bracket_pair
    {δ c₀ c₁ K r : ℝ} (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (F : ℕ → Ftest) (hF : ∀ n, (F n).EnergyBounds δ 0 1 K) {c : ℝ} (hc : c ∈ Icc c₀ c₁)
    {h : ℕ → ℝ} {v : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (h n) δ) (v n) = 1)
    (hR : ∀ n, N₂ ((F n).operator δ 0 1 (h n) 0 c (v n)) ≤ 1)
    (hzero : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hεb : ∀ n, ε ≤ adjointBracketNorm (v n))
    (χ : SchwartzMap Space ℂ) (hχ : ∀ x ∈ ball (0 : Space) r, χ x = 1) :
    let X := fun n ↦ (graphJoinSignedBracketPair (F n) δ (h n) (v n)).1
    let Y := fun n ↦ (graphJoinSignedBracketPair (F n) δ (h n) (v n)).2
    let plateau := timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1)
    (∀ n, Measurable (X n) ∧ Measurable (Y n)) ∧
    free_of_bounded_frequencies ν X ∧ free_of_bounded_frequencies ν Y ∧
    Tendsto (fun n ↦ lpNorm (plateau (X n) - X n) 2 ν) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ lpNorm (plateau (Y n) - Y n) 2 ν) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ε / 2 ≤ lpNorm (X n) 2 ν := by
  intro X Y plateau
  let D n := scalarTransport ((F n).B δ 0 1 (h n) 0) (v n)
  have hD (n : ℕ) : IsAdjointTest (graphJoinTestBall r) (D n) := by
    have ht := isTest_transport ((hF n).smooth_drift (h n) (hh n) 0)
      (show IsTest (v n) from ⟨(hv n).1, (hv n).2.1⟩)
    exact ⟨ht.1, ht.2, fun x hx ↦ (hv n).2.2 x (tsupport_scalarTransport_subset _ _ hx)⟩
  let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
  let T n := scalarSpatialFourier (D n)
  have hm (n : ℕ) : Measurable (fun z : ST ↦ graphJoinSignedCutoff (carrierScale (h n) δ z.1) z.2) :=
    (continuous_graph_join_signed_cutoff.comp
      (((scale_continuous (h n) δ).comp continuous_fst).prodMk continuous_snd)).measurable
  have hZfree := graph_join_large_bracket_escape hv (fun n ↦ by
    have he := hn n
    unfold adjointLargeNorm at he
    linarith only [he, scalarL2Norm_nonneg (scalarTimeDeriv (v n)),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (h n) δ) (v n) from scalarL2Norm_nonneg _]) hzero
  have hbr : Continuous (fun z : ST ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hZm (n : ℕ) : Measurable (Z n) :=
    hbr.measurable.smul (measurable_scalarSpatialFourier (hv n).1.continuous)
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hTm (n : ℕ) : Measurable (T n) := measurable_scalarSpatialFourier (hD n).1.continuous
  have hTp (n : ℕ) : MemLp (T n) 2 ν := hν ▸ memLp_scalarSpatialFourier_test (hD n).1 (hD n).2.1
  have hTn (n : ℕ) : lpNorm (T n) 2 ν = N₂ (D n) := by
    rw [← hν]
    exact carrier_plancherel_lpNorm (hD n).1 (hD n).2.1
  let C := 4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)
  have hK := (hF 0).nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDB (n : ℕ) : N₂ (D n) ≤ Real.sqrt (3 * C) := by
    let B := adjointBracketNorm (v n)
    let J := adjointInverseScaleNorm (carrierScale (h n) δ) (v n)
    have hA : 0 ≤ N₂ (scalarTimeDeriv (v n)) := scalarL2Norm_nonneg _
    have he : B + N₂ (scalarTimeDeriv (v n)) + J = 1 := hn n
    have hB₀ : 0 ≤ B := scalarL2Norm_nonneg _
    have hJ₀ : 0 ≤ J := scalarL2Norm_nonneg _
    have hJ : J ≤ 1 := by linarith only [he, hA, hB₀]
    have hB : B ≤ 1 := by linarith only [he, hA, hJ₀]
    have hW : N₂ (v n) ≤ 1 := (bracket_bounds (hv n).1 (hv n).2.1).1.trans hB
    have hp := mul_le_mul (hR n) hW (scalarL2Norm_nonneg _) zero_le_one
    have hb := pow_le_pow_left₀ hB₀ hB 2
    have hj := pow_le_pow_left₀ hJ₀ hJ 2
    have htime := graph_join_large_uniform_time_sq_le (F n) hδ (hF n) hc₀ (h n) (hh n) 0 c hc
      (v n) (hv n).1 (hv n).2.1
    change N₂ (D n) ^ 2 + N₂ (scalarTimeDeriv (v n)) ^ 2 ≤ C *
      (B ^ 2 + J ^ 2 + N₂ ((F n).operator δ 0 1 (h n) 0 c (v n)) * N₂ (v n)) at htime
    apply Real.le_sqrt_of_sq_le
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (htime.trans ((mul_le_mul_of_nonneg_left (by linarith only [hb, hj, hp]) hC).trans_eq (mul_comm _ _)))
  have hZloc (n : ℕ) (z : ST) (hz : z.1 ≤ 0) : Z n z = 0 := by
    simp only [Z, graph_join_signed_fourier_zero (hv n) hz, smul_zero]
  have hTloc (n : ℕ) (z : ST) (hz : z.1 ≤ 0) : T n z = 0 :=
    graph_join_signed_fourier_zero (hD n) hz
  obtain ⟨Cz, hCz⟩ := hZfree.2.1
  obtain ⟨L, _, hL⟩ := graph_join_signed_lipschitz_cutoff
  let M := ∫ x, ‖x‖ * ‖𝓕 (χ : Space → ℂ) x‖
  have hz₁ (n : ℕ) : lpNorm (plateau (X n) - X n) 2 ν ≤ (2 * (L : ℝ) + 2 * Real.pi) * M * N₂ (v n) :=
    graph_join_signed_cut_bracket_atom_local (hh n) hδ.le (hv n) hL χ hχ
  have hz₂ (n : ℕ) : lpNorm (plateau (Y n) - Y n) 2 ν ≤
      (L : ℝ) * (M * Real.sqrt (3 * C)) * h n := by
    refine (graph_join_signed_cut_atom_local (hh n) hδ.le (hD n) hL χ hχ).trans ?_
    calc
      (L : ℝ) * h n * M * N₂ (D n) ≤ (L : ℝ) * h n * M * Real.sqrt (3 * C) :=
        mul_le_mul_of_nonneg_left (hDB n) (mul_nonneg (mul_nonneg L.coe_nonneg (hh n).le)
          (integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = _ := by ring
  refine ⟨fun n ↦ ⟨(hm n).smul (hZm n), (hm n).smul (hTm n)⟩,
    graph_join_signed_cutoff_escape hδ.le hh hh₀ hZm hZfree.1 hCz hZloc,
    graph_join_signed_cutoff_escape hδ.le hh hh₀ hTm hTp (fun n ↦ (hTn n).trans_le (hDB n)) hTloc,
    squeeze_zero (fun _ ↦ lpNorm_nonneg) hz₁ (by simpa only [mul_zero] using hzero.const_mul _),
    squeeze_zero (fun _ ↦ lpNorm_nonneg) hz₂ (by simpa only [mul_zero] using hh₀.const_mul _), ?_⟩
  have hsmall : ∀ᶠ n in atTop, adjointLowNorm (carrierScale (h n) δ) (v n) < ε / 4 :=
    hlow.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn'
  obtain ⟨hX, _, herr⟩ := graph_join_signed_high_error (δ := δ) (hh n) (hv n).1 (hv n).2.1
  have htri : lpNorm ((Z n - X n) + X n) 2 ν ≤ lpNorm (Z n - X n) 2 ν + lpNorm (X n) 2 ν :=
    lpNorm_add_le ((hZfree.1 n).sub hX) (by norm_num)
  rw [sub_add_cancel] at htri
  have hZn : lpNorm (Z n) 2 ν = adjointBracketNorm (v n) := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm (hZm n).aestronglyMeasurable]
    rfl
  change lpNorm (Z n) 2 ν ≤ lpNorm (Z n - X n) 2 ν + lpNorm (X n) 2 ν at htri
  rw [hZn] at htri
  change lpNorm (Z n - X n) 2 ν ≤ _ at herr
  linarith only [htri, herr, hn', hεb n]


/-- The compact Weyl extraction now uses both high Fourier fields.
The trace is strictly positive because the moving high cutoff preserves
spatial bracket mass. The third and fourth polarizations test both mixed
entries, so the matrix contains the current as well as the two diagonals. -/
theorem exists_graph_join_realized_signed_bracket_measure
    {δ c₀ c₁ K r : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (F : ℕ → Ftest) (hF : ∀ n, (F n).EnergyBounds δ 0 1 K) {c : ℝ} (hc : c ∈ Icc c₀ c₁)
    {h : ℕ → ℝ} {v : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (h n) δ) (v n) = 1)
    (hR : ∀ n, N₂ ((F n).operator δ 0 1 (h n) 0 c (v n)) ≤ 1)
    (hzero : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hεb : ∀ n, ε ≤ adjointBracketNorm (v n))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (s : ℕ → ℝ) :
    let p := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
    let H := fun n ↦ carrierScale (h n) δ
    let N := fun n a ↦ max 1 (Real.log (1 / H n a))
    let X := fun n ↦ (graphJoinSignedBracketPair (F n) δ (h n) (v n)).1
    let Y := fun n ↦ (graphJoinSignedBracketPair (F n) δ (h n) (v n)).2
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let S := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure S) (E : ℝ), StrictMono σ ∧ (ε / 2) ^ 2 ≤ E ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      Tendsto (fun n ↦ lpNorm (X (σ n)) 2 ν ^ 2 + lpNorm (Y (σ n)) 2 ν ^ 2) atTop (𝓝 E) ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (weylLpPolarization (X (σ n)) (Y (σ n)) j)) atTop (𝓝 (∫ x : S, q x ∂μ j)) := by
  intro p H N X Y χ ρ S
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec hr (lt_add_one r)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ₁ (x : Space) : ℂ := χ x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let χs := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hχsEq (x : Space) : χs x = (χ x : ℂ) := rfl
  have hχs₁ (x : Space) (hx : x ∈ ball (0 : Space) r) : χs x = 1 := by
    rw [hχsEq]
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 1
    rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ x = 1 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]
  obtain ⟨hm, hX, hY, hXl, hYl, hpos⟩ := graph_join_realized_signed_bracket_pair
    hδ hc₀ F hF hc hh hh₀ hv hn hR hzero hlow hε hεb χs hχs₁
  have hp (n : ℕ) : Measurable (p n) := by
    apply Continuous.measurable
    unfold p graphJoinLargeRebasedPhase
    fun_prop
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (h n) δ).measurable
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hHm n)).log)
  have hloc (j : Fin 2) :
      let f := (![X, Y] : Fin 2 → ℕ → ST → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (χs : Space → ℂ) z.2.1) (f n) - f n) 2 ν) atTop (𝓝 0) := by
    obtain hj | hj : j = 0 ∨ j = 1 := by omega
    · simpa only [hj, Matrix.cons_val_zero] using hXl
    · simpa only [hj, Matrix.cons_val_one, Matrix.cons_val_zero] using hYl
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (r + 1)
  obtain ⟨σ, μ, E, hσ, _, hfin, hreg, hμ, htrace, hlim, hpair⟩ :=
    exists_subseq_weylLp_matrix_measure (τ := (volume : Measure ℝ)) (r := r + 1) (R := R)
      hR hκ hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ ball_subset_closedBall (hχK hx))
      hρs' hρb' zero_lt_one zero_le_two hlo hhi hp
      (fun n a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) a) hHm
      (fun n a ↦ (scale_pos (hh n) δ a).le) hNm
      (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n a))))
      χs hχsEq (fun n ↦ (hm n).1) (fun n ↦ (hm n).2) hX hY hloc
  have he : (ε / 2) ^ 2 ≤ E := by
    apply ge_of_tendsto hlim
    filter_upwards [hσ.tendsto_atTop.eventually hpos] with n hn
    exact (pow_le_pow_left₀ (by positivity) hn 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨σ, μ, E, hσ, he, hfin, hreg, hμ, htrace, hlim, hpair⟩

/-- The real mixed pairing and the orientation-sensitive current are
recovered from the two off-diagonal polarizations of the same matrix. -/
theorem graph_join_signed_measure_mixed_entries
    {S : Type*} [MeasurableSpace S] (μ : Fin 4 → Measure S) (s : Set S) :
    ((weylMatrixMeasure μ s) 0 1).re = ((μ 2).real s - (μ 0).real s - (μ 1).real s) / 2 ∧
    ((weylMatrixMeasure μ s) 0 1).im = ((μ 0).real s + (μ 1).real s - (μ 3).real s) / 2 := by
  simp [weylMatrixMeasure, weylPolarizationMatrix]


/-- The frozen evaluation of a physically supported drift is a compact
spatial perturbation for every time slice, including on translated orbits. -/
theorem graph_join_frozen_drift_slice_compact
    {δ h k R : ℝ} (hδ : δ ≠ 0) (hh : 0 < h) (hk : 0 < k)
    {B : Fin 3 → ST → ℝ} (hB : ∀ i (z : ST), z.2 ∉ closedBall (0 : Space) R → B i z = 0)
    (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ) (i : Fin 3) (t : ℝ) :
    let F := graphJoinFrozenProfiles δ h B d W V
    HasCompactSupport (F.B δ 0 1 k 0 i ∘ scalarSliceMap t) := by
  intro F
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro x hx
  by_contra hnot
  apply hx
  rw [Function.comp_apply, (graph_join_frozen_profiles_translate
    (B := B) (d := d) (W := W) (V := V) 0 1 0 hh hk hδ).1]
  apply hB
  have he : (levelPhysicalCoordinates (scalarSliceMap t x) + (Real.log (h / k) / δ, 0)).2 = x := by
    change (levelPhysicalCoordinates (scalarSliceMap t x)).2 + 0 = x
    simp only [scalarSliceMap, levelPhysicalCoordinates, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_apply, PiLp.continuousLinearEquiv_symm_apply,
      WithLp.toLp_ofLp, add_zero]
  rwa [he]

/-- The exact evaluated angular Fourier rows of the frozen physical operator.
The multiplication potential is evaluated in the same cutoff coordinates as
the drift and the metric. The second row retains the full residual and the
exact damping of the transport velocity. -/
theorem graph_join_realized_high_angular_rows
    {δ h k K R : ℝ} (hδ : δ ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (B : Fin 3 → ST → ℝ) (hB : ∀ i (z : ST), z.2 ∉ closedBall (0 : Space) R → B i z = 0)
    (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ)
    (hF : (graphJoinFrozenProfiles δ h B d W V).EnergyBounds δ 0 1 K)
    {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (c t : ℝ) (ξ : Space) :
    let F := graphJoinFrozenProfiles δ h B d W V
    let B₁ := F.B δ 0 1 k 0
    let d₁ := F.b δ 0 1 k 0
    let Q := fun z : CT ↦ (carrierScale k δ z.1)⁻¹ ^ 2 * F.V₀ δ k z.1 + F.W₀ δ 0 1 k 0 z
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity (fun _ _ ↦ 0) B₁)
    let b := fun s z x ↦ -Complex.I * q s (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm x)
    let μ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let u := scalarTransport B₁ v
    weylFourierDrift μ b (fun s x ↦ physicalCarrierAngularProfile v (s, x)) t ξ =
      physicalCarrierAngularProfile u (t, ξ) ∧
    physicalCarrierAngularProfile (F.operator δ 0 1 k 0 c v) (t, ξ) =
      weylFourierDrift μ b (fun s x ↦ physicalCarrierAngularProfile u (s, x)) t ξ +
        (2 * c) • physicalCarrierAngularProfile u (t, ξ) +
        physicalCarrierAngularProfile (scalarDivergenceOperator d₁ v) (t, ξ) +
        physicalCarrierAngularProfile (fun y ↦ (Q y + c ^ 2) • v y) (t, ξ) := by
  intro F B₁ d₁ Q q b μ u
  have hb := hF.smooth_drift k hk 0
  have hd := hF.smooth_metric k hk 0
  have hbc (i : Fin 3) (a : ℝ) : HasCompactSupport (B₁ i ∘ scalarSliceMap a) :=
    graph_join_frozen_drift_slice_compact hδ hh hk hB d W V i a
  have hH := scale_continuous k δ
  have hHn : Continuous (fun z : CT ↦ (carrierScale k δ z.1)⁻¹) :=
    (hH.comp continuous_fst).inv₀ (fun z ↦ (scale_pos hk δ z.1).ne')
  have hQ : Continuous Q :=
    ((hHn.pow 2).mul ((hF.continuous_rapid.comp
      (continuous_const.div (continuous_const.mul hH)
        (fun t ↦ mul_ne_zero hδ (scale_pos hk δ t).ne'))).comp continuous_fst)).add
      (hF.continuous_slow k hk 0)
  have hB₁ : (fun i (y : CT) ↦ (0 : ℝ) + B₁ i y) = B₁ := by
    funext i y
    exact zero_add _
  constructor
  · have he := weylFourierDrift_high_physical_profile (b₀ := fun _ _ ↦ 0) (b₁ := B₁)
      (fun _ ↦ contDiff_const) hb hbc hv hvc t ξ
    dsimp only at he
    rw [hB₁] at he
    exact he
  · have he := high_physical_angular_adjoint_residual (b₀ := fun _ _ ↦ 0) (b₁ := B₁)
      (fun _ ↦ contDiff_const) hb hbc hd hQ hv hvc c t ξ
    dsimp only at he
    rw [hB₁] at he
    exact he


/-- Positive sign masses are determined by the same four polarization
measures. Their sum is half the trace, and their difference is the signed
current with the positive-frequency sign first. -/
theorem exists_graph_join_signed_bracket_sign_measures
    {S : Type*} [MeasurableSpace S] (μ : Fin 4 → Measure S) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) :
    ∃ μPlus μMinus : Measure S, IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      μPlus = (1 / 4 : ℝ≥0) • μ 3 ∧
      μPlus + μMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧
      ∀ s, μPlus.real s - μMinus.real s = -((weylMatrixMeasure μ s) 0 1).im := by
  let p := (1 / 4 : ℝ≥0) • μ 3
  let a := (1 / 2 : ℝ≥0) • (μ 0 + μ 1)
  have hp : p ≤ a := by
    apply Measure.le_iff.mpr
    intro s hs
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hμ s hs)).2
      (![1, -Complex.I] : Fin 2 → ℂ)
    have hq := (Complex.nonneg_iff.mp h).1
    change 0 ≤
      (star (![1, -Complex.I] : Fin 2 → ℂ) ⬝ᵥ
        (weylPolarizationMatrix (fun j ↦ (μ j).real s) *ᵥ ![1, -Complex.I])).re at hq
    rw [polarization_quadratic] at hq
    norm_num [weylPolarizationWeights, Fin.sum_univ_succ, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] at hq
    apply (ENNReal.toReal_le_toReal (measure_ne_top p s) (measure_ne_top a s)).mp
    change p.real s ≤ a.real s
    simp only [p, a, measureReal_nnreal_smul_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [measureReal_add_apply (measure_ne_top (μ 0) s) (measure_ne_top (μ 1) s)]
    linarith only [hq]
  have ha : p + (a - p) = a := (add_comm _ _).trans (Measure.sub_add_cancel_of_le hp)
  refine ⟨p, a - p, inferInstance, inferInstance, rfl, ha, fun s ↦ ?_⟩
  have hs := congrArg (fun m : Measure S ↦ m.real s) ha
  rw [measureReal_add_apply] at hs
  have him := (graph_join_signed_measure_mixed_entries μ s).2
  have hp' : p.real s = (1 / 4) * (μ 3).real s := by
    simp only [p, measureReal_nnreal_smul_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have ha' : a.real s = (1 / 2) * ((μ 0).real s + (μ 1).real s) := by
    simp only [a, measureReal_nnreal_smul_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [measureReal_add_apply (measure_ne_top (μ 0) s) (measure_ne_top (μ 1) s)]
  linarith only [hs, him, hp', ha']


/-- The moving cutoff can be differentiated on the evaluated physical
velocity row before an upper Fourier truncation. This identifies the
forcing and the moving-cutoff term without introducing a diagonal
transport identity as a hypothesis. -/
theorem graph_join_realized_high_projected_velocity_row
    {δ h k K R : ℝ} (hδ : δ ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (B : Fin 3 → ST → ℝ) (hB : ∀ i (z : ST), z.2 ∉ closedBall (0 : Space) R → B i z = 0)
    (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ)
    (hF : (graphJoinFrozenProfiles δ h B d W V).EnergyBounds δ 0 1 K)
    {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (c t : ℝ) (ξ : Space) :
    let F := graphJoinFrozenProfiles δ h B d W V
    let B₁ := F.B δ 0 1 k 0
    let d₁ := F.b δ 0 1 k 0
    let Q := fun z : CT ↦ (carrierScale k δ z.1)⁻¹ ^ 2 * F.V₀ δ k z.1 + F.W₀ δ 0 1 k 0 z
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity (fun _ _ ↦ 0) B₁)
    let b := fun s z x ↦ -Complex.I * q s (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm x)
    let μ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let u := scalarTransport B₁ v
    let H := carrierScale k δ
    let y := fun s x ↦ physicalCarrierAngularProfile u (s, x)
    let f := physicalCarrierAngularProfile (F.operator δ 0 1 k 0 c v) (t, ξ)
    let G := physicalCarrierAngularProfile (scalarDivergenceOperator d₁ v) (t, ξ)
    let P := physicalCarrierAngularProfile (fun z ↦ (Q z + c ^ 2) • v z) (t, ξ)
    HasDerivAt (fun s ↦ carrierP χ (H s) ξ • y s ξ)
      (carrierP χ (H t) ξ •
        (f - Complex.I * weylFourierOp μ (b t) (y t) ξ - (2 * c) • y t ξ - G - P) +
        (deriv χ (H t * japaneseBracket ξ) * (-δ * (H t * japaneseBracket ξ))) • y t ξ) t := by
  intro F B₁ d₁ Q q b μ u H y f G P
  have hb := hF.smooth_drift k hk 0
  have hu : IsTest u := isTest_transport hb ⟨hv, hvc⟩
  have hUnprojected := hasDerivAt_compactPhysicalAngularFourierSlice hu.1 hu.2 t ξ
  simp_rw [high_physical_compact_angular_profile] at hUnprojected
  have hProj := hasDerivAt_high_physical_projected_velocity hb hv hvc hχ k δ t ξ
  have hEq := (graph_join_realized_high_angular_rows hδ hh hk B hB d W V hF hv hvc c t ξ).2
  change f = weylFourierDrift μ b y t ξ + (2 * c) • y t ξ + G + P at hEq
  have he : physicalCarrierAngularProfile (fun z ↦ fderiv ℝ u z (1, 0)) (t, ξ) =
      f - Complex.I * weylFourierOp μ (b t) (y t) ξ - (2 * c) • y t ξ - G - P := by
    rw [weylFourierDrift, hUnprojected.deriv] at hEq
    linear_combination -hEq
  change HasDerivAt (fun s ↦ carrierP χ (H s) ξ • y s ξ)
    (carrierP χ (H t) ξ • physicalCarrierAngularProfile (fun z ↦ fderiv ℝ u z (1, 0)) (t, ξ) +
      (deriv χ (H t * japaneseBracket ξ) * (-δ * (H t * japaneseBracket ξ))) • y t ξ) t at hProj
  rwa [he] at hProj

end NLW
