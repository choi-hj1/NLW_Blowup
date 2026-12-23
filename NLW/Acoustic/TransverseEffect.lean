module

public import NLW.Acoustic.ScaledModelEstimate
public import NLW.Acoustic.TransverseBoost
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Acoustic.TransverseAverage
import NLW.Acoustic.TransverseCurve
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The transverse effect along an entire comparison curve

Scalar radial derivative bounds and the expansion at the upper radius
give a trapped solution of the exact incoming phase equation. The model
residual controls the angular Laplacian averaged in phase time along the curve.
-/

public section

open Set Function ContinuousLinearMap
open scoped ContDiff NNReal

namespace NLW

private theorem transverse_jet_small {α B R x : ℝ} (hα : 0 < α)
    (hsmall : α * B ^ 2 ≤ 1 / 2) (hx : x ∈ Icc 0 B) (hR : R ≤ B) :
    α * R * x ≤ 1 / 2 := by
  calc
    α * R * x ≤ α * B * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR hα.le) hx.1
    _ ≤ α * B * B := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hα.le (hx.1.trans hx.2))
    _ = α * B ^ 2 := by ring
    _ ≤ 1 / 2 := hsmall

private theorem transverse_alpha_mul_le {α B : ℝ} (hα : 0 < α) (hB : 1 ≤ B)
    (hsmall : α * B ^ 2 ≤ 1 / 2) : α * B ≤ 1 / 2 := by
  have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ α * B by exact mul_nonneg hα.le (zero_le_one.trans hB))
  nlinarith only [h, hsmall]

private theorem transverse_graph_eval_hasFDerivAt {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) (v : ℝ × ℝ × Space) :
    HasFDerivAt (fun z ↦ fderiv ℝ G z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt

/-- Bounds on the scalar graph coefficients and their radial derivatives give
an entire incoming comparison curve in the open radial strip. The core estimate
compares the radial coefficient at the upper radius with its first two expansion terms. -/
theorem exists_entire_incoming_phase_curve {G : ℝ × ℝ × Space → ℝ}
    {α K L B : ℝ} (ang : UnitSphere) (hα : 0 < α) (hK : 0 < K) (hL : 0 < L)
    (hB : 1 ≤ B) (hKB : K ≤ B) (hsmall : α * B ^ 2 ≤ 1 / 2)
    (hG : ∀ a x, x ∈ Icc 0 K → ContDiffAt ℝ 2 G (a, x, (ang : Space)))
    (hR : ∀ a x, x ∈ Icc 0 K → B⁻¹ ≤ phaseGraphRadial G (a, x, (ang : Space)) ∧
      phaseGraphRadial G (a, x, (ang : Space)) ≤ B)
    (hq : ∀ a x, x ∈ Icc 0 K → |fderiv ℝ G (a, x, (ang : Space)) (1, 0, 0)| ≤ B)
    (hκq : ∀ a x, x ∈ Icc 0 K →
      |fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (0, 1, 0) (1, 0, 0)| ≤ B)
    (hκR : ∀ a x, x ∈ Icc 0 K →
      |fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (0, 1, 0) (0, 1, 0)| ≤ B)
    (hcore : ∀ a, |phaseGraphRadial G (a, K, (ang : Space)) - (1 / K + 2 * L)| ≤ L) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ 1 κ ∧ ∀ a, κ a ∈ Ioo 0 K ∧
      HasDerivAt κ (incomingPhaseDrift α (phaseGraphRadial G (a, κ a, (ang : Space)))
        (κ a) (phaseGraphSlope α G (a, κ a, (ang : Space)))) a := by
  let p (a x : ℝ) : ℝ × ℝ × Space := (a, x, (ang : Space))
  let R (a x : ℝ) : ℝ := phaseGraphRadial G (p a x)
  let q (a x : ℝ) : ℝ := phaseGraphSlope α G (p a x)
  let F (a x : ℝ) : ℝ := incomingPhaseDrift α (R a x) x (q a x)
  let box : Set (ℝ × ℝ × ℝ) := Icc 0 K ×ˢ (Icc B⁻¹ B ×ˢ Icc (1 + α * -B) (1 + α * B))
  let Ψ (z : ℝ × ℝ × ℝ) := incomingPhaseDrift α z.2.1 z.1 z.2.2
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hRb (a x : ℝ) (hx : x ∈ Icc 0 K) : 0 < R a x :=
    (inv_pos.mpr hB₀).trans_le (hR a x hx).1
  have hj (a x : ℝ) (hx : x ∈ Icc 0 K) : α * R a x * x < 2 :=
    (transverse_jet_small hα hsmall ⟨hx.1, hx.2.trans hKB⟩ (hR a x hx).2).trans_lt (by norm_num)
  have hw (a x : ℝ) (hx : x ∈ Icc 0 K) : 0 < q a x := by
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (hq a x hx)).1 hα.le
    change 0 < 1 + α * fderiv ℝ G (p a x) (1, 0, 0)
    linarith only [hl, transverse_alpha_mul_le hα hB hsmall]
  have hΨ : ContDiffOn ℝ 1 Ψ box := by
    intro z hz
    have hzR : 0 < z.2.1 := (inv_pos.mpr hB₀).trans_le hz.2.1.1
    have hzj : α * z.2.1 * z.1 < 2 :=
      (transverse_jet_small hα hsmall ⟨hz.1.1, hz.1.2.trans hKB⟩ hz.2.1.2).trans_lt
        (by norm_num)
    have hden := incoming_phase_drift_denominator_pos hα hzR hzj
    have hD : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ incomingNullDrift α z.2.1 z.1) z := by
      unfold incomingNullDrift
      exact contDiffAt_fst.sub (contDiffAt_const.mul
        ((contDiffAt_const.div (contDiffAt_fst.comp z contDiffAt_snd) hzR.ne').sub
          ((contDiffAt_const.mul contDiffAt_fst).div_const 2)))
    have hs : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.2.2) z :=
      contDiffAt_snd.comp z contDiffAt_snd
    exact ((hs.mul hD).div (contDiffAt_const.sub
      (((contDiffAt_const.mul (contDiffAt_fst.comp z contDiffAt_snd)).mul hD).div_const 2))
      hden.ne').contDiffWithinAt
  obtain ⟨C, hC⟩ := hΨ.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hmaps (a : ℝ) : MapsTo (fun x ↦ (x, R a x, q a x)) (Icc 0 K) box := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hq a x hx)
    exact ⟨hx, hR a x hx, add_le_add le_rfl (mul_le_mul_of_nonneg_left hlo hα.le),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hhi hα.le)⟩
  let Bn : ℝ≥0 := ⟨B, hB₀.le⟩
  let αn : ℝ≥0 := ⟨α, hα.le⟩
  have hp' (a x : ℝ) : HasDerivAt (p a) (0, 1, 0) x :=
    (hasDerivAt_const x a).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x (ang : Space)))
  have hRL (a : ℝ) : LipschitzOnWith (2 * Bn) (R a) (Icc 0 K) := by
    refine (convex_Icc ..).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x ↦ 2 * fderiv ℝ (fderiv ℝ G) (p a x) (0, 1, 0) (0, 1, 0)) ?_ ?_
    · intro x hx
      have hd := (transverse_graph_eval_hasFDerivAt (hG a x hx) (0, 1, 0)).const_mul 2
      exact (hd.comp_hasDerivAt x (hp' a x)).hasDerivWithinAt
    · intro x hx
      apply NNReal.coe_le_coe.mp
      rw [coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hκR a x hx) (by norm_num)
  have hqL (a : ℝ) : LipschitzOnWith (αn * Bn) (q a) (Icc 0 K) := by
    refine (convex_Icc ..).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x ↦ α * fderiv ℝ (fderiv ℝ G) (p a x) (0, 1, 0) (1, 0, 0)) ?_ ?_
    · intro x hx
      have hd := (transverse_graph_eval_hasFDerivAt (hG a x hx) (1, 0, 0)).const_mul α
      exact ((hd.comp_hasDerivAt x (hp' a x)).const_add 1).hasDerivWithinAt
    · intro x hx
      apply NNReal.coe_le_coe.mp
      rw [coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left (hκq a x hx) hα.le
  have hlip (a : ℝ) : LipschitzOnWith (C * max 1 (max (2 * Bn) (αn * Bn))) (F a) (Icc 0 K) :=
    hC.comp ((LipschitzWith.id.lipschitzOnWith).prodMk ((hRL a).prodMk (hqL a))) (hmaps a)
  have hcont : ContinuousOn (uncurry F) (univ ×ˢ Icc 0 K) := by
    intro z hz
    have hp : Continuous (fun v : ℝ × ℝ ↦ p v.1 v.2) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hD : ContinuousAt (fun v : ℝ × ℝ ↦ fderiv ℝ G (p v.1 v.2)) z :=
      ((hG z.1 z.2 hz.2).continuousAt_fderiv (by norm_num)).comp (f := fun v : ℝ × ℝ ↦ p v.1 v.2)
        hp.continuousAt
    have hR' : ContinuousAt (uncurry R) z :=
      continuousAt_const.mul (hD.clm_apply continuousAt_const)
    have hq' : ContinuousAt (uncurry q) z :=
      continuousAt_const.add (continuousAt_const.mul (hD.clm_apply continuousAt_const))
    have hmap : MapsTo (fun v : ℝ × ℝ ↦ (v.2, R v.1 v.2, q v.1 v.2))
        (univ ×ˢ Icc 0 K) box := fun v hv ↦ hmaps v.1 hv.2
    have hv : ContinuousWithinAt (fun v : ℝ × ℝ ↦ (v.2, R v.1 v.2, q v.1 v.2))
        (univ ×ˢ Icc 0 K) z := continuousAt_snd.continuousWithinAt.prodMk
          (hR'.continuousWithinAt.prodMk hq'.continuousWithinAt)
    exact (hC.continuousOn _ (hmap hz)).comp (f := fun v : ℝ × ℝ ↦ (v.2, R v.1 v.2, q v.1 v.2)) hv hmap
  have hlo (a : ℝ) : F a 0 < 0 :=
    incoming_phase_drift_at_zero_neg hα (hRb a 0 ⟨le_rfl, hK.le⟩) (hw a 0 ⟨le_rfl, hK.le⟩)
  have hhi (a : ℝ) : 0 < F a K := by
    have hx : K ∈ Icc 0 K := ⟨hK.le, le_rfl⟩
    apply incoming_phase_drift_at_upper_pos hα (hRb a K hx) (hw a K hx) (hj a K hx)
    have hr : 1 / K ≤ R a K := by
      have h := (abs_le.mp (hcore a)).1
      change -(L) ≤ R a K - (1 / K + 2 * L) at h
      linarith only [h, hL]
    have hp := mul_le_mul_of_nonneg_left hr hK.le
    rwa [mul_one_div_cancel hK.ne'] at hp
  exact exists_entire_transverse_curve hK hcont hlip hlo hhi

/-- Uniform first-jet bounds control the error of the exact incoming phase
drift relative to its leading expression on the nonnegative radial strip. -/
theorem abs_incoming_phase_drift_sub_le {α B R x q : ℝ} (hα : 0 < α) (hB : 1 ≤ B)
    (hsmall : α * B ^ 2 ≤ 1 / 2) (hx : x ∈ Icc 0 B)
    (hR : B⁻¹ ≤ R) (hRB : R ≤ B) (hq : |q| ≤ B) :
    |incomingPhaseDrift α R x (1 + α * q) - (x - 1 / R)| ≤ 5 * α * B ^ 3 := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hR₀ : 0 < R := (inv_pos.mpr hB₀).trans_le hR
  have hi : 1 / R ≤ B := by
    rw [one_div]
    exact (inv_le_comm₀ hR₀ hB₀).2 hR
  let D := incomingNullDrift α R x
  let H := 1 - α * R * D / 2
  have ⟨hDlo, hDhi⟩ : 0 ≤ D - (x - 1 / R) ∧
      D - (x - 1 / R) ≤ α * (1 / R + x / 2) := incoming_null_drift_error hα hR₀ hx.1
  have hjet := transverse_jet_small hα hsmall hx hRB
  have hDx : D ≤ x := by
    have hc := (incoming_sound_factor_bounds hα).1
    have ht : 0 ≤ 1 / R - α * x / 2 := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hR₀).2
      nlinarith only [hjet]
    exact sub_le_self _ (mul_nonneg hc.le ht)
  have hD : |D| ≤ B := abs_le.mpr ⟨by linarith only [hDlo, hi, hx.1], hDx.trans hx.2⟩
  have hH : (1 : ℝ) / 2 ≤ H := by
    have ht := mul_le_mul_of_nonneg_left hDx (mul_pos hα hR₀).le
    dsimp only [H]
    linarith only [ht, hjet]
  have hH₀ : 0 < H := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hH
  have hHerror : |1 - H| ≤ α * B ^ 2 / 2 := by
    have he : 1 - H = α * R * D / 2 := by dsimp only [H]; ring
    rw [he, abs_div, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hR₀,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ (α * B) * B := mul_le_mul (mul_le_mul_of_nonneg_left hRB hα.le) hD
        (abs_nonneg _) (by positivity)
      _ = α * B ^ 2 := by ring
  have hBB : B ≤ B ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hB hB₀.le]
  have hBBB : B ≤ B ^ 3 := by
    have ht := mul_le_mul_of_nonneg_left hBB hB₀.le
    nlinarith only [hBB, ht]
  have hqH : |1 + α * q - H| ≤ α * B + α * B ^ 2 / 2 := by
    have he : 1 + α * q - H = α * q + (1 - H) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ hHerror)
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left hq hα.le
  change |(1 + α * q) * D / H - (x - 1 / R)| ≤ _
  have he : (1 + α * q) * D / H - (x - 1 / R) =
      (1 + α * q - H) * D / H + (D - (x - 1 / R)) := by
    field_simp [hH₀.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hH₀, abs_mul, abs_of_nonneg hDlo]
  have hfirst : |1 + α * q - H| * |D| / H ≤ 3 * α * B ^ 3 := by
    apply (div_le_iff₀ hH₀).2
    have ht := mul_le_mul_of_nonneg_left hBB hα.le
    calc
      _ ≤ (α * B + α * B ^ 2 / 2) * B := mul_le_mul hqH hD (abs_nonneg _) (by positivity)
      _ ≤ (α * B ^ 2 + α * B ^ 2 / 2) * B :=
        mul_le_mul_of_nonneg_right (add_le_add ht le_rfl) hB₀.le
      _ = (3 * α * B ^ 3) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)
  have hsecond : D - (x - 1 / R) ≤ 2 * α * B ^ 3 := by
    refine hDhi.trans ?_
    have ht : 1 / R + x / 2 ≤ 2 * B ^ 3 := by linarith only [hi, hx.2, hB₀, hBBB]
    have := mul_le_mul_of_nonneg_left ht hα.le
    linarith only [this]
  linarith only [hfirst, hsecond]

private theorem transverse_radial_fderiv {G : ℝ × ℝ × Space → ℝ} {p : ℝ × ℝ × Space}
    (hG : ContDiffAt ℝ 2 G p) (v : ℝ × ℝ × Space) :
    fderiv ℝ (phaseGraphRadial G) p v =
      2 * fderiv ℝ (fderiv ℝ G) p v (0, 1, 0) :=
  DFunLike.congr_fun ((transverse_graph_eval_hasFDerivAt hG (0, 1, 0)).const_mul 2).fderiv v

/-- The exact incoming comparison curve samples the angular Laplacian at fixed
angle and varying radius. A uniform model residual gives an explicit error
from the mean value `-4 * L`, hence a strictly negative mean when the error
is smaller than `4 * L`. -/
theorem exists_entire_incoming_phase_curve_with_average {G : ℝ × ℝ × Space → ℝ}
    {α K L B δ E : ℝ} (ang : UnitSphere) (hα : 0 < α) (hK : 0 < K) (hL : 0 < L)
    (hB : 1 ≤ B) (hKB : K ≤ B) (hsmall : α * B ^ 2 ≤ 1 / 2)
    (hG : ∀ a x, x ∈ Icc 0 K → ContDiffAt ℝ 2 G (a, x, (ang : Space)))
    (hR : ∀ a x, x ∈ Icc 0 K → B⁻¹ ≤ phaseGraphRadial G (a, x, (ang : Space)) ∧
      phaseGraphRadial G (a, x, (ang : Space)) ≤ B)
    (hq : ∀ a x, x ∈ Icc 0 K → |fderiv ℝ G (a, x, (ang : Space)) (1, 0, 0)| ≤ B)
    (hκq : ∀ a x, x ∈ Icc 0 K →
      |fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (0, 1, 0) (1, 0, 0)| ≤ B)
    (hκR : ∀ a x, x ∈ Icc 0 K →
      |fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (0, 1, 0) (0, 1, 0)| ≤ B)
    (hcore : ∀ a, |phaseGraphRadial G (a, K, (ang : Space)) - (1 / K + 2 * L)| ≤ L)
    (hmodel : ∀ a x, x ∈ Icc 0 K →
      |acousticModelGraphRhs (nullSphereRadius (α * L)) L δ G a x ang| ≤ E) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ 1 κ ∧ (∀ a, κ a ∈ Ioo 0 K ∧
      HasDerivAt κ (incomingPhaseDrift α (phaseGraphRadial G (a, κ a, (ang : Space)))
        (κ a) (phaseGraphSlope α G (a, κ a, (ang : Space)))) a) ∧
      ∀ T > 0,
        let avg := (∫ a in 0..T, sphericalLaplaceAtRadius (nullSphereRadius (α * L))
          (fun y ↦ G (a, κ a, y)) ang) / T
        let err := 4 * B / T + 2 * (10 * α * B ^ 4 + E + |δ| * B)
        |avg + 4 * L| ≤ err ∧ (err < 4 * L → avg < 0) := by
  obtain ⟨κ, hκ, hcurve⟩ := exists_entire_incoming_phase_curve ang hα hK hL hB hKB hsmall
    hG hR hq hκq hκR hcore
  let p (a : ℝ) : ℝ × ℝ × Space := (a, κ a, (ang : Space))
  let R := phaseGraphRadial G
  let Rₐ (a : ℝ) := fderiv ℝ R (p a) (1, 0, 0)
  let Rₖ (a : ℝ) := fderiv ℝ R (p a) (0, 1, 0)
  let J := nullSphereRadius (α * L)
  let A (a : ℝ) := sphericalLaplaceAtRadius J (fun y ↦ G (a, κ a, y)) ang
  have hmem (a : ℝ) := Ioo_subset_Icc_self (hcurve a).1
  have hGp (a : ℝ) : ContDiffAt ℝ 2 G (p a) := hG a (κ a) (hmem a)
  have hp : Continuous p := continuous_id.prodMk (hκ.continuous.prodMk continuous_const)
  have hD : Continuous (fun a ↦ fderiv ℝ G (p a)) := by
    refine continuous_iff_continuousAt.mpr fun a ↦ ?_
    exact ((hGp a).continuousAt_fderiv (by norm_num)).comp hp.continuousAt
  have hH : Continuous (fun a ↦ fderiv ℝ (fderiv ℝ G) (p a)) := by
    refine continuous_iff_continuousAt.mpr fun a ↦ ?_
    exact (((hGp a).fderiv_right (m := 1) le_rfl).continuousAt_fderiv (by norm_num)).comp
      hp.continuousAt
  have hRc (v : ℝ × ℝ × Space) : Continuous (fun a ↦ fderiv ℝ R (p a) v) := by
    have heq : (fun a ↦ fderiv ℝ R (p a) v) =
        (fun a ↦ 2 * fderiv ℝ (fderiv ℝ G) (p a) v (0, 1, 0)) :=
      funext fun a ↦ transverse_radial_fderiv (hGp a) v
    rw [heq]
    exact continuous_const.mul ((hH.clm_apply continuous_const).clm_apply continuous_const)
  have hAc : Continuous A := by
    obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial ang
    have heq (a : ℝ) : (scaledAcousticGraphJet J G a (κ a) ang e).lapG = A a := by
      have h := scaledAcousticGraphJet_modelRhs_eq (J := J) (L := L) (δ := δ) he (hGp a)
      unfold ScaledAcousticJet.modelRhs acousticModelGraphRhs at h
      change 2 * fderiv ℝ (fderiv ℝ G) (p a) (1, 0, 0) (0, 1, 0) +
        (κ a - 1 / R (p a)) * (2 * fderiv ℝ (fderiv ℝ G) (p a) (0, 1, 0) (0, 1, 0)) +
        (scaledAcousticGraphJet J G a (κ a) ang e).lapG / 2 + δ * R (p a) + 2 * L =
        Rₐ a + (κ a - 1 / R (p a)) * Rₖ a + A a / 2 + δ * R (p a) + 2 * L at h
      have ha : Rₐ a = _ := transverse_radial_fderiv (hGp a) (1, 0, 0)
      have hk : Rₖ a = _ := transverse_radial_fderiv (hGp a) (0, 1, 0)
      rw [ha, hk] at h
      linarith only [h]
    rw [show A = _ from funext fun a ↦ (heq a).symm]
    let v (i : Fin 3) : ℝ × ℝ × Space := (0, 0, e i)
    have hentry (i : Fin 3) : Continuous (fun a ↦ J⁻¹ ^ 2 *
        (fderiv ℝ (fderiv ℝ G) (p a) (v i) (v i) -
         inner ℝ (e i) (e i) * fderiv ℝ G (p a) (0, 0, (ang : Space)))) :=
      continuous_const.mul (((hH.clm_apply continuous_const).clm_apply continuous_const).sub
        (continuous_const.mul (hD.clm_apply continuous_const)))
    exact (hentry 1).add (hentry 2)
  have hderiv (a : ℝ) : HasDerivAt (fun a ↦ R (p a))
      (Rₐ a + deriv κ a * Rₖ a) a := by
    have hd := (hcurve a).2
    have hc : HasDerivAt κ (deriv κ a) a := hd.congr_deriv hd.deriv.symm
    have hp' : HasDerivAt p (1, deriv κ a, 0) a :=
      (hasDerivAt_id a).prodMk (hc.prodMk (hasDerivAt_const a (ang : Space)))
    have hRdiff : DifferentiableAt ℝ R (p a) :=
      ((transverse_graph_eval_hasFDerivAt (hGp a) (0, 1, 0)).const_mul 2).differentiableAt
    have heq : ((1, deriv κ a, 0) : ℝ × ℝ × Space) =
        (1, 0, 0) + deriv κ a • ((0, 1, 0) : ℝ × ℝ × Space) := by simp
    have h := hRdiff.hasFDerivAt.comp_hasDerivAt a hp'
    rw [heq, map_add, map_smul, smul_eq_mul] at h
    exact h
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hRabs (a : ℝ) : |R (p a)| ≤ B := by
    rw [abs_of_pos ((inv_pos.mpr hB₀).trans_le (hR a (κ a) (hmem a)).1)]
    exact (hR a (κ a) (hmem a)).2
  have hRₖabs (a : ℝ) : |Rₖ a| ≤ 2 * B := by
    change |fderiv ℝ R (p a) (0, 1, 0)| ≤ 2 * B
    rw [transverse_radial_fderiv (hGp a), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hκR a (κ a) (hmem a)) (by norm_num)
  have hspeed (a : ℝ) : |deriv κ a - (κ a - 1 / R (p a))| ≤ 5 * α * B ^ 3 := by
    rw [(hcurve a).2.deriv]
    exact abs_incoming_phase_drift_sub_le hα hB hsmall ⟨(hmem a).1, (hmem a).2.trans hKB⟩
      (hR a (κ a) (hmem a)).1 (hR a (κ a) (hmem a)).2 (hq a (κ a) (hmem a))
  refine ⟨κ, hκ, hcurve, fun T hT ↦ ?_⟩
  have hmean := abs_transverse_average_add_le (R := fun a ↦ R (p a)) (Ra := Rₐ)
    (Rκ := Rₖ) (κ := κ) (speed := deriv κ) (G := A) (L := L) (δ := δ)
    (M := B) (B := 2 * B) (e := 5 * α * B ^ 3) (e' := E) hT
    ((hRc _).add ((contDiff_one_iff_deriv.mp hκ).2.mul (hRc _))).continuousOn hAc.continuousOn
    (fun a _ ↦ hderiv a) (fun a _ ↦ hRabs a) (fun a _ ↦ hRₖabs a) (fun a _ ↦ hspeed a)
    (fun a _ ↦ hmodel a (κ a) (hmem a))
  rw [show 5 * α * B ^ 3 * (2 * B) = 10 * α * B ^ 4 by ring] at hmean
  dsimp only
  exact ⟨hmean, fun hneg ↦ by linarith only [(abs_le.mp hmean).2, hneg]⟩

private theorem abs_le_of_abs_two_mul_le {x B : ℝ} (h : |2 * x| ≤ B) : |x| ≤ B := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h, abs_nonneg x]

/-- For a graph solving the scaled acoustic equation, the graph jet bounds
give the model error directly. Whenever the time-independent error is less
than four times the radial scale, the sampled angular mean is strictly
negative for all sufficiently large averaging times. -/
theorem exists_entire_incoming_phase_curve_of_scaled_graph_eq_zero
    {G : ℝ × ℝ × Space → ℝ} {α K L B δ : ℝ} (ang : UnitSphere)
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (ang : Space))
    (hα : 0 < α) (hK : 0 < K) (hL : 0 < L) (hB : 1 ≤ B) (hKB : K ≤ B)
    (hLB : L ≤ B) (hδ : |δ| ≤ B) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hG : ∀ a x, x ∈ Icc 0 K → ContDiffAt ℝ 2 G (a, x, (ang : Space)))
    (hR : ∀ a x, x ∈ Icc 0 K → B⁻¹ ≤ phaseGraphRadial G (a, x, (ang : Space)))
    (hjet : ∀ a x, x ∈ Icc 0 K →
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) G a x ang e).Bounded B)
    (hcore : ∀ a, |phaseGraphRadial G (a, K, (ang : Space)) - (1 / K + 2 * L)| ≤ L)
    (hzero : ∀ a x, x ∈ Icc 0 K → scaledAcousticGraphRhs α L δ G a x ang = 0) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ 1 κ ∧ (∀ a, κ a ∈ Ioo 0 K ∧
      HasDerivAt κ (incomingPhaseDrift α (phaseGraphRadial G (a, κ a, (ang : Space)))
        (κ a) (phaseGraphSlope α G (a, κ a, (ang : Space)))) a) ∧
      let err := 2 * (10 * α * B ^ 4 + α * (2 * B) ^ 128 + |δ| * B)
      let avg (T : ℝ) := (∫ a in 0..T, sphericalLaplaceAtRadius (nullSphereRadius (α * L))
        (fun y ↦ G (a, κ a, y)) ang) / T
      (∀ T > 0, |avg T + 4 * L| ≤ 4 * B / T + err) ∧
        (err < 4 * L → ∀ T > 4 * B / (4 * L - err), avg T < 0) := by
  have hp : (2 * B) ^ 2 ≤ (2 * B) ^ 64 :=
    pow_le_pow_right₀ (by linarith only [hB]) (by decide)
  have ht : α * B ^ 2 ≤ 1 / 2 := by
    have hs := (mul_le_mul_of_nonneg_left hp hα.le).trans hsmall
    nlinarith only [hs, show 0 ≤ α * B ^ 2 by positivity]
  have hr (a x : ℝ) (hx : x ∈ Icc 0 K) :
      B⁻¹ ≤ phaseGraphRadial G (a, x, (ang : Space)) ∧
        phaseGraphRadial G (a, x, (ang : Space)) ≤ B :=
    ⟨hR a x hx, (le_abs_self _).trans (hjet a x hx).1⟩
  have hq (a x : ℝ) (hx : x ∈ Icc 0 K) :
      |fderiv ℝ G (a, x, (ang : Space)) (1, 0, 0)| ≤ B :=
    (hjet a x hx).2.2.2.1
  have hκq (a x : ℝ) (hx : x ∈ Icc 0 K) :
      |fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (0, 1, 0) (1, 0, 0)| ≤ B := by
    rw [(hG a x hx).isSymmSndFDerivAt (by norm_num) (0, 1, 0) (1, 0, 0)]
    have hmixed : |2 * fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (1, 0, 0) (0, 1, 0)| ≤ B :=
      (hjet a x hx).2.2.1
    exact abs_le_of_abs_two_mul_le hmixed
  have hκR (a x : ℝ) (hx : x ∈ Icc 0 K) :
      |fderiv ℝ (fderiv ℝ G) (a, x, (ang : Space)) (0, 1, 0) (0, 1, 0)| ≤ B := by
    apply abs_le_of_abs_two_mul_le
    exact (hjet a x hx).2.1
  have hm (a x : ℝ) (hx : x ∈ Icc 0 K) :
      |acousticModelGraphRhs (nullSphereRadius (α * L)) L δ G a x ang| ≤ α * (2 * B) ^ 128 := by
    obtain ⟨_, _, _, h⟩ := scaled_acoustic_graph_model_estimate he (hG a x hx) hB hα.le hsmall
      (by rwa [abs_of_pos hL]) (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hKB)
      hδ (hjet a x hx) (hR a x hx)
    simpa only [hzero a x hx, zero_sub, abs_neg] using h
  obtain ⟨κ, hκ, hcurve, havg⟩ :=
    exists_entire_incoming_phase_curve_with_average ang hα hK hL hB hKB ht hG hr hq hκq hκR hcore hm
  refine ⟨κ, hκ, hcurve, fun T hT ↦ (havg T hT).1, ?_⟩
  dsimp only
  intro hgap T hT
  have hden : 0 < 4 * L - 2 * (10 * α * B ^ 4 + α * (2 * B) ^ 128 + |δ| * B) :=
    sub_pos.mpr hgap
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hT₀ : 0 < T := (div_pos (by positivity) hden).trans hT
  have hprod := (div_lt_iff₀ hden).mp hT
  rw [mul_comm T] at hprod
  have hterm := (div_lt_iff₀ hT₀).mpr hprod
  exact (havg T hT₀).2 (by linarith only [hterm])

/-- Explicit bounds on the two small parameters give a strictly negative
angular mean for every averaging time at least `2 * B / L`. -/
theorem exists_entire_incoming_phase_curve_with_negative_average_of_scaled_graph_eq_zero
    {G : ℝ × ℝ × Space → ℝ} {α K L B δ : ℝ} (ang : UnitSphere)
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (ang : Space))
    (hα : 0 < α) (hK : 0 < K) (hL : 0 < L) (hB : 1 ≤ B) (hKB : K ≤ B) (hLB : L ≤ B)
    (hαsmall : α * (2 * B) ^ 128 ≤ L / 4) (hδsmall : |δ| * B ≤ L / 4)
    (hG : ∀ a x, x ∈ Icc 0 K → ContDiffAt ℝ 2 G (a, x, (ang : Space)))
    (hR : ∀ a x, x ∈ Icc 0 K → B⁻¹ ≤ phaseGraphRadial G (a, x, (ang : Space)))
    (hjet : ∀ a x, x ∈ Icc 0 K →
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) G a x ang e).Bounded B)
    (hcore : ∀ a, |phaseGraphRadial G (a, K, (ang : Space)) - (1 / K + 2 * L)| ≤ L)
    (hzero : ∀ a x, x ∈ Icc 0 K → scaledAcousticGraphRhs α L δ G a x ang = 0) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ 1 κ ∧ (∀ a, κ a ∈ Ioo 0 K ∧
      HasDerivAt κ (incomingPhaseDrift α (phaseGraphRadial G (a, κ a, (ang : Space)))
        (κ a) (phaseGraphSlope α G (a, κ a, (ang : Space)))) a) ∧
      ∀ T ≥ 2 * B / L, (∫ a in 0..T, sphericalLaplaceAtRadius (nullSphereRadius (α * L))
        (fun y ↦ G (a, κ a, y)) ang) / T < 0 := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hbase : 1 ≤ 2 * B := by linarith only [hB]
  have hBpow : B ≤ (2 * B) ^ 64 := by
    calc
      B ≤ (2 * B) ^ 1 := by simpa only [pow_one] using (by linarith only [hB] : B ≤ 2 * B)
      _ ≤ (2 * B) ^ 64 := pow_le_pow_right₀ hbase (by decide)
  have hsmall : α * (2 * B) ^ 64 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hB₀
    calc
      B * (α * (2 * B) ^ 64) ≤ (2 * B) ^ 64 * (α * (2 * B) ^ 64) :=
        mul_le_mul_of_nonneg_right hBpow (by positivity)
      _ = α * (2 * B) ^ 128 := by
        rw [mul_left_comm, ← pow_add]
      _ ≤ L / 4 := hαsmall
      _ ≤ B * 1 := by linarith only [hLB, hB]
  have hδ : |δ| ≤ B := by
    apply le_of_mul_le_mul_right _ hB₀
    exact hδsmall.trans ((by linarith only [hLB, hB] : L / 4 ≤ 1 * B).trans
      (mul_le_mul_of_nonneg_right hB hB₀.le))
  have hdrift : 10 * α * B ^ 4 ≤ α * (2 * B) ^ 128 := by
    calc
      10 * α * B ^ 4 ≤ α * (2 * B) ^ 4 := by
        rw [mul_pow]
        norm_num
        nlinarith only [show 0 ≤ α * B ^ 4 by positivity]
      _ ≤ α * (2 * B) ^ 128 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by decide)) hα.le
  obtain ⟨κ, hκ, hcurve, hmean, _⟩ := exists_entire_incoming_phase_curve_of_scaled_graph_eq_zero
    ang he hα hK hL hB hKB hLB hδ hsmall hG hR hjet hcore hzero
  refine ⟨κ, hκ, hcurve, fun T hT ↦ ?_⟩
  have hT₀ : 0 < T := (div_pos (by positivity) hL).trans_le hT
  have hspan := (div_le_iff₀ hL).mp hT
  have htime : 4 * B / T ≤ 2 * L := by
    apply (div_le_iff₀ hT₀).2
    rw [mul_comm (2 * L) T]
    linarith only [hspan]
  have hup := (abs_le.mp (hmean T hT₀)).2
  linarith only [hup, htime, hdrift, hαsmall, hδsmall, hL]

end NLW
