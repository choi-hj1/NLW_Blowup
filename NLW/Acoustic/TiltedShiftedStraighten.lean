module

public import NLW.Acoustic.TiltedShiftedRays
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Regularity of the straightening of the tilted levels

(4.8), Lemma 6.5 and Theorem 3(i). The straightening map of `TiltedShiftedRays` is smooth away from
the axis where `τ` is positive. Its derivative is injective because `τ` increases along the rays. By
the inverse function theorem the inverse map is smooth above the level `b`. No derivative of the
time function is lost.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

variable {τ : Slow → ℝ}

theorem contDiffAt_tiltedShiftedScale (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) : ContDiffAt ℝ ∞ (tiltedShiftedScale τ) z :=
  (hτ.contDiffAt.sqrt hpos.ne').mul
    ((contDiffAt_snd.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz))

/-- The straightening map is smooth away from the axis where `τ` is
positive. -/
theorem contDiffAt_tiltedShiftedMap (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) : ContDiffAt ℝ ∞ (tiltedShiftedMap τ) z :=
  contDiffAt_fst.prodMk ((contDiffAt_tiltedShiftedScale hτ hz hpos).smul contDiffAt_snd)

private theorem hasFDerivAt_tiltedShiftedMap (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (v : Slow) : fderiv ℝ (tiltedShiftedMap τ) z v =
      (v.1, tiltedShiftedScale τ z • v.2 + fderiv ℝ (tiltedShiftedScale τ) z v • z.2) := by
  have hq := ((contDiffAt_tiltedShiftedScale hτ hz hpos).differentiableAt (by simp)).hasFDerivAt
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (hq.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  exact congrArg (fun l : Slow →L[ℝ] Slow ↦ l v) h.fderiv

/-- The angle component of the derivative of the straightening map. -/
theorem fderiv_tiltedShiftedMap_fst (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (v : Slow) : (fderiv ℝ (tiltedShiftedMap τ) z v).1 = v.1 := by
  rw [hasFDerivAt_tiltedShiftedMap hτ hz hpos]

/-- The radial derivative of the scale factor. -/
private theorem tiltedShiftedScale_radial (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) : tiltedShiftedScale τ z + fderiv ℝ (tiltedShiftedScale τ) z (0, z.2) =
      fderiv ℝ τ z (0, z.2) / (2 * √(τ z)) * ‖z.2‖⁻¹ := by
  have hl : HasDerivAt (fun s : ℝ ↦ ((z.1, s • z.2) : Slow)) (0, z.2) 1 := by
    simpa only [one_smul] using (hasDerivAt_const (1 : ℝ) z.1).prodMk
      ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
  have he : ((z.1, (1 : ℝ) • z.2) : Slow) = z := by rw [one_smul]
  have hq : HasFDerivAt (tiltedShiftedScale τ) (fderiv ℝ (tiltedShiftedScale τ) z)
      (z.1, (1 : ℝ) • z.2) := by
    rw [he]
    exact ((contDiffAt_tiltedShiftedScale hτ hz hpos).differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt τ (fderiv ℝ τ z) (z.1, (1 : ℝ) • z.2) := by
    rw [he]
    exact (hτ.differentiable (by simp) z).hasFDerivAt
  have h₁ := (hasDerivAt_id' (1 : ℝ)).mul (hq.comp_hasDerivAt (1 : ℝ) hl)
  have h₂ := ((ht.comp_hasDerivAt (1 : ℝ) hl).sqrt (by
    change τ (z.1, (1 : ℝ) • z.2) ≠ 0
    rw [he]
    exact hpos.ne')).mul_const ‖z.2‖⁻¹
  have h₃ : (fun s : ℝ ↦ s * tiltedShiftedScale τ (z.1, s • z.2)) =ᶠ[𝓝 1]
      fun s ↦ √(τ (z.1, s • z.2)) * ‖z.2‖⁻¹ := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    change s * (√(τ (z.1, s • z.2)) * ‖s • z.2‖⁻¹) = _
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    have : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp
  have h := h₁.unique (h₂.congr_of_eventuallyEq h₃)
  simpa only [comp_apply, he, one_mul] using h

/-- The derivative of the straightening map is injective where `τ` is positive
and increases along the ray. -/
theorem fderiv_tiltedShiftedMap_injective (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (hrad : 0 < fderiv ℝ τ z (0, z.2)) :
    Injective (fderiv ℝ (tiltedShiftedMap τ) z) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  rw [hasFDerivAt_tiltedShiftedMap hτ hz hpos] at hv
  have h₁ : v.1 = 0 := congrArg Prod.fst hv
  have h₂ : tiltedShiftedScale τ z • v.2 + fderiv ℝ (tiltedShiftedScale τ) z v • z.2 = 0 :=
    congrArg Prod.snd hv
  have hq : 0 < tiltedShiftedScale τ z :=
    mul_pos (Real.sqrt_pos.mpr hpos) (inv_pos.mpr (norm_pos_iff.mpr hz))
  set q := tiltedShiftedScale τ z with hqdef
  let c : ℝ := -(q⁻¹ * fderiv ℝ (tiltedShiftedScale τ) z v)
  have hv₂ : v.2 = c • z.2 := by
    have h := congrArg (fun x ↦ q⁻¹ • x) h₂
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hq.ne', one_smul, smul_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, ← neg_smul]
  have hv' : v = c • ((0, z.2) : Slow) := Prod.ext (by simp [h₁]) (by simp [hv₂])
  have h₃ : (c * (q + fderiv ℝ (tiltedShiftedScale τ) z (0, z.2))) • z.2 = 0 := by
    rw [hv₂] at h₂
    rw [hv', map_smul, smul_eq_mul] at h₂
    rw [mul_add, add_smul, mul_comm c q, mul_smul]
    exact h₂
  have h₄ : 0 < q + fderiv ℝ (tiltedShiftedScale τ) z (0, z.2) := by
    rw [hqdef, tiltedShiftedScale_radial hτ hz hpos]
    have := Real.sqrt_pos.mpr hpos
    have := norm_pos_iff.mpr hz
    positivity
  have hc : c = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_right hz)).resolve_right h₄.ne'
  rw [hv', hc, zero_smul]

/-- The derivative of the straightening map as an equivalence. -/
private theorem exists_tiltedShiftedMap_equiv (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (hrad : 0 < fderiv ℝ τ z (0, z.2)) :
    ∃ f : Slow ≃L[ℝ] Slow, HasFDerivAt (tiltedShiftedMap τ) (f : Slow →L[ℝ] Slow) z := by
  have hinj := fderiv_tiltedShiftedMap_injective hτ hz hpos hrad
  let l : Slow ≃ₗ[ℝ] Slow :=
    LinearEquiv.ofInjectiveEndo (fderiv ℝ (tiltedShiftedMap τ) z : Slow →ₗ[ℝ] Slow) hinj
  refine ⟨l.toContinuousLinearEquiv, ?_⟩
  have h := ((contDiffAt_tiltedShiftedMap hτ hz hpos).differentiableAt (by simp)).hasFDerivAt
  have he : (l.toContinuousLinearEquiv : Slow →L[ℝ] Slow) = fderiv ℝ (tiltedShiftedMap τ) z := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rfl
  rwa [he]

/-- The inverse of the straightening map is smooth above the level `b`. -/
theorem TiltedRadii.contDiffAt_inverse {r₀ ρ₀ S' S σ a a' : ℝ}
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b) {w : Slow} (hw : b ≤ ‖w.2‖ ^ 2) :
    ContDiffAt ℝ ∞ (tiltedShiftedInverse τ ρ₀) w := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  set z := tiltedShiftedInverse τ ρ₀ w with hzdef
  obtain ⟨hzρ, hτz⟩ := H.inverse_spec hb0 hb hw
  have hmap : tiltedShiftedMap τ z = w := H.map_inverse hb0 hb hw
  rw [← hzdef] at hzρ hτz
  have hz : z.2 ≠ 0 := norm_pos_iff.mp (hρ₀.trans hzρ)
  have hpos : 0 < τ z := by
    rw [hτz]
    exact hb0.trans_le hw
  obtain ⟨f, hf⟩ := exists_tiltedShiftedMap_equiv H.smooth hz hpos (H.radial z hzρ.le)
  have hc := contDiffAt_tiltedShiftedMap H.smooth hz hpos
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt hf hne
  have hL := hc.to_localInverse hf hne
  have hL0 := hc.localInverse_apply_image hf hne
  rw [hmap] at hL hL0
  refine hL.congr_of_eventuallyEq ?_
  have h₁ : ∀ᶠ x in 𝓝 w, tiltedShiftedMap τ (hc.localInverse hf hne x) = x := by
    have h := hs.eventually_right_inverse
    rwa [hmap] at h
  have h₂ : Tendsto (hc.localInverse hf hne) (𝓝 w) (𝓝 z) := by
    have h := hL.continuousAt.tendsto
    rwa [hL0] at h
  filter_upwards [h₁, h₂.eventually ((isOpen_lt continuous_const
      (continuous_snd (X := Angles) (Y := Space)).norm).mem_nhds hzρ),
    h₂.eventually ((isOpen_lt continuous_const H.smooth.continuous).mem_nhds hpos)]
    with x hx₁ hx₂ hx₃
  have h := H.inverse_map (le_of_lt hx₂) hx₃
  rw [hx₁] at h
  exact h

end NLW
