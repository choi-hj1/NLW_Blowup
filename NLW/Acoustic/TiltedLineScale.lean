module

public import NLW.Acoustic.TimeLineCloseProfileBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Radial changes of variables on the slow variables

The continuation in the proof of Theorem 3(ii), and Section 4.1, (4.8). A smooth positive factor `l`
on the slow variables defines the map `(θ, y) ↦ (θ, l(θ, y) y)`. If the factor is one outside the
unit ball and the radius `s ↦ s l(θ, s y)` increases along every ray, the map is a smooth bijection
with smooth inverse. The levels of a time function which are graphs over the spheres are brought to
spheres by such a map.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The radial map with the factor `l`. -/
@[expose] def tiltedLineRadialMap (l : Slow → ℝ) (z : Slow) : Slow := (z.1, l z • z.2)

/-- A smooth positive factor equal to one outside the unit ball, for which the
radius increases along every ray. -/
structure TiltedLineFactor (l : Slow → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ l
  pos : ∀ z, 0 < l z
  radial : ∀ z, 0 < l z + fderiv ℝ l z (0, z.2)
  outside : ∀ z : Slow, 1 ≤ ‖z.2‖ → l z = 1

namespace TiltedLineFactor

variable {l : Slow → ℝ}

theorem contDiff_map (h : TiltedLineFactor l) : ContDiff ℝ ∞ (tiltedLineRadialMap l) :=
  contDiff_fst.prodMk (h.smooth.smul contDiff_snd)

/-- The radius increases along every ray. -/
theorem strictMono_ray (h : TiltedLineFactor l) (θ : Angles) (y : Space) :
    StrictMono fun s : ℝ ↦ s * l (θ, s • y) := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s * l (θ, s • y))
      (l (θ, s • y) + fderiv ℝ l (θ, s • y) (0, s • y)) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ ((θ, s • y) : Slow)) (0, y) s := by
      simpa only [one_smul] using (hasDerivAt_const s θ).prodMk
        ((hasDerivAt_id' s).smul_const y)
    have h₂ := (hasDerivAt_id' s).mul
      (((h.smooth.differentiable (by simp)) (θ, s • y)).hasFDerivAt.comp_hasDerivAt s h₁)
    refine h₂.congr_deriv ?_
    have he : ((0, s • y) : Slow) = s • ((0, y) : Slow) := by simp
    rw [he, map_smul, smul_eq_mul, one_mul]
    rfl
  exact strictMono_of_deriv_pos fun s ↦ by
    rw [(hd s).deriv]
    exact h.radial (θ, s • y)

theorem injective_map (h : TiltedLineFactor l) : Injective (tiltedLineRadialMap l) := by
  rintro ⟨θ, y⟩ ⟨θ', y'⟩ he
  obtain rfl : θ = θ' := congrArg Prod.fst he
  have h₁ : l (θ, y) • y = l (θ, y') • y' := congrArg Prod.snd he
  have hp := h.pos (θ, y)
  have hp' := h.pos (θ, y')
  set t : ℝ := (l (θ, y'))⁻¹ * l (θ, y) with ht
  have hy' : y' = t • y := by
    rw [ht, mul_smul, h₁, smul_smul, inv_mul_cancel₀ hp'.ne', one_smul]
  by_cases hy : y = 0
  · rw [hy', hy, smul_zero]
  have h₂ : t * l (θ, t • y) = 1 * l (θ, (1 : ℝ) • y) := by
    rw [← hy', one_smul, one_mul, ht]
    field_simp
  have h₃ : t = 1 := (h.strictMono_ray θ y).injective h₂
  rw [hy', h₃, one_smul]

theorem surjective_map (h : TiltedLineFactor l) : Surjective (tiltedLineRadialMap l) := by
  rintro ⟨θ, w⟩
  by_cases hw : w = 0
  · exact ⟨(θ, 0), by simp [tiltedLineRadialMap, hw]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let s₁ : ℝ := max 1 ‖w‖⁻¹
  have hs₁ : 1 ≤ s₁ := le_max_left _ _
  have hout : l (θ, s₁ • w) = 1 := h.outside _ (by
    change 1 ≤ ‖s₁ • w‖
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs₁)]
    calc (1 : ℝ) = ‖w‖⁻¹ * ‖w‖ := (inv_mul_cancel₀ hn.ne').symm
      _ ≤ s₁ * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le)
  have hc : Continuous fun s : ℝ ↦ s * l (θ, s • w) :=
    continuous_id.mul (h.smooth.continuous.comp (by fun_prop))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one.trans hs₁) hc.continuousOn
    (show (1 : ℝ) ∈ Icc (0 * l (θ, (0 : ℝ) • w)) (s₁ * l (θ, s₁ • w)) by
      rw [hout, zero_mul, mul_one]
      exact ⟨zero_le_one, hs₁⟩)
  refine ⟨(θ, s • w), Prod.ext rfl ?_⟩
  change l (θ, s • w) • s • w = w
  have hs' : s * l (θ, s • w) = 1 := hs
  rw [smul_smul, mul_comm, hs', one_smul]

/-- The derivative of the radial map is injective because the radius
increases along the rays. -/
private theorem exists_equiv (h : TiltedLineFactor l) (z : Slow) :
    ∃ f : Slow ≃L[ℝ] Slow, HasFDerivAt (tiltedLineRadialMap l) (f : Slow →L[ℝ] Slow) z := by
  have hl := ((h.smooth.differentiable (by simp)) z).hasFDerivAt
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    (hl.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  have hval (v : Slow) : fderiv ℝ (tiltedLineRadialMap l) z v =
      (v.1, l z • v.2 + fderiv ℝ l z v • z.2) :=
    congrArg (fun L : Slow →L[ℝ] Slow ↦ L v) hd.fderiv
  have hinj : Injective (fderiv ℝ (tiltedLineRadialMap l) z) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    rw [hval] at hv
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    have h₂ : l z • v.2 + fderiv ℝ l z v • z.2 = 0 := congrArg Prod.snd hv
    have hp := h.pos z
    let c : ℝ := -((l z)⁻¹ * fderiv ℝ l z v)
    have hv₂ : v.2 = c • z.2 := by
      have h' := congrArg (fun x ↦ (l z)⁻¹ • x) h₂
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, smul_zero] at h'
      rw [eq_neg_of_add_eq_zero_left h', ← neg_smul]
    have hv' : v = c • ((0, z.2) : Slow) := Prod.ext (by simp [h₁]) (by simp [hv₂])
    have h₃ : (c * (l z + fderiv ℝ l z (0, z.2))) • z.2 = 0 := by
      rw [hv₂] at h₂
      rw [hv', map_smul, smul_eq_mul] at h₂
      rw [mul_add, add_smul, mul_comm c (l z), mul_smul]
      exact h₂
    rcases smul_eq_zero.mp h₃ with h₄ | h₄
    · rw [hv', (mul_eq_zero.mp h₄).resolve_right (h.radial z).ne', zero_smul]
    · exact Prod.ext h₁ (by rw [hv₂, h₄, smul_zero]; rfl)
  let e : Slow ≃ₗ[ℝ] Slow :=
    LinearEquiv.ofInjectiveEndo (fderiv ℝ (tiltedLineRadialMap l) z : Slow →ₗ[ℝ] Slow) hinj
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have he : (e.toContinuousLinearEquiv : Slow →L[ℝ] Slow) = fderiv ℝ (tiltedLineRadialMap l) z :=
    ContinuousLinearMap.ext fun v ↦ rfl
  rw [he]
  exact ((h.contDiff_map.differentiable (by simp)) z).hasFDerivAt

/-- Theorem 3(ii): the radial map has a smooth inverse. -/
theorem exists_inverse (h : TiltedLineFactor l) : ∃ Ψ : Slow → Slow, ContDiff ℝ ∞ Ψ ∧
    (∀ z, Ψ (tiltedLineRadialMap l z) = z) ∧ ∀ z, tiltedLineRadialMap l (Ψ z) = z := by
  choose f hf using h.exists_equiv
  let e : Slow ≃ Slow := Equiv.ofBijective _ ⟨h.injective_map, h.surjective_map⟩
  have hs (z : Slow) : HasStrictFDerivAt (tiltedLineRadialMap l) (f z : Slow →L[ℝ] Slow) z :=
    h.contDiff_map.contDiffAt.hasStrictFDerivAt (hf z) (by simp)
  let E : Slow ≃ₜ Slow := e.toHomeomorphOfContinuousOpen h.contDiff_map.continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv hs)
  exact ⟨E.symm, E.contDiff_symm hf h.contDiff_map, E.symm_apply_apply, E.apply_symm_apply⟩

/-- The radial map preserves every ball of radius at least one, and its
complement. -/
theorem norm_map_lt_iff (h : TiltedLineFactor l) {R : ℝ} (hR : 1 ≤ R) (z : Slow) :
    ‖(tiltedLineRadialMap l z).2‖ < R ↔ ‖z.2‖ < R := by
  rcases le_or_gt 1 ‖z.2‖ with hz | hz
  · have he : (tiltedLineRadialMap l z).2 = z.2 := by
      change l z • z.2 = z.2
      rw [h.outside z hz, one_smul]
    rw [he]
  · refine iff_of_true (lt_of_lt_of_le ?_ hR) (hz.trans_le hR)
    change ‖l z • z.2‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (h.pos z).le]
    rcases (norm_nonneg z.2).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact one_pos
    have h₁ := h.strictMono_ray z.1 z.2 ((one_lt_inv₀ h0).mpr hz)
    have h₂ : l (z.1, ‖z.2‖⁻¹ • z.2) = 1 := h.outside _ (by
      change 1 ≤ ‖‖z.2‖⁻¹ • z.2‖
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
    simp only [one_smul, one_mul, h₂, mul_one] at h₁
    rwa [lt_inv_comm₀ (h.pos z) h0, ← one_div, div_eq_mul_inv, one_mul,
      inv_eq_one_div, lt_div_iff₀ (h.pos z), mul_comm] at h₁

end TiltedLineFactor

end NLW
