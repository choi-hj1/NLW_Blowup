module

public import NLW.Acoustic.OuterPhaseZ
public import NLW.Acoustic.OuterPhaseTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive of one wave

Theorem 2. The leading primitive of the phase is a sum of waves `ε² Φ(q, ϑ)`, where `ε ϑ` has the
constant derivative `n` in the slow time and the derivative `m(κ)` in `κ`. The corresponding term of
`Z_*` is `ε Ψ(q, ϑ)` with `Ψ = 2 σ(κ) (m(κ)² / n) ∂_ϑ Φ`. With the frequencies `s = λᵢ(1)` and `μ(κ)
= λᵢ(κ)` of (4.3): for the inward waves, `σ = κ²`, `m = -s` and `∂_ϑ Φ = -q / (2 s)`, this is `-ε κ²
(s / n) q`; for the outgoing waves, `σ = κ`, `m = -μ(κ)` and `∂_ϑ Φ = -q / (2 μ)`, it is `-ε κ (μ /
n) q`. The bounds of the wave give those of the term. -/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The profile of the term of `Z_*` for the profile `Φ` of a wave with the frequencies `n` in `a`
and `m(κ)` in `κ`, with the factor `σ` of the side. -/
@[expose] def outerPhasePrimitiveProfile (σ : ℝ → ℝ) (n : ℝ) (m : ℝ → ℝ) (Φ : Profile × ℝ → ℝ)
    (x : Profile × ℝ) : ℝ :=
  2 * σ x.1.2.1 * (m x.1.2.1 ^ 2 / n) * fderiv ℝ Φ x (0, 1)

variable {J ε K c Λ M δ σ₀ σ₁ : ℝ} {σ m : ℝ → ℝ} {Φ : Profile × ℝ → ℝ} {ϑ : Profile → ℝ} {p : Profile}

/-- The derivative of the profile of `Z_*`. -/
private theorem hasFDerivAt_primitiveProfile (n : ℝ) (hσ : DifferentiableAt ℝ σ p.2.1)
    (hm : DifferentiableAt ℝ m p.2.1) (hΦ : ContDiffAt ℝ 2 Φ (p, ϑ p)) :
    DifferentiableAt ℝ (outerPhasePrimitiveProfile σ n m Φ) (p, ϑ p) ∧
      ∀ (v : Profile) (z : ℝ), fderiv ℝ (outerPhasePrimitiveProfile σ n m Φ) (p, ϑ p) (v, z) =
        2 * n⁻¹ * (σ p.2.1 * m p.2.1 ^ 2 * fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) (v, z) (0, 1) +
          (deriv σ p.2.1 * m p.2.1 ^ 2 + 2 * σ p.2.1 * m p.2.1 * deriv m p.2.1) * v.2.1 *
            fderiv ℝ Φ (p, ϑ p) (0, 1)) := by
  let π : Profile × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.fst ℝ Profile ℝ))
  have h₀ : HasDerivAt (fun κ ↦ 2 * σ κ * (m κ ^ 2 / n))
      (2 * n⁻¹ * (deriv σ p.2.1 * m p.2.1 ^ 2 + 2 * σ p.2.1 * m p.2.1 * deriv m p.2.1)) p.2.1 := by
    refine ((hσ.hasDerivAt.const_mul 2).mul ((hm.hasDerivAt.pow 2).div_const n)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have h₁ : HasFDerivAt (fun x : Profile × ℝ ↦ 2 * σ x.1.2.1 * (m x.1.2.1 ^ 2 / n)) (_ • π) (p, ϑ p) :=
    HasDerivAt.comp_hasFDerivAt (p, ϑ p) (f := fun x : Profile × ℝ ↦ x.1.2.1) h₀ π.hasFDerivAt
  have h₂ : HasFDerivAt (fun x ↦ fderiv ℝ Φ x (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Profile × ℝ)).comp (fderiv ℝ (fderiv ℝ Φ) (p, ϑ p)))
        (p, ϑ p) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Profile × ℝ)).hasFDerivAt.comp _
      ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h₃ := h₁.mul h₂
  refine ⟨h₃.differentiableAt, fun v z ↦ ?_⟩
  have h₄ := congrFun (congrArg DFunLike.coe h₃.fderiv) (v, z)
  refine h₄.trans ?_
  change 2 * σ p.2.1 * (m p.2.1 ^ 2 / n) * fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) (v, z) (0, 1) +
    fderiv ℝ Φ (p, ϑ p) (0, 1) * (2 * n⁻¹ * (deriv σ p.2.1 * m p.2.1 ^ 2 +
      2 * σ p.2.1 * m p.2.1 * deriv m p.2.1) * v.2.1) = _
  ring

/-- The term of `Z_*` of one wave at a point. The wave has the bounds `OuterPhaseTermBound` with the
constant `K`; the derivative of its phase in `a` is `n / ε` with `1 / c ≤ |n|`, the one in `κ` is
`m(κ) / ε` with `|m| ≤ c Λ²` and `|m'| ≤ K`, the gradient of `ε ϑ` on the sphere is at most `c Λ`,
and `|m|` times the two amplitudes is at most `c δ / (Λ² M)`. If `|σ| ≤ σ₀` and `|σ'| ≤ σ₁` at the
point, the term has the size `2 c³ σ₀ δ / M`, the fast derivatives `2 c⁴ Λ² σ₀ δ / M` and the slow
derivatives `2 c³ Λ⁴ (σ₀ + σ₁) (1 + 2 K) K`. -/
theorem OuterPhaseTermBound.primitive (h : OuterPhaseTermBound J ε K Φ ϑ p) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hM : 0 < M) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hσ : DifferentiableAt ℝ σ p.2.1) (hσ₀ : |σ p.2.1| ≤ σ₀)
    (hσ₁ : |deriv σ p.2.1| ≤ σ₁) (hmd : DifferentiableAt ℝ m p.2.1) (hm₁ : |deriv m p.2.1| ≤ K)
    (hmw : (outerPhaseWaveAt J ε Φ ϑ p).radial = m p.2.1) (hn : 1 / c ≤ |(outerPhaseWaveAt J ε Φ ϑ p).slope|)
    (hm : |(outerPhaseWaveAt J ε Φ ϑ p).radial| ≤ c * Λ ^ 2)
    (hk : ‖(outerPhaseWaveAt J ε Φ ϑ p).space‖ ≤ c * Λ)
    (hv : |(outerPhaseWaveAt J ε Φ ϑ p).radial| * max |(outerPhaseWaveAt J ε Φ ϑ p).first|
      |(outerPhaseWaveAt J ε Φ ϑ p).second| ≤ c * δ / (Λ ^ 2 * M)) :
    OuterPhasePrimitiveTerm J ε (2 * c ^ 3 * Λ ^ 4 * (σ₀ + σ₁) * ((1 + 2 * K) * K)) (2 * c ^ 3 * (σ₀ * δ) / M)
      (2 * c ^ 4 * Λ ^ 2 * (σ₀ * δ) / M) (σ p.2.1)
      (outerPhasePrimitiveProfile σ (outerPhaseWaveAt J ε Φ ϑ p).slope m Φ) ϑ (outerPhaseWaveAt J ε Φ ϑ p) p := by
  set w := outerPhaseWaveAt J ε Φ ϑ p with hw
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hσ₀₀ : 0 ≤ σ₀ := (abs_nonneg _).trans hσ₀
  have hσ₁₀ : 0 ≤ σ₁ := (abs_nonneg _).trans hσ₁
  have hn₀ : 0 < |w.slope| := (by positivity : 0 < 1 / c).trans_le hn
  have hn₁ : w.slope ≠ 0 := abs_pos.mp hn₀
  have hninv : |w.slope|⁻¹ ≤ c := by
    have := inv_anti₀ (by positivity) hn
    rwa [one_div, inv_inv] at this
  obtain ⟨hdiff, hder⟩ := hasFDerivAt_primitiveProfile (σ := σ) (m := m) w.slope hσ hmd h.profile
  -- The factor `m² / n` times the amplitudes.
  have hamp {x : ℝ} (hx : |x| ≤ max |w.first| |w.second|) :
      |w.radial ^ 2 / w.slope| * |x| ≤ c ^ 3 * δ / M := by
    have h₁ : |w.radial| * |x| ≤ c * δ / (Λ ^ 2 * M) :=
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hv
    rw [abs_div, abs_pow, div_eq_mul_inv]
    calc |w.radial| ^ 2 * |w.slope|⁻¹ * |x| = |w.radial| * |w.slope|⁻¹ * (|w.radial| * |x|) := by ring
      _ ≤ c * Λ ^ 2 * c * (c * δ / (Λ ^ 2 * M)) :=
          mul_le_mul (mul_le_mul hm hninv (inv_nonneg.mpr hn₀.le) (by positivity)) h₁
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by field_simp
  have hzero : ((0 : Profile).2.1 : ℝ) = 0 := rfl
  have hfast : fderiv ℝ (outerPhasePrimitiveProfile σ w.slope m Φ) (p, ϑ p) (0, 1) =
      2 * (w.radial ^ 2 / w.slope) * (σ p.2.1 * w.second) := by
    rw [hder, hzero, mul_zero, zero_mul, add_zero, ← hmw]
    change 2 * w.slope⁻¹ * (σ p.2.1 * w.radial ^ 2 * w.second) = _
    ring
  have hfast_le : |fderiv ℝ (outerPhasePrimitiveProfile σ w.slope m Φ) (p, ϑ p) (0, 1)| ≤
      2 * c ^ 3 * (σ₀ * δ) / M := by
    rw [hfast]
    calc _ = 2 * |σ p.2.1| * (|w.radial ^ 2 / w.slope| * |w.second|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]
          ring
      _ ≤ 2 * σ₀ * (c ^ 3 * δ / M) := mul_le_mul (mul_le_mul_of_nonneg_left hσ₀ zero_le_two)
          (hamp (le_max_right _ _)) (by positivity) (by positivity)
      _ = _ := by ring
  refine
    { profile := hdiff
      phase := h.phase.differentiableAt (by simp)
      phase_eq := fun t r v ↦ outerPhaseWaveAt_phase J ε Φ ϑ p t r v
      size := ?_
      slow := fun t r v ↦ ?_
      fast := fun r v ↦ ?_
      relation := ?_ }
  · change |2 * σ p.2.1 * (m p.2.1 ^ 2 / w.slope) * w.first| ≤ _
    rw [← hmw]
    calc _ = 2 * |σ p.2.1| * (|w.radial ^ 2 / w.slope| * |w.first|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]
          ring
      _ ≤ 2 * σ₀ * (c ^ 3 * δ / M) := mul_le_mul (mul_le_mul_of_nonneg_left hσ₀ zero_le_two)
          (hamp (le_max_left _ _)) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [hder]
    set N := |t| + |r| + ‖v‖ with hN
    have hN₀ : 0 ≤ N := by positivity
    have hr : |r| ≤ N := by linarith only [hN, abs_nonneg t, norm_nonneg v]
    have hm₂ : |m p.2.1| ≤ c * Λ ^ 2 := hmw ▸ hm
    have hΛ₂ : c * Λ ^ 2 ≤ c ^ 2 * Λ ^ 4 := by
      have h₁ : 1 ≤ c * Λ ^ 2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hΛ)
      calc c * Λ ^ 2 ≤ (c * Λ ^ 2) ^ 2 := le_self_pow₀ h₁ two_ne_zero
        _ = _ := by ring
    have hmsq : |m p.2.1 ^ 2| ≤ c ^ 2 * Λ ^ 4 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hm₂ 2).trans_eq (by ring)
    have hY : 0 ≤ c ^ 2 * Λ ^ 4 := by positivity
    -- The derivative of `σ m²`.
    have hder₂ : |deriv σ p.2.1 * m p.2.1 ^ 2 + 2 * σ p.2.1 * m p.2.1 * deriv m p.2.1| ≤
        c ^ 2 * Λ ^ 4 * (σ₁ + 2 * σ₀ * K) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      have e₁ : |deriv σ p.2.1| * |m p.2.1 ^ 2| ≤ σ₁ * (c ^ 2 * Λ ^ 4) :=
        mul_le_mul hσ₁ hmsq (abs_nonneg _) hσ₁₀
      have e₂ : 2 * |σ p.2.1| * |m p.2.1| * |deriv m p.2.1| ≤ 2 * σ₀ * (c ^ 2 * Λ ^ 4) * K :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hσ₀ zero_le_two) (hm₂.trans hΛ₂)
          (abs_nonneg _) (by positivity)) hm₁ (abs_nonneg _) (by positivity)
      linarith only [e₁, e₂]
    have h₁ : |σ p.2.1 * m p.2.1 ^ 2 * fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) ((t, r, J⁻¹ • v), 0) (0, 1) +
        (deriv σ p.2.1 * m p.2.1 ^ 2 + 2 * σ p.2.1 * m p.2.1 * deriv m p.2.1) * r *
          fderiv ℝ Φ (p, ϑ p) (0, 1)| ≤ c ^ 2 * Λ ^ 4 * (σ₀ + σ₁) * ((1 + 2 * K) * K) * N := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h₂ : |σ p.2.1| * |m p.2.1 ^ 2| * |fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) ((t, r, J⁻¹ • v), 0) (0, 1)| ≤
          σ₀ * (c ^ 2 * Λ ^ 4) * (K * N) :=
        mul_le_mul (mul_le_mul hσ₀ hmsq (abs_nonneg _) hσ₀₀) (h.mixed t r v) (abs_nonneg _)
          (by positivity)
      have h₃ : |deriv σ p.2.1 * m p.2.1 ^ 2 + 2 * σ p.2.1 * m p.2.1 * deriv m p.2.1| * |r| *
          |fderiv ℝ Φ (p, ϑ p) (0, 1)| ≤ c ^ 2 * Λ ^ 4 * (σ₁ + 2 * σ₀ * K) * N * K :=
        mul_le_mul (mul_le_mul hder₂ hr (abs_nonneg _) (by positivity)) h.first (abs_nonneg _)
          (by positivity)
      have h₄ : 0 ≤ c ^ 2 * Λ ^ 4 * (σ₁ * (2 * K)) * (K * N) := by positivity
      linarith only [h₂, h₃, h₄]
    change |2 * w.slope⁻¹ * (σ p.2.1 * m p.2.1 ^ 2 *
      fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) ((t, r, J⁻¹ • v), 0) (0, 1) +
        (deriv σ p.2.1 * m p.2.1 ^ 2 + 2 * σ p.2.1 * m p.2.1 * deriv m p.2.1) * r *
          fderiv ℝ Φ (p, ϑ p) (0, 1))| ≤ _
    rw [abs_mul, abs_mul, abs_two, abs_inv]
    calc _ ≤ 2 * c * (c ^ 2 * Λ ^ 4 * (σ₀ + σ₁) * ((1 + 2 * K) * K) * N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hninv zero_le_two) h₁ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have hphase : |w.phase 0 r v| ≤ c * Λ ^ 2 * (|r| + ‖v‖) := by
      have h₁ : w.phase 0 r v = w.radial * r + ⟪w.space, v⟫_ℝ := by simp [OuterPhaseWave.phase]
      rw [h₁]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h₂ : |⟪w.space, v⟫_ℝ| ≤ c * Λ ^ 2 * ‖v‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hk.trans ?_) (norm_nonneg v))
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hΛ two_ne_zero) hc₀.le
      have h₃ := mul_le_mul_of_nonneg_right hm (abs_nonneg r)
      linarith only [h₂, h₃]
    rw [abs_mul]
    calc _ ≤ 2 * c ^ 3 * (σ₀ * δ) / M * (c * Λ ^ 2 * (|r| + ‖v‖)) :=
          mul_le_mul hfast_le hphase (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have h₁ : w.phase 1 0 0 = w.slope := by simp [OuterPhaseWave.phase]
    have h₂ : w.phase 0 1 0 = w.radial := by simp [OuterPhaseWave.phase]
    rw [hfast, h₁, h₂]
    field_simp

end NLW
