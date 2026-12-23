module

public import NLW.Radial.WaveActualCoefficientJet
public import NLW.Angular.InwardSpherePatch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The velocity of the interior approximation near a point

Lemma 6.2. Near a point of the sphere the correction of the radial background is taken in the
variables `(x, R y, θ)` in the form `T (h + c ∑ ε^(j+2) f_j + Q)`, where `T` is the right radial
taper, `h` is the slow part, `c` the cutoff of the chart, `f_j` are the fast coefficients and `Q` is
the tapered layer. Its velocity is `2 ε⁻¹ ∂ₓ` of this function. Assuming the bounds
`WaveActualLocal` and the smallness conditions of `exists_velocity`, it is `ε` times the velocity of
the incident waves up to an error of order `ε² D₁⁸ + ε³`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The derivative in the first variable. -/
@[expose] noncomputable def waveActualRadial (f : InwardSpherePoint → ℝ) (w : InwardSpherePoint) :
    ℝ := fderiv ℝ f w (1, 0, 0)

section Radial

variable {n : ℕ} {f g : InwardSpherePoint → ℝ} {z : InwardSpherePoint} {A B : ℝ}

theorem WaveActualJet.radial (h : WaveActualJet (n + 1) f z A) :
    WaveActualJet n (waveActualRadial f) z ((2 : ℝ) ^ n * A) := by
  have h₁ := h.directional (v := (1, 0, 0)) (B := 1) (by simp [Prod.norm_def])
  rwa [mul_one] at h₁

theorem waveActualRadial_congr (h : f =ᶠ[𝓝 z] g) :
    waveActualRadial f =ᶠ[𝓝 z] waveActualRadial g := by
  filter_upwards [h.eventuallyEq_nhds] with w hw
  rw [waveActualRadial, waveActualRadial, hw.fderiv_eq]

theorem waveActualRadial_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    waveActualRadial (fun w => f w + g w) z = waveActualRadial f z + waveActualRadial g z := by
  change fderiv ℝ (f + g) z _ = _
  rw [fderiv_add hf hg]
  rfl

theorem waveActualRadial_const_mul (hf : DifferentiableAt ℝ f z) (c : ℝ) :
    waveActualRadial (fun w => c * f w) z = c * waveActualRadial f z := by
  change fderiv ℝ (c • f) z _ = _
  rw [fderiv_const_smul hf]
  rfl

theorem waveActualRadial_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    waveActualRadial (fun w => f w * g w) z =
      f z * waveActualRadial g z + g z * waveActualRadial f z := by
  change fderiv ℝ (f * g) z _ = _
  rw [fderiv_mul hf hg]
  rfl

theorem WaveActualJet.eventually_differentiableAt (h : WaveActualJet n f z A) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w := h.1.mono fun _ hw => hw.differentiableAt (by simp)

end Radial

/-- The factors of the correction near a point `z`, with their bounds. The number `β` is the decay
of the fast coefficients in `κ`. -/
structure WaveActualLocal (m r : ℕ) (A ε D₁ β : ℝ) (T h c Q : InwardSpherePoint → ℝ)
    (f : ℕ → InwardSpherePoint → ℝ) (z : InwardSpherePoint) : Prop where
  taper : WaveActualJet (m + 1) T z A
  taper_radial : WaveActualJet m (waveActualRadial T) z (A * ε)
  slow : WaveActualJet (m + 1) h z (A * (ε ^ 2 * D₁ ^ 2))
  slow_radial : WaveActualJet m (waveActualRadial h) z (A * (ε ^ 3 * D₁ ^ 2))
  cutoff : WaveActualJet (m + 1) c z A
  cutoff_radial : ∀ᶠ w in 𝓝 z, waveActualRadial c w = 0
  layer : WaveActualJet (m + 1) Q z (A * ε ^ 4)
  fast : ∀ j < r + 3, WaveActualJet (m + 2) (f j) z (A * β * D₁ ^ (8 * j))

/-- The correction near a point. -/
@[expose] noncomputable def waveActualCorrection (r : ℕ) (ε : ℝ) (T h c Q : InwardSpherePoint → ℝ)
    (f : ℕ → InwardSpherePoint → ℝ) (w : InwardSpherePoint) : ℝ :=
  T w * (h w + c w * ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) * f j w + Q w)

/-- The part of the velocity of the layer. -/
@[expose] noncomputable def waveActualLayerVelocity (ε : ℝ) (T Q : InwardSpherePoint → ℝ)
    (w : InwardSpherePoint) : ℝ := 2 * ε⁻¹ * waveActualRadial (fun w => T w * Q w) w

/-- The velocity of the incident waves with the cutoffs. -/
@[expose] noncomputable def waveActualLeading (T c : InwardSpherePoint → ℝ)
    (f : ℕ → InwardSpherePoint → ℝ) (w : InwardSpherePoint) : ℝ :=
  c w * T w * (2 * waveActualRadial (f 0) w)

namespace WaveActualLocal

variable {m r : ℕ} {A ε D₁ β : ℝ} {T h c Q : InwardSpherePoint → ℝ}
  {f : ℕ → InwardSpherePoint → ℝ} {z : InwardSpherePoint}

/-- The bound of the velocity of the layer. -/
theorem layerVelocity (H : WaveActualLocal m r A ε D₁ β T h c Q f z) (hε : 0 < ε) :
    WaveActualJet m (waveActualLayerVelocity ε T Q) z ((2 : ℝ) ^ (2 * m + 2) * A ^ 2 * ε ^ 3) := by
  have h₁ := (H.taper.mul H.layer).radial.const_mul (2 * ε⁻¹)
  refine h₁.mono (le_of_eq ?_)
  rw [abs_of_pos (by positivity)]
  field_simp
  ring

/-- The sum of the fast coefficients of order at least one. -/
private theorem tail (H : WaveActualLocal m r A ε D₁ β T h c Q f z) (hε : 0 < ε) (hD : 1 ≤ D₁)
    (hβ : β ≤ 1) (hsmall : ε * D₁ ^ 8 ≤ 1) :
    WaveActualJet (m + 1) (fun w => ∑ j ∈ Finset.range (r + 2), ε ^ (j + 3) * f (j + 1) w) z
      ((r + 2 : ℝ) * (A * (ε ^ 3 * D₁ ^ 8))) := by
  have hA := H.taper.nonneg
  have hD₀ : 0 ≤ D₁ := zero_le_one.trans hD
  have h₁ := WaveActualJet.sum (n := m + 1) (z := z) (Finset.range (r + 2))
    (F := fun j w => ε ^ (j + 3) * f (j + 1) w) (C := fun _ => A * (ε ^ 3 * D₁ ^ 8)) fun j hj => by
      have hj' := Finset.mem_range.1 hj
      refine (((H.fast (j + 1) (by omega)).of_le (Nat.le_succ _)).const_mul (ε ^ (j + 3))).mono ?_
      rw [abs_of_pos (pow_pos hε _)]
      calc
        _ = β * (ε * D₁ ^ 8) ^ j * (A * (ε ^ 3 * D₁ ^ 8)) := by
          rw [mul_pow, ← pow_mul, show 8 * (j + 1) = 8 * j + 8 by ring, pow_add ε, pow_add D₁]
          ring
        _ ≤ 1 * 1 * (A * (ε ^ 3 * D₁ ^ 8)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hβ (pow_le_one₀ (by positivity) hsmall)
            (by positivity) zero_le_one) (by positivity)
        _ = _ := by ring
  refine h₁.mono (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The remainder of the velocity after the leading waves and the layer. -/
private noncomputable def remainder (r : ℕ) (ε : ℝ) (T h c : InwardSpherePoint → ℝ)
    (f : ℕ → InwardSpherePoint → ℝ) (w : InwardSpherePoint) : ℝ :=
  2 * ε⁻¹ * ((T w * waveActualRadial h w + h w * waveActualRadial T w) +
    (T w * (c w * waveActualRadial (fun w => ∑ j ∈ Finset.range (r + 2), ε ^ (j + 3) *
      f (j + 1) w) w) + c w * (ε ^ 2 * f 0 w + ∑ j ∈ Finset.range (r + 2), ε ^ (j + 3) *
        f (j + 1) w) * waveActualRadial T w))

private theorem velocity_eq (H : WaveActualLocal m r A ε D₁ β T h c Q f z) (hε : 0 < ε)
    (hD : 1 ≤ D₁) (hβ : β ≤ 1) (hsmall : ε * D₁ ^ 8 ≤ 1) :
    (fun w => 2 * ε⁻¹ * waveActualRadial (waveActualCorrection r ε T h c Q f) w) =ᶠ[𝓝 z]
      fun w => ε * waveActualLeading T c f w + remainder r ε T h c f w +
        waveActualLayerVelocity ε T Q w := by
  have hS := H.tail hε hD hβ hsmall
  set S' : InwardSpherePoint → ℝ := fun w => ∑ j ∈ Finset.range (r + 2), ε ^ (j + 3) * f (j + 1) w
    with hS'
  have hf := (H.fast 0 (by omega)).eventually_differentiableAt
  filter_upwards [H.taper.eventually_differentiableAt, H.slow.eventually_differentiableAt,
    H.cutoff.eventually_differentiableAt, H.layer.eventually_differentiableAt, hf,
    hS.eventually_differentiableAt, H.cutoff_radial] with w hT hh hc hQ hf hS hc₀
  have h₁ : waveActualCorrection r ε T h c Q f = fun w => (T w * h w +
      T w * (c w * (ε ^ 2 * f 0 w + S' w))) + T w * Q w := by
    funext w
    rw [waveActualCorrection, Finset.sum_range_succ', hS']
    ring
  have h₂ : DifferentiableAt ℝ (fun w => ε ^ 2 * f 0 w) w := hf.const_mul (ε ^ 2)
  have h₃ : DifferentiableAt ℝ (fun w => ε ^ 2 * f 0 w + S' w) w := h₂.add hS
  have h₄ : DifferentiableAt ℝ (fun w => c w * (ε ^ 2 * f 0 w + S' w)) w := hc.mul h₃
  have h₅ : DifferentiableAt ℝ (fun w => T w * (c w * (ε ^ 2 * f 0 w + S' w))) w := hT.mul h₄
  have h₆ : DifferentiableAt ℝ (fun w => T w * h w) w := hT.mul hh
  have h₇ : DifferentiableAt ℝ (fun w => T w * Q w) w := hT.mul hQ
  have h₈ : DifferentiableAt ℝ (fun w => T w * h w + T w * (c w * (ε ^ 2 * f 0 w + S' w))) w :=
    h₆.add h₅
  rw [h₁, waveActualRadial_add h₈ h₇, waveActualRadial_add h₆ h₅, waveActualRadial_mul hT hh,
    waveActualRadial_mul hT h₄, waveActualRadial_mul hc h₃, hc₀,
    waveActualRadial_add h₂ hS, waveActualRadial_const_mul hf, waveActualLayerVelocity,
    waveActualLeading, remainder]
  field_simp
  ring

/-- The constant of the remainder. -/
@[expose] noncomputable def cost (m r : ℕ) (A : ℝ) : ℝ :=
  2 * (2 * 2 ^ m * A ^ 2 + (2 ^ m) ^ 3 * (r + 2) * A ^ 3 + (2 ^ m) ^ 2 * (r + 3) * A ^ 3)

theorem cost_nonneg (m r : ℕ) (hA : 0 ≤ A) : 0 ≤ cost m r A := by
  unfold cost
  positivity

private theorem remainder_jet (H : WaveActualLocal m r A ε D₁ β T h c Q f z) (hε : 0 < ε)
    (hD : 1 ≤ D₁) (hβ : β ≤ 1) (hsmall : ε * D₁ ^ 8 ≤ 1) :
    WaveActualJet m (remainder r ε T h c f) z (cost m r A * (ε ^ 2 * D₁ ^ 8)) := by
  have hA := H.taper.nonneg
  have hS := H.tail hε hD hβ hsmall
  have hT := H.taper.of_le (Nat.le_succ m)
  have hc := H.cutoff.of_le (Nat.le_succ m)
  have hf : WaveActualJet m (fun w => ε ^ 2 * f 0 w) z (A * ε ^ 2) := by
    refine (((H.fast 0 (by omega)).of_le (by omega : m ≤ m + 2)).const_mul (ε ^ 2)).mono ?_
    rw [abs_of_pos (pow_pos hε 2), mul_zero, pow_zero, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hβ) (by positivity)
  have h₁ := (hT.mul H.slow_radial).add ((H.slow.of_le (Nat.le_succ m)).mul H.taper_radial)
  have h₂ := hT.mul (hc.mul hS.radial)
  have h₃ := (hc.mul (hf.add (hS.of_le (Nat.le_succ m)))).mul H.taper_radial
  refine ((h₁.add (h₂.add h₃)).const_mul (2 * ε⁻¹)).mono ?_
  rw [abs_of_pos (by positivity)]
  have hD₈ : D₁ ^ 2 ≤ D₁ ^ 8 := pow_le_pow_right₀ hD (by norm_num)
  have hD₀ : 1 ≤ D₁ ^ 8 := one_le_pow₀ hD
  have h₄ : ε ^ 3 * D₁ ^ 8 ≤ ε ^ 2 := by
    calc
      _ = ε ^ 2 * (ε * D₁ ^ 8) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  have h₅ : A * ε ^ 2 + (r + 2 : ℝ) * (A * (ε ^ 3 * D₁ ^ 8)) ≤ (r + 3 : ℝ) * A * ε ^ 2 := by
    calc
      _ ≤ A * ε ^ 2 + (r + 2 : ℝ) * (A * ε ^ 2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 2 * ε⁻¹ * ((2 ^ m * (A * (A * (ε ^ 3 * D₁ ^ 8))) + 2 ^ m * (A * (ε ^ 2 * D₁ ^ 8) *
          (A * ε))) + (2 ^ m * (A * (2 ^ m * (A * (2 ^ m * ((r + 2 : ℝ) *
            (A * (ε ^ 3 * D₁ ^ 8))))))) + 2 ^ m * (2 ^ m * (A * ((r + 3 : ℝ) * A * ε ^ 2)) *
              (A * (ε * D₁ ^ 8))))) := by
      gcongr
      exact le_mul_of_one_le_right hε.le hD₀
    _ = _ := by
      rw [cost]
      field_simp
      ring

/-- Lemma 6.2 and (5.7), the second-order terms: near the point the velocity of the correction is
`ε` times the leading velocity plus the velocity of the layer, up to an error whose derivatives of
order at most `m` are at most a constant times `ε² D₁⁸`. -/
theorem exists_velocity (H : WaveActualLocal m r A ε D₁ β T h c Q f z) (hε : 0 < ε)
    (hD : 1 ≤ D₁) (hβ : β ≤ 1) (hsmall : ε * D₁ ^ 8 ≤ 1) :
    ∃ e : InwardSpherePoint → ℝ, WaveActualJet m e z (cost m r A * (ε ^ 2 * D₁ ^ 8)) ∧
      (fun w => 2 * ε⁻¹ * waveActualRadial (waveActualCorrection r ε T h c Q f) w) =ᶠ[𝓝 z]
        fun w => ε * waveActualLeading T c f w + e w + waveActualLayerVelocity ε T Q w :=
  ⟨_, H.remainder_jet hε hD hβ hsmall, H.velocity_eq hε hD hβ hsmall⟩

/-- The bound of the leading velocity. -/
theorem leading (H : WaveActualLocal m r A ε D₁ β T h c Q f z) :
    WaveActualJet m (waveActualLeading T c f) z (2 * (2 ^ m) ^ 3 * A ^ 3 * β) := by
  have h₁ := (((H.fast 0 (by omega)).of_le (by omega : m + 1 ≤ m + 2)).radial).const_mul 2
  refine (((H.cutoff.of_le (Nat.le_succ m)).mul (H.taper.of_le (Nat.le_succ m))).mul h₁).mono
    (le_of_eq ?_)
  rw [abs_two, mul_zero, pow_zero]
  ring

end WaveActualLocal

end NLW
