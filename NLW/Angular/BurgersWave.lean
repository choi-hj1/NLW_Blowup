module

public import NLW.Angular.CosInverse
public import NLW.Angular.BurgersIntegral

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The damped incoming Burgers wave

The angular inverse gives a smooth wave before characteristic crossing. The
wave satisfies the transport equation by differentiation along its characteristics.
-/

public section

open scoped ContDiff Topology

namespace NLW

/-- The damped Burgers wave in the radial, slow spatial and angular coordinates. -/
@[expose] noncomputable def burgWave (b n : ℝ) (v : ℝ × ℝ) (a : (ℝ × ℝ) → ℝ)
    (p : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  let a0 := a (p.2.1 - (p.1 - 1) • v)
  a0 * Real.cos (burgInverse (n * a0 * burgIntegral b p.1, p.2.2)) *
    Real.exp (-b * (p.1 - 1))

/-- The wave has the prescribed cosine data at the normalization point. -/
@[simp] theorem burgWave_one (b n : ℝ) (v : ℝ × ℝ) (a : (ℝ × ℝ) → ℝ)
    (y : ℝ × ℝ) (z : ℝ) :
    burgWave b n v a (1, y, z) = a y * Real.cos z := by
  have hz : burgInverse (0, z) = z := by
    simpa only [zero_mul, add_zero] using burg_inverse_spec 0 z
  simp [burgWave, hz]

/-- At fixed radial and slow spatial coordinates, the wave is periodic in the angle
whenever the characteristic map is invertible. -/
theorem periodic_burgWave {b n κ : ℝ} {v y : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (h : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1) :
    Function.Periodic (fun z => burgWave b n v a (κ, y, z)) (2 * Real.pi) := by
  intro z
  unfold burgWave
  dsimp only
  rw [burg_inverse_add_two_pi h, Real.cos_add_two_pi]

/-- Smooth initial amplitudes give a smooth wave at each point before crossing. -/
theorem contDiffAt_burgWave {b n : ℝ} {v : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    {p : ℝ × (ℝ × ℝ) × ℝ} (ha : ContDiff ℝ ∞ a)
    (h : |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| < 1) :
    ContDiffAt ℝ ∞ (burgWave b n v a) p := by
  let foot (q : ℝ × (ℝ × ℝ) × ℝ) := q.2.1 - (q.1 - 1) • v
  have hfoot : ContDiffAt ℝ ∞ foot p := by
    unfold foot
    fun_prop
  have hamp : ContDiffAt ℝ ∞ (fun q => a (foot q)) p := ha.contDiffAt.comp p hfoot
  have htime : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ => burgIntegral b q.1) p :=
    (contDiff_burgIntegral b).contDiffAt.comp p contDiffAt_fst
  have hin :
      ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ =>
        (n * a (foot q) * burgIntegral b q.1, q.2.2)) p :=
    ((contDiffAt_const.mul hamp).mul htime).prodMk contDiffAt_snd.snd
  have hinv := (cont_diff_at_burg_inverse h).comp p hin
  have hdamp : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ => Real.exp (-b * (q.1 - 1))) p := by
    fun_prop
  exact (hamp.mul hinv.cos).mul hdamp

/-- Differentiation in the incoming Burgers characteristic direction gives precisely
the linear damping term. -/
theorem fderiv_burgWave_apply_characteristic {b n : ℝ} {v : ℝ × ℝ}
    {a : (ℝ × ℝ) → ℝ} {p : ℝ × (ℝ × ℝ) × ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : 0 < b)
    (h : |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| < 1) :
    fderiv ℝ (burgWave b n v a) p (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) =
      -b * burgWave b n v a p := by
  let a0 := a (p.2.1 - (p.1 - 1) • v)
  let θ := burgInverse (n * a0 * burgIntegral b p.1, p.2.2)
  let path (s : ℝ) : ℝ × (ℝ × ℝ) × ℝ :=
    (s, p.2.1 + (s - p.1) • v, θ + n * a0 * burgIntegral b s * Real.cos θ)
  have hpath_at : path p.1 = p := by
    have hθ : θ + n * a0 * burgIntegral b p.1 * Real.cos θ = p.2.2 :=
      burg_inverse_spec _ _
    simp only [path, sub_self, zero_smul, add_zero, hθ, Prod.mk.eta]
  have hspace :
      HasDerivAt (fun s => p.2.1 + (s - p.1) • v) v p.1 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' p.1).sub_const p.1).smul_const v).const_add p.2.1
  have hangle : HasDerivAt (fun s => θ + n * a0 * burgIntegral b s * Real.cos θ)
      (n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) p.1 := by
    refine ((((hasDerivAt_burgIntegral hb p.1).const_mul (n * a0)).mul_const
      (Real.cos θ)).const_add θ).congr_deriv ?_
    change n * a0 * (b ^ 2 * p.1 ^ 2 * Real.exp (-b * (p.1 - 1))) * Real.cos θ =
      n * b ^ 2 * p.1 ^ 2 * (a0 * Real.cos θ * Real.exp (-b * (p.1 - 1)))
    ring
  have hpath : HasDerivAt path (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hspace.prodMk hangle)
  have hcont : ContinuousAt (fun s => |n * a0 * burgIntegral b s|) p.1 :=
    (continuousAt_const.mul (continuous_burgIntegral b).continuousAt).abs
  have hstrip : ∀ᶠ s in 𝓝 p.1, |n * a0 * burgIntegral b s| < 1 :=
    hcont.eventually_lt continuousAt_const h
  have hprofile : burgWave b n v a ∘ path =ᶠ[𝓝 p.1]
      (fun s => a0 * Real.cos θ * Real.exp (-b * (s - 1))) := by
    filter_upwards [hstrip] with s hs
    have hfoot : p.2.1 + (s - p.1) • v - (s - 1) • v = p.2.1 - (p.1 - 1) • v := by
      simp only [sub_smul]
      abel
    simp only [Function.comp_apply, burgWave, path, hfoot]
    change a0 * Real.cos (burgInverse (n * a0 * burgIntegral b s,
      θ + n * a0 * burgIntegral b s * Real.cos θ)) * Real.exp (-b * (s - 1)) = _
    rw [burg_inverse_left hs]
  have hdamp : HasDerivAt (fun s => a0 * Real.cos θ * Real.exp (-b * (s - 1)))
      (-b * burgWave b n v a p) p.1 := by
    refine ((((hasDerivAt_id' p.1).sub_const 1).const_mul (-b)).exp.const_mul
      (a0 * Real.cos θ)).congr_deriv ?_
    change a0 * Real.cos θ * (Real.exp (-b * (p.1 - 1)) * (-b * 1)) =
      -b * (a0 * Real.cos θ * Real.exp (-b * (p.1 - 1)))
    ring
  have hdiff := (contDiffAt_burgWave ha h).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hpath hpath_at.symm).unique
    (hdamp.congr_of_eventuallyEq hprofile)

end NLW
