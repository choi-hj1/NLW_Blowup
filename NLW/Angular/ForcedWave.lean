module

public import NLW.Angular.ForcedCharacteristic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The Eulerian forced Burgers solution before characteristic crossing -/

public section

open MeasureTheory
open scoped ContDiff Topology

namespace NLW

/-- The initial spatial and angular labels of a point on a Burgers characteristic. -/
@[expose] noncomputable def burgCharacteristicLabel (b n : ℝ) (v : ℝ × ℝ) (a : ℝ × ℝ → ℝ)
    (p : ℝ × (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  let y₀ := p.2.1 - (p.1 - 1) • v
  (y₀, burgInverse (n * a y₀ * burgIntegral b p.1, p.2.2))

/-- A characteristic with a noncrossing angle recovers its initial labels. -/
theorem burgCharacteristicLabel_burgCharacteristic {b n κ : ℝ} {v y₀ : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} (h : |n * a y₀ * burgIntegral b κ| < 1) (θ₀ : ℝ) :
    burgCharacteristicLabel b n v a (burgCharacteristic b n (a y₀) v y₀ θ₀ κ) = (y₀, θ₀) := by
  simp only [burgCharacteristicLabel, burgCharacteristic, add_sub_cancel_right, burg_inverse_left h]

/-- The path from the inverse labels passes through the prescribed endpoint. -/
theorem burgCharacteristic_burgCharacteristicLabel (b n : ℝ) (v : ℝ × ℝ) (a : ℝ × ℝ → ℝ)
    (p : ℝ × (ℝ × ℝ) × ℝ) :
    let z := burgCharacteristicLabel b n v a p
    burgCharacteristic b n (a z.1) v z.1 z.2 p.1 = p := by
  rcases p with ⟨κ, y, θ⟩
  simp only [burgCharacteristicLabel, burgCharacteristic, sub_add_cancel, burg_inverse_spec]

/-- The forced solution in Eulerian coordinates, evaluated using the inverse
labels at the current point. -/
@[expose] noncomputable def forcedBurgWave (b n κ₀ : ℝ) (v : ℝ × ℝ) (a : ℝ × ℝ → ℝ)
    (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  let z := burgCharacteristicLabel b n v a p
  forcedBurgCharacteristic b n (a z.1) κ₀ v z.1 z.2 F p.1

@[simp]
theorem forcedBurgWave_initial (b n κ₀ : ℝ) (v : ℝ × ℝ) (a : ℝ × ℝ → ℝ)
    (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (y : ℝ × ℝ) (θ : ℝ) :
    forcedBurgWave b n κ₀ v a F (κ₀, y, θ) = 0 := by
  simp only [forcedBurgWave, forcedBurgCharacteristic_self]

/-- Restricting the Eulerian solution to a noncrossing characteristic
recovers the corresponding scalar forced solution. -/
theorem forcedBurgWave_burgCharacteristic {b n κ₀ κ : ℝ} {v y₀ : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} (h : |n * a y₀ * burgIntegral b κ| < 1)
    (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (θ₀ : ℝ) :
    forcedBurgWave b n κ₀ v a F (burgCharacteristic b n (a y₀) v y₀ θ₀ κ) =
      forcedBurgCharacteristic b n (a y₀) κ₀ v y₀ θ₀ F κ := by
  unfold forcedBurgWave
  dsimp only
  rw [burgCharacteristicLabel_burgCharacteristic h]
  rfl

private theorem contDiff_dampedIntegral_with_labels (b κ₀ : ℝ)
    {g : ℝ → ((ℝ × ℝ) × ℝ) → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) × ℝ => dampedIntegral b κ₀ (fun s => g s p.2) p.1) := by
  let ψ (p : ℝ × (ℝ × ℝ) × ℝ) (s : ℝ) := κ₀ + (p.1 - κ₀) * s
  let H (p : ℝ × (ℝ × ℝ) × ℝ) (s : ℝ) :=
    Real.exp (-b * (p.1 - ψ p s)) * g (ψ p s) p.2
  have hH : ContDiff ℝ ∞ (Function.uncurry H) := by
    change ContDiff ℝ ∞ (fun p : (ℝ × (ℝ × ℝ) × ℝ) × ℝ => Real.exp (-b * (p.1.1 - ψ p.1 p.2)) *
      Function.uncurry g (ψ p.1 p.2, p.1.2))
    unfold ψ
    fun_prop
  have hInt : ContDiff ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, H p s) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hH.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self
      (measure_Ioc_lt_top (μ := volume)).ne
  have heq : (fun p : ℝ × (ℝ × ℝ) × ℝ => dampedIntegral b κ₀ (fun s => g s p.2) p.1) =
      fun p => (p.1 - κ₀) • ∫ s in (0 : ℝ)..1, H p s := by
    funext p
    unfold dampedIntegral
    simpa only [H, ψ, mul_zero, add_zero, mul_one, add_sub_cancel] using
      (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
        (fun t => Real.exp (-b * (p.1 - t)) * g t p.2) (p.1 - κ₀) κ₀).symm
  rw [heq]
  exact (contDiff_fst.sub contDiff_const).smul hInt

private theorem contDiffAt_burgCharacteristicLabel {b n : ℝ} {v : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {p : ℝ × (ℝ × ℝ) × ℝ} (ha : ContDiff ℝ ∞ a)
    (hp : |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| < 1) :
    ContDiffAt ℝ ∞ (burgCharacteristicLabel b n v a) p := by
  let foot := fun q : ℝ × (ℝ × ℝ) × ℝ => q.2.1 - (q.1 - 1) • v
  have hfoot : ContDiffAt ℝ ∞ foot p := by unfold foot; fun_prop
  have harg : ContDiffAt ℝ ∞ (fun q => (n * a (foot q) * burgIntegral b q.1, q.2.2)) p :=
    ((contDiffAt_const.mul (ha.contDiffAt.comp p hfoot)).mul
      ((contDiff_burgIntegral b).contDiffAt.comp p contDiffAt_fst)).prodMk contDiffAt_snd.snd
  exact hfoot.prodMk ((cont_diff_at_burg_inverse hp).comp p harg)

/-- Smooth initial amplitudes and smooth forcing give a smooth Eulerian
solution at every point whose characteristic labels have not crossed. -/
theorem contDiffAt_forcedBurgWave {b n κ₀ : ℝ} {v : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : ℝ × (ℝ × ℝ) × ℝ}
    (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F)
    (hp : |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| < 1) :
    ContDiffAt ℝ ∞ (forcedBurgWave b n κ₀ v a F) p := by
  let g (s : ℝ) (z : (ℝ × ℝ) × ℝ) :=
    burgJacobian b n (a z.1) z.2 s * F (burgCharacteristic b n (a z.1) v z.1 z.2 s)
  let J (q : ℝ × (ℝ × ℝ) × ℝ) := burgJacobian b n (a q.2.1) q.2.2 q.1
  let U (q : ℝ × (ℝ × ℝ) × ℝ) := dampedIntegral b κ₀ (fun s => g s q.2) q.1
  let Q (q : ℝ × (ℝ × ℝ) × ℝ) := (q.1, burgCharacteristicLabel b n v a q)
  have hI := contDiff_burgIntegral b
  have hJ : ContDiff ℝ ∞ J := by
    unfold J burgJacobian
    fun_prop
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    simp only [g, burgJacobian, burgCharacteristic]
    fun_prop
  have hU : ContDiff ℝ ∞ U := contDiff_dampedIntegral_with_labels b κ₀ hg
  have hQ : ContDiffAt ℝ ∞ Q p := contDiffAt_fst.prodMk (contDiffAt_burgCharacteristicLabel ha hp)
  have hJ₀ : J (Q p) ≠ 0 := (burgJacobian_pos hp (burgCharacteristicLabel b n v a p).2).ne'
  exact (hU.contDiffAt.div hJ.contDiffAt hJ₀).comp p hQ

/-- In Eulerian coordinates the Fréchet derivative in the incoming Burgers
direction equals the source minus the full linearized damping term. -/
theorem fderiv_forcedBurgWave_characteristic {b n κ₀ : ℝ} {v : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : ℝ × (ℝ × ℝ) × ℝ}
    (hb : 0 < b) (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F)
    (hp : |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| < 1) :
    let Q := forcedBurgWave b n κ₀ v a F
    let qθ := deriv (fun z => burgWave b n v a (p.1, p.2.1, z)) p.2.2
    fderiv ℝ Q p (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) =
      F p - (b + n * b ^ 2 * p.1 ^ 2 * qθ) * Q p := by
  intro Q qθ
  let z := burgCharacteristicLabel b n v a p
  let path := burgCharacteristic b n (a z.1) v z.1 z.2
  let U := forcedBurgCharacteristic b n (a z.1) κ₀ v z.1 z.2 F
  have hpath : path p.1 = p := burgCharacteristic_burgCharacteristicLabel b n v a p
  have hsmall : |n * a z.1 * burgIntegral b p.1| < 1 := hp
  have hcurve : HasDerivAt path (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) p.1 := by
    have h := hasDerivAt_burgCharacteristic (v := v) hb hsmall z.2
    change HasDerivAt path (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a (path p.1)) p.1 at h
    rwa [hpath] at h
  have hlocal : ∀ᶠ s in 𝓝 p.1, |n * a z.1 * burgIntegral b s| < 1 :=
    (continuousAt_const.mul (continuous_burgIntegral b).continuousAt).abs.eventually_lt
      continuousAt_const hsmall
  have hevent : (fun s => Q (path s)) =ᶠ[𝓝 p.1] U :=
    hlocal.mono fun _ hs => forcedBurgWave_burgCharacteristic hs F z.2
  have hvalue : U p.1 = Q p := hevent.eq_of_nhds.symm.trans (congrArg Q hpath)
  have hforced := (hasDerivAt_forcedBurgCharacteristic (κ₀ := κ₀) (v := v)
    hb hsmall hF.continuous z.2).congr_of_eventuallyEq hevent
  change HasDerivAt (fun s => Q (path s))
    (F (path p.1) - (b + n * b ^ 2 * p.1 ^ 2 *
      deriv (fun t => burgWave b n v a ((path p.1).1, (path p.1).2.1, t)) (path p.1).2.2) * U p.1)
    p.1 at hforced
  rw [hpath, hvalue] at hforced
  have hQ := (contDiffAt_forcedBurgWave (κ₀ := κ₀) ha hF hp).differentiableAt (by simp)
  have hcomp := hQ.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hcurve hpath.symm
  exact hcomp.unique hforced

end NLW
