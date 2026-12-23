module

public import NLW.Acoustic.SeedTaperMean
import NLW.Angular.LayerFirst
import NLW.Angular.LayerFastInverse
import NLW.Angular.InwardTiltFourier
import NLW.Angular.CircleShift
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The time inverse does not see functions of the slow variables

Lemma 3.10, the correction `B₁ = ∂_Ω⁻¹ (f - ⟨f⟩)`, where `ε² f` is the normal coefficient (3.18) of
the graph without this correction. The inverse of the time derivative `∂_Ω` acts on the nonzero
angular frequencies. So it is linear and it vanishes on functions which are constant in the two
angles, at each fixed slow point.
-/

public section

open Set MeasureTheory
open scoped Real

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The Fourier coefficients of a constant at nonzero frequency vanish. -/
private theorem coeff_one {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun _ ↦ (1 : ℂ)) n = 0 := by
  have h := fourierCoeffOn_deriv_two_pi (f := fun _ : ℝ ↦ (1 : ℂ)) (fun _ ↦ rfl) contDiff_const n
  have h₀ : deriv (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := deriv_const' _
  rw [h₀] at h
  have h₁ : AddCircle.fourierCoeffOn (mul_pos zero_lt_two Real.pi_pos) (fun _ : ℝ ↦ (0 : ℂ)) n = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp only [smul_zero, intervalIntegral.integral_zero]
  rw [h₁] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn))

private theorem coeff_affine {f : ℝ → ℂ} (hf : Continuous f) (c a : ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ c * (f t - a)) n =
      c * (AddCircle.fourierCoeffOn Real.two_pi_pos f n -
        a * AddCircle.fourierCoeffOn Real.two_pi_pos (fun _ ↦ (1 : ℂ)) n) := by
  have h₀ : Continuous fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) :=
    (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  rw [AddCircle.fourierCoeffOn_const_mul, ← AddCircle.fourierCoeffOn_const_mul _ a]
  congr 1
  simp only [AddCircle.fourierCoeffOn_eq_integral, smul_eq_mul]
  have i₁ : IntervalIntegrable (fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) * f x)
      volume 0 (2 * π) := (h₀.mul hf).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) * (a * 1))
      volume 0 (2 * π) := (h₀.mul continuous_const).intervalIntegrable _ _
  rw [← smul_sub, ← intervalIntegral.integral_sub i₁ i₂]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Subtracting a constant does not change the coefficients of nonzero frequency. -/
private theorem torusCoeff_affine {F : Angles → ℂ} (hF : Continuous F) (c a : ℂ) {k : ℤ × ℤ} (hk : k ≠ 0) :
    torusTiltCoeff (fun θ ↦ c * (F θ - a)) k = c * torusTiltCoeff F k := by
  let e (n : ℤ) := AddCircle.fourierCoeffOn Real.two_pi_pos (fun _ ↦ (1 : ℂ)) n
  let G (s : ℝ) := AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (s, t)) k.2
  have hG : Continuous G := by
    have h₀ : Continuous fun x : ℝ ↦ AddCircle.fourier (-k.2) (x : AddCircle (2 * π - 0)) :=
      (AddCircle.fourier (-k.2)).continuous.comp (AddCircle.continuous_mk' _)
    have h₁ : G = fun s ↦ (1 / (2 * π - 0)) • ∫ t in (0 : ℝ)..2 * π,
        AddCircle.fourier (-k.2) (t : AddCircle (2 * π - 0)) • F (s, t) :=
      funext fun s ↦ AddCircle.fourierCoeffOn_eq_integral _ _ _
    rw [h₁]
    have h₂ : Continuous fun p : ℝ × ℝ ↦
        AddCircle.fourier (-k.2) (p.2 : AddCircle (2 * π - 0)) • F (p.1, p.2) :=
      (h₀.comp continuous_snd).smul hF
    have h₃ : Continuous fun s : ℝ ↦ ∫ t in (0 : ℝ)..2 * π,
        AddCircle.fourier (-k.2) (t : AddCircle (2 * π - 0)) • F (s, t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun s t ↦ AddCircle.fourier (-k.2) (t : AddCircle (2 * π - 0)) • F (s, t)) h₂ 0 (2 * π)
    exact h₃.const_smul (1 / (2 * π - 0) : ℝ)
  have h₁ : torusTiltCoeff (fun θ ↦ c * (F θ - a)) k =
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ c * (G s - a * e k.2)) k.1 :=
    congrArg (fun g ↦ AddCircle.fourierCoeffOn Real.two_pi_pos g k.1) (funext fun s ↦
      coeff_affine (hF.comp (by fun_prop : Continuous fun t : ℝ ↦ (s, t))) c a k.2)
  rw [h₁, coeff_affine hG]
  have h₂ : e k.2 * e k.1 = 0 := by
    by_cases h : k.1 = 0
    · have h' : k.2 ≠ 0 := fun h' ↦ hk (Prod.ext h h')
      exact mul_eq_zero_of_left (coeff_one h') _
    · exact mul_eq_zero_of_right _ (coeff_one h)
  change c * (torusTiltCoeff F k - a * e k.2 * e k.1) = _
  rw [mul_assoc, h₂, mul_zero, sub_zero]

/-- The time inverse at a fixed slow point: for functions `f` and `g` of the angles with `g = c (f -
a)`, where `a` is constant, the time inverses satisfy `∂_Ω⁻¹ g = c ∂_Ω⁻¹ f`. -/
theorem outerExactQuiet_timeInv {K K' : Type*} {P : ℕ} {f : K → Lift → ℝ} {g : K' → Lift → ℝ} {k : K}
    {k' : K'} {q : Lift} (hf : Continuous fun θ : Angles ↦ f k (q.1, θ)) (c a : ℝ)
    (hg : ∀ θ : Angles, g k' (q.1, θ) = c * (f k (q.1, θ) - a)) :
    seedTaperTimeInv P g k' q = c * seedTaperTimeInv P f k q := by
  have h₁ : latticeTemporalPrimitive P (torusTiltLatticeCoeff fun θ ↦ (g k' (q.1, θ) : ℂ)) =
      fun l ↦ (c : ℂ) * latticeTemporalPrimitive P (torusTiltLatticeCoeff fun θ ↦ (f k (q.1, θ) : ℂ)) l := by
    funext l
    by_cases hl : l.1 = 0
    · rw [lattice_temporal_primitive_eq_zero _ _ hl, lattice_temporal_primitive_eq_zero _ _ hl, mul_zero]
    · have h₂ : (fun θ ↦ (g k' (q.1, θ) : ℂ)) = fun θ ↦ (c : ℂ) * ((f k (q.1, θ) : ℂ) - (a : ℂ)) :=
        funext fun θ ↦ by rw [hg θ, Complex.ofReal_mul, Complex.ofReal_sub]
      have h₃ : torusTiltLatticeCoeff (fun θ ↦ (g k' (q.1, θ) : ℂ)) l =
          c * torusTiltLatticeCoeff (fun θ ↦ (f k (q.1, θ) : ℂ)) l := by
        unfold torusTiltLatticeCoeff
        by_cases h : l.2 = 0
        · rw [ite_eq_left h, ite_eq_left h, h₂]
          exact torusCoeff_affine (Complex.continuous_ofReal.comp hf) c a hl
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      unfold latticeTemporalPrimitive
      rw [h₃, mul_div_assoc]
  unfold seedTaperTimeInv layerMovingDefectPrimitive inwardTemporalCorrector layerFastInverse
  rw [h₁]
  have h₄ : ∀ F : WaveLattice → ℂ, latticeReconstruct 0 (fun l ↦ (c : ℂ) * F l) q.2 0 =
      c * latticeReconstruct 0 F q.2 0 := fun F ↦ by
    unfold latticeReconstruct latticeSeries
    rw [← tsum_mul_left]
    exact tsum_congr fun l ↦ by ring
  rw [h₄]
  exact Complex.re_ofReal_mul c _

end NLW
