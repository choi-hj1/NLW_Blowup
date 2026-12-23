module

public import NLW.Acoustic.SeedTaperMean
import NLW.Angular.LayerFirst
import NLW.Angular.LayerFastInverse
import NLW.Angular.InwardTiltFourier
import NLW.Angular.LatticeSeries
import NLW.Angular.LatticeCharacter
import NLW.Angular.LatticeDecay
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The time inverse is linear

Section 4.1. The inverse of the time derivative on the part without angular mean is defined through
the Fourier coefficients in the two angles. At a fixed slow point it is linear in the function. -/

public section

open Set MeasureTheory
open scoped Real ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

private theorem continuous_char (n : ℤ) :
    Continuous fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) :=
  (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)

private theorem coeff_linear {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f t + c * g t) n =
      AddCircle.fourierCoeffOn Real.two_pi_pos f n + c * AddCircle.fourierCoeffOn Real.two_pi_pos g n := by
  have h₀ := continuous_char n
  rw [← AddCircle.fourierCoeffOn_const_mul]
  simp only [AddCircle.fourierCoeffOn_eq_integral, smul_eq_mul]
  have i₁ : IntervalIntegrable (fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) * f x)
      volume 0 (2 * π) := (h₀.mul hf).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun x : ℝ ↦ AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) * (c * g x))
      volume 0 (2 * π) := (h₀.mul (continuous_const.mul hg)).intervalIntegrable _ _
  rw [← smul_add, ← intervalIntegral.integral_add i₁ i₂]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private theorem continuous_coeff {F : Angles → ℂ} (hF : Continuous F) (n : ℤ) :
    Continuous fun s ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (s, t)) n := by
  have h₁ : (fun s ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (s, t)) n) = fun s ↦
      (1 / (2 * π - 0)) • ∫ t in (0 : ℝ)..2 * π,
        AddCircle.fourier (-n) (t : AddCircle (2 * π - 0)) • F (s, t) :=
    funext fun s ↦ AddCircle.fourierCoeffOn_eq_integral _ _ _
  rw [h₁]
  have h₂ : Continuous fun p : ℝ × ℝ ↦
      AddCircle.fourier (-n) (p.2 : AddCircle (2 * π - 0)) • F (p.1, p.2) :=
    ((continuous_char n).comp continuous_snd).smul hF
  have h₃ : Continuous fun s : ℝ ↦ ∫ t in (0 : ℝ)..2 * π,
      AddCircle.fourier (-n) (t : AddCircle (2 * π - 0)) • F (s, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun s t ↦ AddCircle.fourier (-n) (t : AddCircle (2 * π - 0)) • F (s, t)) h₂ 0 (2 * π)
  exact h₃.const_smul (1 / (2 * π - 0) : ℝ)

private theorem torusCoeff_linear {F G : Angles → ℂ} (hF : Continuous F) (hG : Continuous G) (c : ℂ) :
    torusTiltLatticeCoeff (fun θ ↦ F θ + c * G θ) =
      torusTiltLatticeCoeff F + c • torusTiltLatticeCoeff G := by
  funext l
  have hs (s : ℝ) : Continuous fun t : ℝ ↦ (s, t) := by fun_prop
  have h : torusTiltCoeff (fun θ ↦ F θ + c * G θ) l.1 = torusTiltCoeff F l.1 + c * torusTiltCoeff G l.1 := by
    have h₁ : torusTiltCoeff (fun θ ↦ F θ + c * G θ) l.1 = AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun s ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (s, t)) l.1.2 +
          c * AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ G (s, t)) l.1.2) l.1.1 :=
      congrArg (fun g ↦ AddCircle.fourierCoeffOn Real.two_pi_pos g l.1.1) (funext fun s ↦
        coeff_linear (hF.comp (hs s)) (hG.comp (hs s)) c l.1.2)
    rw [h₁, coeff_linear (continuous_coeff hF _) (continuous_coeff hG _)]
    rfl
  change torusTiltLatticeCoeff _ l = torusTiltLatticeCoeff F l + c * torusTiltLatticeCoeff G l
  unfold torusTiltLatticeCoeff
  by_cases h₀ : l.2 = 0
  · rw [ite_eq_left h₀, ite_eq_left h₀, ite_eq_left h₀, h]
  · rw [ite_eq_right h₀, ite_eq_right h₀, ite_eq_right h₀, mul_zero, add_zero]

/-- The time inverse of `f + c g` at a point of a chart, where `c` depends on the chart alone. -/
theorem seedStage_timeInv_linear {K : Type*} {W : SeedTaperWindow K} {f g : K → Lift → ℝ}
    (hf : SeedTaperReg W f) (hg : SeedTaperReg W g) (c : K → ℝ) (P : ℕ) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperTimeInv P (fun k q ↦ f k q + c k * g k q) k q =
      seedTaperTimeInv P f k q + c k * seedTaperTimeInv P g k q := by
  have hsm {h : K → Lift → ℝ} (hh : SeedTaperReg W h) :
      ContDiff ℝ ∞ fun θ : Angles ↦ (h k (q.1, θ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((hh.smooth k).comp_contDiff (contDiff_const.prodMk contDiff_id)
      fun θ ↦ ⟨hq.1, mem_univ _⟩)
  have hr {h : K → Lift → ℝ} (hh : SeedTaperReg W h) :
      RapidLattice (latticeTemporalPrimitive P (torusTiltLatticeCoeff fun θ ↦ (h k (q.1, θ) : ℂ))) :=
    (rapidLattice_torusTiltLatticeCoeff (hsm hh)
      (fun t s ↦ congrArg Complex.ofReal (hh.per₁ k q.1 hq.1 t s))
      (fun s t ↦ congrArg Complex.ofReal (hh.per₂ k q.1 hq.1 s t))).temporal_primitive P
  have h₁ : latticeTemporalPrimitive P (torusTiltLatticeCoeff fun θ ↦
      ((f k (q.1, θ) + c k * g k (q.1, θ) : ℝ) : ℂ)) =
        latticeTemporalPrimitive P (torusTiltLatticeCoeff fun θ ↦ (f k (q.1, θ) : ℂ)) +
          (c k : ℂ) • latticeTemporalPrimitive P (torusTiltLatticeCoeff fun θ ↦ (g k (q.1, θ) : ℂ)) := by
    have h₂ : (fun θ ↦ ((f k (q.1, θ) + c k * g k (q.1, θ) : ℝ) : ℂ)) =
        fun θ ↦ (f k (q.1, θ) : ℂ) + (c k : ℂ) * (g k (q.1, θ) : ℂ) :=
      funext fun θ ↦ by rw [Complex.ofReal_add, Complex.ofReal_mul]
    rw [h₂, torusCoeff_linear (hsm hf).continuous (hsm hg).continuous]
    funext l
    simp only [latticeTemporalPrimitive, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  unfold seedTaperTimeInv layerMovingDefectPrimitive inwardTemporalCorrector layerFastInverse latticeReconstruct
  rw [h₁, lattice_series_add (hr hf) ((hr hg).smul _) (norm_lattice_char 0 _ _), lattice_series_smul,
    Complex.add_re, Complex.re_ofReal_mul]

end NLW
