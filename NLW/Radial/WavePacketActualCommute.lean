module

public import NLW.Radial.WavePacketActualMul
public import NLW.Radial.WavePacketActualCone

import all NLW.Angular.WaveMetricCommutator
import all NLW.Angular.SlowAmplitudeCancellation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Momenta against multiplications, with explicit constants

Lemma B.2, (B.5), and step 4 of the proof of Lemma 5.5. The commutator of a flat momentum with
multiplication by a smooth coefficient is multiplication by a derivative of the coefficient. Its
gain at the integer orders `|s| ≤ n` is bounded by the derivatives of orders `1, …, n + 1`. The
modulated amplitude `a E` of a harmonic has jets bounded by those of `a` and by the powers of the
wave vector.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "m[" v "]" => waveMomentumSymbol v

/-- The jets of a directional derivative. -/
theorem norm_iteratedFDeriv_wavePacket_fderiv_le {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (v : Space) (j : ℕ) (y : Space) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ a y v) y‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) a y‖ := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have h := (ContinuousLinearMap.apply ℝ ℂ v).norm_iteratedFDeriv_comp_left
    (hf.contDiffAt (x := y)) (n := j) (by exact_mod_cast le_top)
  have he : ‖(ContinuousLinearMap.apply ℝ ℂ v : (Space →L[ℝ] ℂ) →L[ℝ] ℂ)‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L =>
      (L.le_opNorm v).trans_eq (mul_comm _ _)
  refine h.trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

/-- A directional derivative of a temperate coefficient is temperate. -/
theorem hasTemperateGrowth_wavePacket_fderiv {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    (v : Space) : (fun y => fderiv ℝ a y v).HasTemperateGrowth := by
  refine ⟨(ha.1.fderiv_right (by simp)).clm_apply contDiff_const, fun n => ?_⟩
  obtain ⟨k, C, h⟩ := ha.2 (n + 1)
  refine ⟨k, ‖v‖ * C, fun y => ?_⟩
  rw [mul_assoc]
  exact (norm_iteratedFDeriv_wavePacket_fderiv_le ha.1 v n y).trans
    (mul_le_mul_of_nonneg_left (h y) (norm_nonneg v))

/-- The commutator of the momentum in direction `v` with multiplication by `a`
is multiplication by `-i ∂_v a`. -/
theorem wavePacket_momentum_mul_commutator (v : Space) {a : Space → ℂ}
    (ha : a.HasTemperateGrowth) :
    ((FM (m[v])).toLinearMap * (CM a).toLinearMap - (CM a).toLinearMap * (FM (m[v])).toLinearMap :
      End) = (-Complex.I) • (CM (fun y => fderiv ℝ a y v)).toLinearMap := by
  have hb := hasTemperateGrowth_wavePacket_fderiv ha v
  apply LinearMap.ext
  intro u
  ext y
  change (FM (m[v]) (CM a u) - CM a (FM (m[v]) u)) y =
    ((-Complex.I) • CM (fun y => fderiv ℝ a y v) u) y
  rw [sub_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply ha,
    SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul, smul_eq_mul,
    waveMomentumSymbol_apply_eq_shiftMomentumDerivation,
    waveMomentumSymbol_apply_eq_shiftMomentumDerivation, shift_momentum_derivation_apply,
    shift_momentum_derivation_apply]
  change -Complex.I * fderiv ℝ (CM a u : Space → ℂ) y v -
    a y * (-Complex.I * fderiv ℝ (u : Space → ℂ) y v) = -Complex.I * (fderiv ℝ a y v * u y)
  have hau : (CM a u : Space → ℂ) = a * (u : Space → ℂ) :=
    funext fun z ↦ SchwartzMap.smulLeftCLM_apply_apply ha u z
  rw [hau, fderiv_mul ((ha.1.differentiable (by simp)) y) u.differentiableAt]
  change -Complex.I * (a y * fderiv ℝ (u : Space → ℂ) y v + u y * fderiv ℝ a y v) -
    a y * (-Complex.I * fderiv ℝ (u : Space → ℂ) y v) = _
  ring

/-- Lemma B.2, (B.5): a flat momentum commutes with a slow multiplication up to an operator of order
zero whose bound sees only the derivatives of orders `1, …, n + 1`. -/
theorem waveGainOn_momentum_mul_commutator (n : ℕ) (v : Space) {a : Space → ℂ}
    (ha : a.HasTemperateGrowth) {G : ℝ}
    (hG : ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ (j + 1) a y‖ ≤ G) :
    WaveGainOn (-(n : ℤ)) n 0 (3 ^ n * (‖v‖ * G))
      ((FM (m[v])).toLinearMap * (CM a).toLinearMap -
        (CM a).toLinearMap * (FM (m[v])).toLinearMap) := by
  rw [wavePacket_momentum_mul_commutator v ha]
  intro s hs hs'
  have h := (waveGainOn_smulLeftCLM_of_iteratedFDeriv_le n
    (hasTemperateGrowth_wavePacket_fderiv ha v) (fun j hj y =>
      (norm_iteratedFDeriv_wavePacket_fderiv_le ha.1 v j y).trans
        (mul_le_mul_of_nonneg_left (hG j hj y) (norm_nonneg v))) s hs hs').smul (-Complex.I)
  simpa only [norm_neg, Complex.norm_I, one_mul] using h

/-- The jets of a plane wave. -/
theorem norm_iteratedFDeriv_l2ModulationPhase_le (w : Space) (n : ℕ) (y : Space) :
    ‖iteratedFDeriv ℝ n (l2ModulationPhase w) y‖ ≤ (2 * Real.pi * ‖w‖) ^ n := by
  let L : Space →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ w
  have hL : ‖L‖ = 2 * Real.pi * ‖w‖ := by
    rw [show ‖L‖ = ‖(2 * Real.pi) • innerSL ℝ w‖ from rfl, norm_smul, innerSL_apply_norm,
      Real.norm_of_nonneg Real.two_pi_pos.le]
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hg : ContDiff ℝ ∞ g := Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have he : l2ModulationPhase w = g ∘ L := by
    funext x
    rfl
  have hj (k : ℕ) : iteratedDeriv k g = fun t => Complex.I ^ k * g t := by
    induction k with
    | zero => funext t; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hd : HasDerivAt g (g t * Complex.I) t := by
        have h₀ : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        rw [one_mul] at h₀
        exact h₀.cexp
      rw [(hd.const_mul (Complex.I ^ k)).deriv]
      ring
  rw [he, ← hL]
  rw [L.iteratedFDeriv_comp_right hg y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hj, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h₁ : ‖Complex.I ^ n * g (L y)‖ = 1 := by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h₁, one_mul]

/-- The jets of a modulated amplitude: every derivative that falls on the
phase costs one factor of the wave vector. -/
theorem norm_iteratedFDeriv_mul_l2ModulationPhase_le {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (w : Space) {G : ℝ} {n : ℕ} (hG : ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G) (y : Space) :
    ‖iteratedFDeriv ℝ n (a * l2ModulationPhase w) y‖ ≤ G * (1 + 2 * Real.pi * ‖w‖) ^ n := by
  have hphase : ContDiff ℝ ∞ (l2ModulationPhase w) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((innerSL ℝ w).contDiff.const_smul (2 * Real.pi))).mul contDiff_const)
  have h := norm_iteratedFDeriv_mul_le (N := ∞) ha hphase y (n := n) (by exact_mod_cast le_top)
  refine h.trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (Nat.zero_le _) y)
  rw [one_pow, one_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hG j hjn y)
    (norm_iteratedFDeriv_l2ModulationPhase_le w (n - j) y) (norm_nonneg _) hG₀)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

end NLW
