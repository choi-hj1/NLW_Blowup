module

public import NLW.Acoustic.GraphTrialTaylorCoefficients
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

import Mathlib.Tactic.Ring

/-! # Finite differentiability of graph trial coefficients

The graph directions and drift use one graph derivative, the acoustic
coefficient uses two, and the amplitude-conjugated wave uses three.
-/

public section

open Finset Filter
open scoped ContDiff Topology

namespace NLW

/-- Multiplication by the independent scale shifts its Taylor coefficients. -/
theorem trialTaylorCoeff_scale_of_contDiffAt {F : ℝ → ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) :
    trialTaylorCoeff (fun H ↦ H * F H) n = layerShift (trialTaylorCoeff F) n := by
  have hX (k : ℕ) : trialTaylorCoeff id k = if k = 1 then 1 else 0 := by
    change trialTaylorCoeff (fun H ↦ H) k = _
    simpa only [pow_one, mul_one, id_eq] using trialTaylorCoeff_monomial 1 1 k
  rw [show (fun H ↦ H * F H) = (fun H ↦ id H * F H) from rfl,
    trialTaylorCoeff_mul contDiffAt_id hF, layerCauchyCoeff]
  simp only [hX]
  cases n with
  | zero => simp [layerShift]
  | succ n =>
    rw [sum_eq_single 1]
    · simp [layerShift]
    · intro b _ hb
      simp only [ite_eq_right hb, zero_mul]
    · exact fun hn ↦ (hn (mem_range.mpr (by omega))).elim

/-- The degree-`n` coefficient of a natural power needs only `n` derivatives. -/
theorem trialTaylorCoeff_pow_of_contDiffAt {F : ℝ → ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) (p : ℕ) :
    trialTaylorCoeff (fun H ↦ F H ^ p) n = cauchyPowCoeff (trialTaylorCoeff F) p n := by
  induction p generalizing n with
  | zero =>
    simpa only [pow_zero, one_mul, cauchyPowCoeff_zero] using
      trialTaylorCoeff_monomial 1 0 n
  | succ p ih =>
    simp only [pow_succ']
    rw [trialTaylorCoeff_mul hF (hF.pow p), cauchyPowCoeff_succ, layerCauchyCoeff]
    apply sum_congr rfl
    intro i _
    rw [ih (hF.of_le (by exact_mod_cast Nat.sub_le n i))]

private theorem trialTaylorCoeff_add_finite {F G : ℝ → ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) (hG : ContDiffAt ℝ n G 0) :
    trialTaylorCoeff (fun H ↦ F H + G H) n = trialTaylorCoeff F n + trialTaylorCoeff G n := by
  rw [trialTaylorCoeff, iteratedDeriv_fun_add hF hG]
  exact add_div _ _ _

private theorem trialTaylorCoeff_const_mul_finite (c : ℝ) (F : ℝ → ℝ) (n : ℕ) :
    trialTaylorCoeff (fun H ↦ c * F H) n = c * trialTaylorCoeff F n := by
  rw [trialTaylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
  rfl

private theorem layerShift_congr_finite {F G : ℕ → ℝ} {n : ℕ}
    (h : ∀ m ≤ n, F m = G m) : layerShift F n = layerShift G n := by
  cases n with
  | zero => rfl
  | succ n => exact h n (Nat.le_succ n)

private theorem trialTaylorCoeff_scale_twice_finite {F : ℝ → ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) :
    trialTaylorCoeff (fun H ↦ H * (H * F H)) n =
      layerShift (layerShift (trialTaylorCoeff F)) n := by
  have hh : ContDiffAt ℝ n (fun H ↦ H * F H) 0 := contDiffAt_id.mul hF
  rw [trialTaylorCoeff_scale_of_contDiffAt hh]
  exact layerShift_congr_finite fun m hm ↦
    trialTaylorCoeff_scale_of_contDiffAt (hF.of_le (by exact_mod_cast hm))

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

private theorem contDiffAt_trialField_finite {v : Point → Point} {U : Point → ℝ}
    {z : Point} {n : ℕ∞ω} (hv : ContDiffAt ℝ n v z) (hU : ContDiffAt ℝ (n + 1) U z) :
    ContDiffAt ℝ n (acousticFieldDeriv v U) z :=
  hU.fderiv_right_succ.clm_apply hv

private theorem contDiffAt_trialTrace_finite {U : ST → Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hU : ∀ v, ContDiffAt ℝ n (U v) z) :
    ContDiffAt ℝ n (fun w ↦ graphWaveTrace (fun v ↦ U v w)) z :=
  (hU (1, 0)).sub (ContDiffAt.sum fun i _ ↦ hU (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- The Cartesian directions use one derivative of the graph. -/
theorem contDiffAt_graphTrialVector_finite {δ : ℝ} {ψ : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (v : ST) : ContDiffAt ℝ n (graphTrialVector δ ψ v) z := by
  let w : Point → Space := fun s ↦ v.2 + v.1 • s.1.2
  let T : Point → ℝ := fun s ↦ Real.exp (-(s.1.1 + ψ s))
  have hT : ContDiffAt ℝ n T z :=
    ((contDiffAt_fst.fst.add (hψ.of_le le_self_add)).neg).exp
  have hw : ContDiffAt ℝ n w z :=
    contDiffAt_const.add (contDiffAt_fst.snd.const_smul v.1)
  have hd : ContDiffAt ℝ n (trialClockField δ 1 (fun _ : ST ↦ (1, 0))) z :=
    contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have hS : ContDiffAt ℝ n
      (fun s ↦ 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ s) z :=
    contDiffAt_const.add (contDiffAt_trialField_finite hd hψ)
  have hτ : ContDiffAt ℝ n (fun s ↦ (v.1 - fderiv ℝ ψ s ((0, w s), 0)) /
      (T s * (1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ s))) z :=
    (contDiffAt_const.sub (hψ.fderiv_right_succ.clm_apply
      ((contDiffAt_const.prodMk hw).prodMk contDiffAt_const))).div
      (hT.mul hS) (mul_ne_zero (Real.exp_ne_zero _) hs)
  exact (hτ.prodMk ((hT.inv (Real.exp_ne_zero _)).smul hw)).prodMk
    ((contDiffAt_const.mul hτ).mul contDiffAt_snd)

/-- The phase mass square has the same regularity as the Cartesian directions. -/
theorem contDiffAt_graphTrialMassSq_finite {δ : ℝ} {ψ : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hv : ∀ v, ContDiffAt ℝ n (graphTrialVector δ ψ v) z) :
    ContDiffAt ℝ n (graphTrialMassSq δ ψ) z :=
  contDiffAt_trialTrace_finite fun v ↦ ((hv v).fst.fst).pow 2

private theorem contDiffAt_graphTrialPhasePair_finite {δ : ℝ} {ψ U : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hv : ∀ v, ContDiffAt ℝ n (graphTrialVector δ ψ v) z)
    (hU : ContDiffAt ℝ (n + 1) U z) : ContDiffAt ℝ n (graphTrialPhasePair δ ψ U) z :=
  contDiffAt_trialTrace_finite fun v ↦ (hv v).fst.fst.mul (contDiffAt_trialField_finite (hv v) hU)

private theorem contDiffAt_graphTrialWave_finite {δ : ℝ} {ψ U : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hv : ∀ v, ContDiffAt ℝ (n + 1) (graphTrialVector δ ψ v) z)
    (hU : ContDiffAt ℝ (n + 1 + 1) U z) : ContDiffAt ℝ n (graphTrialWave δ ψ U) z :=
  contDiffAt_trialTrace_finite fun v ↦ contDiffAt_trialField_finite ((hv v).of_le le_self_add)
    (contDiffAt_trialField_finite (hv v) hU)

/-- The fixed-angle drift loses one derivative on the graph and on its input. -/
theorem contDiffAt_graphTrialLiftedDrift_finite {δ : ℝ} {ψ U : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) (hU : ContDiffAt ℝ (n + 1) U z) :
    ContDiffAt ℝ n (graphTrialLiftedDrift δ ψ U) z := by
  have hv := contDiffAt_graphTrialVector_finite hψ hs
  exact (contDiffAt_graphTrialPhasePair_finite hv hU).div
    (contDiffAt_graphTrialMassSq_finite hv) hm

/-- The normalized acoustic coefficient loses two derivatives on the graph. -/
theorem contDiffAt_graphTrialAcoustic_finite {α δ : ℝ} {ψ : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1 + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) :
    ContDiffAt ℝ n (graphTrialAcoustic α δ ψ) z := by
  have hv := contDiffAt_graphTrialVector_finite hψ hs
  have hmass := contDiffAt_graphTrialMassSq_finite hv
  have hwave := contDiffAt_graphTrialWave_finite hv (contDiffAt_fst.fst :
    ContDiffAt ℝ (n + 1 + 1) (fun w : Point ↦ w.1.1) z)
  have hpair := contDiffAt_graphTrialPhasePair_finite (fun v ↦ (hv v).of_le le_self_add)
    (hmass.log hm)
  exact ((hwave.add (contDiffAt_const.mul hpair)).div (hmass.of_le le_self_add) hm).add
    contDiffAt_const

/-- The regular amplitude loses one derivative on the graph. -/
theorem contDiffAt_graphTrialRegularAmplitude_finite {α δ : ℝ} {ψ : Point → ℝ}
    {z : Point} {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) :
    ContDiffAt ℝ n (graphTrialRegularAmplitude α δ ψ) z := by
  have hlog := (contDiffAt_graphTrialMassSq_finite
    (contDiffAt_graphTrialVector_finite hψ hs)).log hm
  exact (contDiffAt_const.mul ((hlog.div_const 2).add
    (contDiffAt_const.mul contDiffAt_fst.fst))).exp

/-- The amplitude-conjugated wave loses three graph and two input derivatives. -/
theorem contDiffAt_graphTrialSlowWave_finite {α δ : ℝ} {ψ U : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1 + 1 + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) (hU : ContDiffAt ℝ (n + 1 + 1) U z) :
    ContDiffAt ℝ n (graphTrialSlowWave α δ ψ U) z := by
  have hv := contDiffAt_graphTrialVector_finite (hψ.of_le le_self_add) hs
  have hmass := contDiffAt_graphTrialMassSq_finite hv
  have hamp := contDiffAt_graphTrialRegularAmplitude_finite (α := α) hψ hs hm
  exact (contDiffAt_graphTrialWave_finite hv (hamp.mul hU)).div
    ((hmass.of_le le_self_add).mul (hamp.of_le (le_self_add.trans le_self_add)))
    (mul_ne_zero hm (Real.exp_ne_zero _))

private theorem trialTaylorCoeff_residual_sum {a v vθ D B L : ℝ → ℝ} {n : ℕ} (p : ℕ)
    (ha : ContDiffAt ℝ n a 0) (hv : ContDiffAt ℝ n v 0) (hvθ : ContDiffAt ℝ n vθ 0)
    (hD : ContDiffAt ℝ n D 0) (hB : ContDiffAt ℝ n B 0) (hL : ContDiffAt ℝ n L 0) :
    trialTaylorCoeff
      (fun H ↦ a H + v H ^ p + H * (2 * D H + B H * vθ H) + H * (H * L H)) n =
        trialTaylorCoeff a n + cauchyPowCoeff (trialTaylorCoeff v) p n +
        layerShift (fun m ↦ 2 * trialTaylorCoeff D m +
          layerCauchyCoeff (trialTaylorCoeff B) (trialTaylorCoeff vθ) m) n +
        layerShift (layerShift (trialTaylorCoeff L)) n := by
  have hId : ContDiffAt ℝ n (fun H : ℝ ↦ H) 0 := contDiffAt_id
  have htwice : ContDiffAt ℝ n (fun H ↦ 2 * D H) 0 := contDiffAt_const.mul hD
  have hmix := htwice.add (hB.mul hvθ)
  rw [trialTaylorCoeff_add_finite ((ha.add (hv.pow p)).add (hId.mul hmix))
      (hId.mul (hId.mul hL)),
    trialTaylorCoeff_add_finite (ha.add (hv.pow p)) (hId.mul hmix),
    trialTaylorCoeff_add_finite ha (hv.pow p), trialTaylorCoeff_pow_of_contDiffAt hv,
    trialTaylorCoeff_scale_of_contDiffAt hmix, trialTaylorCoeff_scale_twice_finite hL]
  congr 2
  apply layerShift_congr_finite
  intro m hm
  have hmn : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
  rw [trialTaylorCoeff_add_finite (htwice.of_le hmn) ((hB.mul hvθ).of_le hmn),
    trialTaylorCoeff_const_mul_finite, trialTaylorCoeff_mul (hB.of_le hmn) (hvθ.of_le hmn)]

/-- The degree-`n` residual coefficient requires only finite differentiability.
At fixed angle the graph needs `n + 3` derivatives, the profile `n + 2`,
and its first angle derivative `n + 1`. -/
theorem trialTaylorCoeff_graphTrialResidual_finite (p : ℕ) (δ : ℝ)
    (ψ : Point → ℝ) (V : ℝ → Point → ℝ) (θ : ℝ) (z : ST) (n : ℕ)
    (hψ : ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) ψ (z, 0))
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, 0) ≠ 0)
    (hm : 0 < graphTrialMassSq δ ψ (z, 0))
    (hV : ContDiffAt ℝ (n + 1 + 1 : ℕ∞ω) (V θ) (z, 0))
    (hVθ : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun w ↦ deriv (fun η ↦ V η w) θ) (z, 0))
    (hVθθ : ContDiffAt ℝ n
      (fun H ↦ deriv (fun η ↦ deriv (fun ξ ↦ V ξ (z, H)) η) θ) 0) :
    let α := 2 / ((p : ℝ) - 1)
    let Vθ := fun w ↦ deriv (fun η ↦ V η w) θ
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ ψ V θ (z, H)) n =
      trialTaylorCoeff (fun H ↦ deriv (fun η ↦ deriv (fun ξ ↦ V ξ (z, H)) η) θ) n +
      cauchyPowCoeff (trialTaylorCoeff (fun H ↦ V θ (z, H))) p n +
      layerShift (fun m ↦
        2 * trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ ψ Vθ (z, H)) m +
        layerCauchyCoeff (trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ ψ (z, H)))
          (trialTaylorCoeff (fun H ↦ Vθ (z, H))) m) n +
      layerShift (layerShift (trialTaylorCoeff
        (fun H ↦ graphTrialSlowWave α δ ψ (V θ) (z, H)))) n := by
  have hslice : ContDiffAt ℝ n (fun H : ℝ ↦ (z, H)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  exact trialTaylorCoeff_residual_sum p hVθθ
    ((hV.of_le (le_self_add.trans le_self_add)).comp 0 hslice)
    ((hVθ.of_le le_self_add).comp 0 hslice)
    ((contDiffAt_graphTrialLiftedDrift_finite
      (hψ.of_le (le_self_add.trans le_self_add)) hs hm.ne' hVθ).comp 0 hslice)
    ((contDiffAt_graphTrialAcoustic_finite (hψ.of_le le_self_add) hs hm.ne').comp 0 hslice)
    ((contDiffAt_graphTrialSlowWave_finite hψ hs hm.ne' hV).comp 0 hslice)

private theorem contDiffAt_graphTrialCoordinates_finite
    {δ : ℝ} {ψ : Point → ℝ} {z : Point} {v : ST} {n : ℕ∞ω}
    (hv : ContDiffAt ℝ n (graphTrialVector δ ψ v) z) (i : Fin 4) :
    ContDiffAt ℝ n (fun w ↦ boxCoordinates (graphTrialVector δ ψ v w).1 i) z :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    boxCoordinates.toContinuousLinearMap).contDiff.contDiffAt.comp z hv.fst)

/-- Extracting a normalized drift coefficient loses one graph derivative. -/
theorem contDiffAt_graphTrialLiftedDriftCoeff_finite {δ : ℝ} {ψ : Point → ℝ} {z : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ n (graphTrialLiftedDriftCoeff δ ψ i) z := by
  have hv := contDiffAt_graphTrialVector_finite hψ hs
  exact (contDiffAt_trialTrace_finite fun v ↦ (hv v).fst.fst.mul
    (contDiffAt_graphTrialCoordinates_finite (hv v) i)).div
    (contDiffAt_graphTrialMassSq_finite hv) hm

/-- The normalized composition coefficient is the ordered partition sum
of the finite jets of the outer map and the path. -/
theorem trialTaylorCoeff_comp_of_contDiffAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → ℝ} {F : ℝ → E} {n : ℕ}
    (hB : ContDiffAt ℝ n B (F 0)) (hF : ContDiffAt ℝ n F 0) :
    trialTaylorCoeff (B ∘ F) n =
      (∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length B (F 0)
        (fun i ↦ iteratedDeriv (c.partSize i) F 0)) / (n.factorial : ℝ) := by
  rw [trialTaylorCoeff, iteratedDeriv_vcomp_eq_sum_orderedFinpartition hB hF le_rfl]

/-- Adding the scale factor to a composition moves the first differing jet
from degree `m` to degree `m + 1`. All smoothness hypotheses are finite. -/
theorem trialTaylorCoeff_acoustic_comp_sub_of_agree_lt_finite {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → ℝ} {F G : ℝ → E} {m : ℕ}
    (hm : 0 < m) (hB : ContDiffAt ℝ (m + 1 : ℕ) B (F 0))
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F 0) (hG : ContDiffAt ℝ (m + 1 : ℕ) G 0)
    (h : ∀ j < m, iteratedDeriv j F 0 = iteratedDeriv j G 0)
    (P : ℝ → ℝ) (θ : ℝ) :
    trialTaylorCoeff (fun H ↦ H * (deriv P θ * B (F H))) (m + 1) -
      trialTaylorCoeff (fun H ↦ H * (deriv P θ * B (G H))) (m + 1) =
      deriv P θ * fderiv ℝ B (F 0) (((m.factorial : ℝ)⁻¹) •
        (iteratedDeriv m F 0 - iteratedDeriv m G 0)) := by
  have h₀ : F 0 = G 0 := by simpa only [iteratedDeriv_zero] using h 0 hm
  have hBG : ContDiffAt ℝ (m + 1 : ℕ) B (G 0) := h₀ ▸ hB
  have hPF : ContDiffAt ℝ (m + 1 : ℕ) (fun H ↦ deriv P θ * B (F H)) 0 :=
    contDiffAt_const.mul (hB.comp 0 hF)
  have hPG : ContDiffAt ℝ (m + 1 : ℕ) (fun H ↦ deriv P θ * B (G H)) 0 :=
    contDiffAt_const.mul (hBG.comp 0 hG)
  rw [trialTaylorCoeff_scale_of_contDiffAt hPF, trialTaylorCoeff_scale_of_contDiffAt hPG]
  change trialTaylorCoeff (fun H ↦ deriv P θ * (B ∘ F) H) m -
    trialTaylorCoeff (fun H ↦ deriv P θ * (B ∘ G) H) m = _
  have hle : (m : ℕ∞ω) ≤ (↑(m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
  rw [trialTaylorCoeff_const_mul_finite, trialTaylorCoeff_const_mul_finite, ← mul_sub,
    trialTaylorCoeff_comp_sub_of_agree_lt hm (hB.of_le hle) (hF.of_le hle) (hG.of_le hle) h]

private theorem trialField_mul_finite {v : Point → Point} {F G : Point → ℝ} {z : Point}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    acousticFieldDeriv v (fun q ↦ F q * G q) z =
      F z * acousticFieldDeriv v G z + G z * acousticFieldDeriv v F z := by
  change (fderiv ℝ (F * G) z) (v z) = _
  rw [(hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
  rfl

private theorem trialField_sum_finite {ι : Type*} {S : Finset ι} {v : Point → Point}
    {F : ι → Point → ℝ} {z : Point} (h : ∀ i ∈ S, DifferentiableAt ℝ (F i) z) :
    acousticFieldDeriv v (fun q ↦ ∑ i ∈ S, F i q) z =
      ∑ i ∈ S, acousticFieldDeriv v (F i) z := by
  simp only [acousticFieldDeriv, fderiv_fun_sum h, _root_.sum_apply]

private theorem trialField_second_mul_finite {v : Point → Point} {F G : Point → ℝ} {z : Point}
    (hv : ContDiffAt ℝ 1 v z) (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) :
    acousticFieldDeriv v (acousticFieldDeriv v (fun q ↦ F q * G q)) z =
      F z * acousticFieldDeriv v (acousticFieldDeriv v G) z +
      2 * acousticFieldDeriv v F z * acousticFieldDeriv v G z +
      G z * acousticFieldDeriv v (acousticFieldDeriv v F) z := by
  have hdF := (hF.of_le (by simp) : ContDiffAt ℝ 1 F z).eventually (by simp)
  have hdG := (hG.of_le (by simp) : ContDiffAt ℝ 1 G z).eventually (by simp)
  have he : acousticFieldDeriv v (fun q ↦ F q * G q) =ᶠ[𝓝 z]
      (fun q ↦ F q * acousticFieldDeriv v G q + G q * acousticFieldDeriv v F q) :=
    (hdF.and hdG).mono fun _ h ↦ trialField_mul_finite (h.1.differentiableAt (by simp))
      (h.2.differentiableAt (by simp))
  have hF₁ := hF.differentiableAt (by simp)
  have hG₁ := hG.differentiableAt (by simp)
  have hF₂ := (contDiffAt_trialField_finite hv hF).differentiableAt (by simp)
  have hG₂ := (contDiffAt_trialField_finite hv hG).differentiableAt (by simp)
  calc
    _ = acousticFieldDeriv v
        (fun q ↦ F q * acousticFieldDeriv v G q + G q * acousticFieldDeriv v F q) z :=
      DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
    _ = _ := by
      rw [show acousticFieldDeriv v
          (fun q ↦ F q * acousticFieldDeriv v G q + G q * acousticFieldDeriv v F q) z =
          acousticFieldDeriv v (fun q ↦ F q * acousticFieldDeriv v G q) z +
          acousticFieldDeriv v (fun q ↦ G q * acousticFieldDeriv v F q) z from
        DFunLike.congr_fun (fderiv_fun_add (hF₁.mul hG₂) (hG₁.mul hF₂)) _,
        trialField_mul_finite hF₁ hG₂, trialField_mul_finite hG₁ hF₂]
      ring

/-- The Cartesian jet of the amplitude-weighted profile uses derivatives of
the profile through order two, with the graph derivatives contained in the
Cartesian direction and the amplitude. -/
theorem graphTrialCartesian_second_mul_finite (δ : ℝ) {ψ A U : Point → ℝ} (v : ST)
    {z : Point} (hv : ContDiffAt ℝ 1 (graphTrialVector δ ψ v) z)
    (hA : ContDiffAt ℝ 2 A z) (hU : ContDiffAt ℝ 2 U z) :
    let X := graphTrialVector δ ψ v
    let b := fun i q ↦ boxCoordinates (X q).1 i
    let d := graphTrialBasis δ
    acousticFieldDeriv X (acousticFieldDeriv X (fun q ↦ A q * U q)) z =
      (∑ i : Fin 4, ∑ j : Fin 4, A z * b i z * b j z *
        acousticFieldDeriv (d j) (acousticFieldDeriv (d i) U) z) +
      (∑ i : Fin 4, (A z * acousticFieldDeriv X (b i) z +
        2 * acousticFieldDeriv X A z * b i z) * acousticFieldDeriv (d i) U z) +
      acousticFieldDeriv X (acousticFieldDeriv X A) z * U z := by
  dsimp only
  let X := graphTrialVector δ ψ v
  let b : Fin 4 → Point → ℝ := fun i q ↦ boxCoordinates (X q).1 i
  let d := graphTrialBasis δ
  have hb (i : Fin 4) : ContDiffAt ℝ 1 (b i) z :=
    contDiffAt_graphTrialCoordinates_finite hv i
  have hd (i : Fin 4) : ContDiffAt ℝ 1 (d i) z :=
    contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have hu (i : Fin 4) := contDiffAt_trialField_finite (hd i) hU
  have hsecond : acousticFieldDeriv X (acousticFieldDeriv X U) z =
      ∑ i : Fin 4, (b i z * (∑ j : Fin 4, b j z *
        acousticFieldDeriv (d j) (acousticFieldDeriv (d i) U) z) +
          acousticFieldDeriv (d i) U z * acousticFieldDeriv X (b i) z) := by
    have he : acousticFieldDeriv X U =
        fun q ↦ ∑ i : Fin 4, b i q * acousticFieldDeriv (d i) U q :=
      funext fun q ↦ acousticFieldDeriv_graphTrialVector δ ψ U v q
    rw [he, trialField_sum_finite (F := fun i q ↦ b i q * acousticFieldDeriv (d i) U q) (fun i _ ↦
      (hb i).differentiableAt_one.mul (hu i).differentiableAt_one)]
    apply sum_congr rfl
    intro i _
    rw [trialField_mul_finite (hb i).differentiableAt_one (hu i).differentiableAt_one]
    exact congrArg (fun t ↦ b i z * t + acousticFieldDeriv (d i) U z *
      acousticFieldDeriv X (b i) z)
      (acousticFieldDeriv_graphTrialVector δ ψ (acousticFieldDeriv (d i) U) v z)
  change acousticFieldDeriv X (acousticFieldDeriv X (fun q ↦ A q * U q)) z = _
  rw [trialField_second_mul_finite hv hA hU, hsecond, acousticFieldDeriv_graphTrialVector δ ψ U v z]
  change A z * (∑ i : Fin 4, (b i z * (∑ j : Fin 4, b j z *
      acousticFieldDeriv (d j) (acousticFieldDeriv (d i) U) z) +
        acousticFieldDeriv (d i) U z * acousticFieldDeriv X (b i) z)) +
    2 * acousticFieldDeriv X A z * (∑ i : Fin 4, b i z * acousticFieldDeriv (d i) U z) +
    U z * acousticFieldDeriv X (acousticFieldDeriv X A) z = _
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, add_mul]
  have hmain : (∑ i : Fin 4, ∑ j : Fin 4, A z * (b i z * (b j z *
      acousticFieldDeriv (d j) (acousticFieldDeriv (d i) U) z))) =
    ∑ i : Fin 4, ∑ j : Fin 4, A z * b i z * b j z *
      acousticFieldDeriv (d j) (acousticFieldDeriv (d i) U) z := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hfirst : (∑ i : Fin 4, A z * (acousticFieldDeriv (d i) U z *
      acousticFieldDeriv X (b i) z)) =
    ∑ i : Fin 4, A z * acousticFieldDeriv X (b i) z * acousticFieldDeriv (d i) U z := by
    apply sum_congr rfl
    intro i _
    ring
  have hcross : (∑ i : Fin 4, 2 * acousticFieldDeriv X A z *
      (b i z * acousticFieldDeriv (d i) U z)) =
    ∑ i : Fin 4, 2 * acousticFieldDeriv X A z * b i z * acousticFieldDeriv (d i) U z := by
    apply sum_congr rfl
    intro i _
    ring
  rw [hmain, hfirst, hcross]
  simp only [X, b, d, mul_comm (U z), add_assoc]

private theorem trialTrace_sum_finite {ι : Type*} (S : Finset ι) (f : ι → ST → ℝ) :
    graphWaveTrace (fun v ↦ ∑ i ∈ S, f i v) = ∑ i ∈ S, graphWaveTrace (f i) := by
  rw [show (fun v ↦ ∑ i ∈ S, f i v) = ∑ i ∈ S, f i by
    funext v
    rw [Finset.sum_apply], map_sum]

private theorem trialTrace_mul_finite (f : ST → ℝ) (c : ℝ) :
    graphWaveTrace (fun v ↦ f v * c) = graphWaveTrace f * c := by
  simp_rw [mul_comm _ c]
  exact map_smul graphWaveTrace c f

/-- The normalized slow wave is the ordered graph-jet operator evaluated
on the lifted basis. All scale dependence in differentiating its input
is carried by that basis. -/
theorem graphTrialSlowWave_eq_eval_finite (α δ : ℝ) {ψ U : Point → ℝ} {z : Point}
    (hψ : ContDiffAt ℝ 3 ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : 0 < graphTrialMassSq δ ψ z) (hU : ContDiffAt ℝ 2 U z) :
    graphTrialSlowWave α δ ψ U z =
      (graphTrialSlowWaveCoeffs α δ ψ).eval (graphTrialBasis δ) U z := by
  let A := graphTrialRegularAmplitude α δ ψ
  let X := graphTrialVector δ ψ
  let b := fun v i z ↦ boxCoordinates (X v z).1 i
  let d := graphTrialBasis δ
  let den := graphTrialMassSq δ ψ z * A z
  have hle : (1 : ℕ∞ω) + 1 ≤ 3 := by
    change (↑(2 : ℕ) : ℕ∞ω) ≤ ↑(3 : ℕ)
    exact_mod_cast (show (2 : ℕ) ≤ 3 by omega)
  have hX (v : ST) : ContDiffAt ℝ 1 (X v) z :=
    contDiffAt_graphTrialVector_finite (hψ.of_le hle) hs v
  have hA : ContDiffAt ℝ 2 A z := contDiffAt_graphTrialRegularAmplitude_finite hψ hs hm.ne'
  have he : (fun v ↦ acousticFieldDeriv (X v)
        (acousticFieldDeriv (X v) (fun q ↦ A q * U q)) z) =
      fun v ↦ (∑ j : Fin 4, ∑ i : Fin 4, A z * b v j z * b v i z *
        acousticFieldDeriv (d i) (acousticFieldDeriv (d j) U) z) +
      (∑ i : Fin 4, (A z * acousticFieldDeriv (X v) (b v i) z +
        2 * acousticFieldDeriv (X v) A z * b v i z) * acousticFieldDeriv (d i) U z) +
      acousticFieldDeriv (X v) (acousticFieldDeriv (X v) A) z * U z :=
    funext fun v ↦ graphTrialCartesian_second_mul_finite δ v (hX v) hA hU
  change graphWaveTrace (fun v ↦ acousticFieldDeriv (X v)
    (acousticFieldDeriv (X v) (fun q ↦ A q * U q)) z) / den = _
  rw [he]
  have htraceAdd (f g : ST → ℝ) :
      graphWaveTrace (fun v ↦ f v + g v) = graphWaveTrace f + graphWaveTrace g :=
    map_add graphWaveTrace f g
  simp only [htraceAdd, trialTrace_sum_finite, trialTrace_mul_finite, add_div, sum_div]
  unfold AcousticVariationCoefficients.eval graphTrialSlowWaveCoeffs
  dsimp only
  have hswap (f : Fin 4 → Fin 4 → ℝ) : (∑ j, ∑ i, f i j) = ∑ i, ∑ j, f i j :=
    Finset.sum_comm
  rw [hswap]
  simp only [mul_div_right_comm, A, b, d, X, den, graphTrialWave, htraceAdd]

/-- The principal slow-wave coefficient loses one graph derivative. -/
theorem contDiffAt_graphTrialSlowWaveCoeffs_principal_finite
    {α δ : ℝ} {ψ : Point → ℝ} {z : Point} {n : ℕ∞ω}
    (hψ : ContDiffAt ℝ (n + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun w ↦ (graphTrialSlowWaveCoeffs α δ ψ).principal w i j) z := by
  have hv := contDiffAt_graphTrialVector_finite hψ hs
  have hA := contDiffAt_graphTrialRegularAmplitude_finite (α := α) hψ hs hm
  exact (contDiffAt_trialTrace_finite fun v ↦
    (hA.mul (contDiffAt_graphTrialCoordinates_finite (hv v) j)).mul
      (contDiffAt_graphTrialCoordinates_finite (hv v) i)).div
    ((contDiffAt_graphTrialMassSq_finite hv).mul hA)
    (mul_ne_zero hm (Real.exp_ne_zero _))

/-- The first-order slow-wave coefficient loses two graph derivatives. -/
theorem contDiffAt_graphTrialSlowWaveCoeffs_first_finite
    {α δ : ℝ} {ψ : Point → ℝ} {z : Point} {n : ℕ∞ω}
    (hψ : ContDiffAt ℝ (n + 1 + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ n (fun w ↦ (graphTrialSlowWaveCoeffs α δ ψ).first w i) z := by
  have hv := contDiffAt_graphTrialVector_finite hψ hs
  have hA := contDiffAt_graphTrialRegularAmplitude_finite (α := α) hψ hs hm
  have hA₀ := hA.of_le (show n ≤ n + 1 from le_self_add)
  have hvec (v : ST) := (hv v).of_le (show n ≤ n + 1 from le_self_add)
  exact (contDiffAt_trialTrace_finite fun v ↦
    (hA₀.mul (contDiffAt_trialField_finite (hvec v)
      (contDiffAt_graphTrialCoordinates_finite (hv v) i))).add
      ((contDiffAt_const.mul (contDiffAt_trialField_finite (hvec v) hA)).mul
        (contDiffAt_graphTrialCoordinates_finite (hvec v) i))).div
    ((contDiffAt_graphTrialMassSq_finite hvec).mul hA₀)
    (mul_ne_zero hm (Real.exp_ne_zero _))

/-- The zeroth-order slow-wave coefficient loses three graph derivatives. -/
theorem contDiffAt_graphTrialSlowWaveCoeffs_zeroth_finite
    {α δ : ℝ} {ψ : Point → ℝ} {z : Point} {n : ℕ∞ω}
    (hψ : ContDiffAt ℝ (n + 1 + 1 + 1) ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : graphTrialMassSq δ ψ z ≠ 0) :
    ContDiffAt ℝ n (graphTrialSlowWaveCoeffs α δ ψ).zeroth z := by
  have hv := contDiffAt_graphTrialVector_finite (hψ.of_le le_self_add) hs
  have hA := contDiffAt_graphTrialRegularAmplitude_finite (α := α) hψ hs hm
  exact (contDiffAt_graphTrialWave_finite hv hA).div
    (((contDiffAt_graphTrialMassSq_finite hv).of_le le_self_add).mul
      (hA.of_le (le_self_add.trans le_self_add)))
    (mul_ne_zero hm (Real.exp_ne_zero _))

/-- Assembling the independent-scale polynomial preserves the finite
differentiability of its coefficients. -/
theorem contDiffAt_trialPolynomial_finite {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (u : ℕ → E → ℝ)
    {z : E × ℝ} {n : ℕ∞ω} (hu : ∀ m ≤ N, ContDiffAt ℝ n (u m) z.1) :
    ContDiffAt ℝ n (fun w : E × ℝ ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) z :=
  ContDiffAt.sum fun m hm ↦ (contDiffAt_snd.pow m).mul
    ((hu m (Nat.lt_succ_iff.mp (mem_range.mp hm))).comp z contDiffAt_fst)

/-- The lifted graph wave restricts to the existing Cartesian graph wave
along the exponential clock with two derivatives of the graph and the input. -/
theorem graphTrialWave_clockRestriction_finite {h δ : ℝ} {ψ U : Point → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ 2 ψ (graphTrialClockRestriction h δ z))
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ
      (graphTrialClockRestriction h δ z) ≠ 0)
    (hU : ContDiffAt ℝ 2 U (graphTrialClockRestriction h δ z)) :
    graphTrialWave δ ψ U (graphTrialClockRestriction h δ z) =
      graphWaveOperator (ψ ∘ graphTrialClockRestriction h δ)
        (U ∘ graphTrialClockRestriction h δ) z := by
  let c := graphTrialClockRestriction h δ
  let ψc := ψ ∘ c
  let Uc := U ∘ c
  have hscale : Continuous (fun q : ST ↦ h * Real.exp (-δ * q.1)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have hc : ContinuousAt c z :=
    (continuous_id.prodMk hscale).continuousAt
  have hψnear := (hψ.of_le (by simp) : ContDiffAt ℝ 1 ψ (c z)).eventually (by simp)
  have hUnear := (hU.of_le (by simp) : ContDiffAt ℝ 1 U (c z)).eventually (by simp)
  have hv (v : ST) :
      acousticFieldDeriv (graphTrialVector δ ψ v)
        (acousticFieldDeriv (graphTrialVector δ ψ v) U) (c z) =
        graphPhysicalDerivative ψc v (graphPhysicalDerivative ψc v Uc) z := by
    have he : (acousticFieldDeriv (graphTrialVector δ ψ v) U) ∘ c =ᶠ[𝓝 z]
        graphPhysicalDerivative ψc v Uc :=
      (hc.eventually (hψnear.and hUnear)).mono fun _ hq ↦
        acousticFieldDeriv_graphTrialVector_clockRestriction
          (hq.1.differentiableAt (by simp)) (hq.2.differentiableAt (by simp)) v
    rw [acousticFieldDeriv_graphTrialVector_clockRestriction (hψ.differentiableAt (by simp))
      ((contDiffAt_trialField_finite (n := 1)
        (contDiffAt_graphTrialVector_finite hψ hs v) hU).differentiableAt_one) v]
    exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
  change graphWaveTrace (fun v ↦ acousticFieldDeriv (graphTrialVector δ ψ v)
      (acousticFieldDeriv (graphTrialVector δ ψ v) U) (c z)) =
    graphWaveTrace (fun v ↦ graphPhysicalDerivative ψc v (graphPhysicalDerivative ψc v Uc) z)
  exact congrArg graphWaveTrace (funext hv)

end NLW
