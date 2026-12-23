module

public import NLW.Acoustic.GraphWaveJets
public import NLW.Acoustic.GraphProfileBounds
public import NLW.Acoustic.ShiftedAcoustic
public import NLW.Scalar.TrialCoefficients
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import NLW.Acoustic.GraphPrincipal
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Taylor coefficients in the independent fast scale

The graph and profile are differentiated at fixed oscillator angle. The
derivative along the clock is lifted to the independent scale variable
before taking Taylor coefficients at zero.
-/

public section

open Finset Filter
open scoped ContDiff Topology

namespace NLW

/-- The normalized Taylor coefficient in the independent variable `H`. -/
@[expose] noncomputable def trialTaylorCoeff (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n F 0 / (n.factorial : ℝ)

/-- Taylor coefficients of a product are given by the Cauchy product. -/
theorem trialTaylorCoeff_mul {F G : ℝ → ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) (hG : ContDiffAt ℝ n G 0) :
    trialTaylorCoeff (fun H ↦ F H * G H) n =
      layerCauchyCoeff (trialTaylorCoeff F) (trialTaylorCoeff G) n := by
  rw [trialTaylorCoeff, iteratedDeriv_fun_mul hF hG, layerCauchyCoeff, sum_div]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  unfold trialTaylorCoeff
  field_simp [Nat.factorial_ne_zero]

/-- A monomial has one nonzero normalized Taylor coefficient. -/
theorem trialTaylorCoeff_monomial (c : ℝ) (m n : ℕ) :
    trialTaylorCoeff (fun H ↦ H ^ m * c) n = if n = m then c else 0 := by
  rw [trialTaylorCoeff, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  split
  · rename_i h
    subst n
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · rw [Nat.cast_zero, zero_mul, zero_div]

/-- A finite polynomial path has the prescribed coefficients up through its cutoff. -/
theorem trialTaylorCoeff_polynomial (N n : ℕ) (u : ℕ → ℝ) (hn : n ≤ N) :
    trialTaylorCoeff (fun H ↦ ∑ m ∈ range (N + 1), H ^ m * u m) n = u n := by
  rw [trialTaylorCoeff, iteratedDeriv_fun_sum (fun m _ ↦ by fun_prop), sum_div]
  change (∑ m ∈ range (N + 1), trialTaylorCoeff (fun H ↦ H ^ m * u m) n) = u n
  simp only [trialTaylorCoeff_monomial]
  rw [sum_eq_single n]
  · rw [ite_eq_left rfl]
  · intro m _ hm
    rw [ite_eq_right (Ne.symm hm)]
  · exact fun h ↦ (h (mem_range.mpr (Nat.lt_succ_of_le hn))).elim

/-- Multiplication by the fast scale shifts the Taylor coefficient series. -/
theorem trialTaylorCoeff_scale {F : ℝ → ℝ} (hF : ContDiffAt ℝ ∞ F 0) (n : ℕ) :
    trialTaylorCoeff (fun H ↦ H * F H) n = layerShift (trialTaylorCoeff F) n := by
  have hX (k : ℕ) : trialTaylorCoeff id k = if k = 1 then 1 else 0 := by
    change trialTaylorCoeff (fun H ↦ H) k = _
    simpa only [pow_one, mul_one, id_eq] using trialTaylorCoeff_monomial 1 1 k
  rw [show (fun H ↦ H * F H) = (fun H ↦ id H * F H) from rfl,
    trialTaylorCoeff_mul contDiffAt_id (hF.of_le (by simp)), layerCauchyCoeff]
  simp only [hX]
  cases n with
  | zero => simp [layerShift]
  | succ n =>
    rw [sum_eq_single 1]
    · simp [layerShift]
    · intro b _ hb
      simp only [ite_eq_right hb, zero_mul]
    · exact fun hn ↦ (hn (mem_range.mpr (by omega))).elim

/-- Taylor coefficients commute with taking a natural power via the Cauchy powers. -/
theorem trialTaylorCoeff_pow {F : ℝ → ℝ} (hF : ContDiffAt ℝ ∞ F 0) (p n : ℕ) :
    trialTaylorCoeff (fun H ↦ F H ^ p) n = cauchyPowCoeff (trialTaylorCoeff F) p n := by
  induction p generalizing n with
  | zero =>
    simpa only [pow_zero, one_mul, cauchyPowCoeff_zero] using
      trialTaylorCoeff_monomial 1 0 n
  | succ p ih =>
    simp only [pow_succ']
    rw [trialTaylorCoeff_mul (hF.of_le (by simp)) ((hF.pow p).of_le (by simp)),
      cauchyPowCoeff_succ, layerCauchyCoeff]
    simp only [ih]

section Clock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A slow field on the product with the independent fast scale.
The rate `r` is the derivative of the slow clock in this field. -/
@[expose] noncomputable def trialClockField (δ r : ℝ) (v : E → E) (z : E × ℝ) :
    E × ℝ :=
  (v z.1, -δ * r * z.2)

/-- The lifted slow differentiation of a monomial replaces its slow field
derivative by the corresponding degree shift. -/
theorem acousticFieldDeriv_trialClockField_monomial (δ r : ℝ) (v : E → E)
    (m : ℕ) {f : E → ℝ} {z : E × ℝ} (hf : DifferentiableAt ℝ f z.1) :
    acousticFieldDeriv (trialClockField δ r v) (fun w ↦ w.2 ^ m * f w.1) z =
      z.2 ^ m * (acousticFieldDeriv v f z.1 - (m : ℝ) * δ * r * f z.1) := by
  have hz₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hz₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have h := ((hasDerivAt_pow m z.2).comp_hasFDerivAt z hz₂).mul
    (hf.hasFDerivAt.comp z hz₁)
  change (fderiv ℝ (((fun x : ℝ ↦ x ^ m) ∘ Prod.snd) * (f ∘ Prod.fst)) z)
    (trialClockField δ r v z) = _
  rw [h.fderiv]
  change z.2 ^ m * fderiv ℝ f z.1 (v z.1) +
    f z.1 * (((m : ℝ) * z.2 ^ (m - 1)) * (-δ * r * z.2)) = _
  rw [acousticFieldDeriv]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one, pow_succ z.2 m]
    ring

/-- Slow differentiation of a finite path is obtained by differentiating
each coefficient with its own degree shift. -/
theorem acousticFieldDeriv_trialClockField_polynomial (δ r : ℝ) (v : E → E)
    (N : ℕ) (f : ℕ → E → ℝ) (z : E × ℝ)
    (hf : ∀ m ≤ N, DifferentiableAt ℝ (f m) z.1) :
    acousticFieldDeriv (trialClockField δ r v)
        (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * f m w.1) z =
      ∑ m ∈ range (N + 1), z.2 ^ m *
        (acousticFieldDeriv v (f m) z.1 - (m : ℝ) * δ * r * f m z.1) := by
  have hd (m : ℕ) (hm : m ∈ range (N + 1)) :
      DifferentiableAt ℝ (fun w : E × ℝ ↦ w.2 ^ m * f m w.1) z :=
    (differentiableAt_snd.pow m).mul ((hf m (Nat.lt_succ_iff.mp (mem_range.mp hm))).comp z
      differentiableAt_fst)
  rw [acousticFieldDeriv, fderiv_fun_sum hd, _root_.sum_apply]
  apply sum_congr rfl
  intro m hm
  exact acousticFieldDeriv_trialClockField_monomial δ r v m
    (hf m (Nat.lt_succ_iff.mp (mem_range.mp hm)))

/-- Repeating slow differentiation of a monomial shifts both ordered derivatives. -/
theorem acousticFieldDeriv_trialClockField_second_monomial
    (δ r s : ℝ) (v w : E → E) (m : ℕ) {f : E → ℝ} {z : E × ℝ}
    (hf : ContDiffAt ℝ 2 f z.1) (hw : DifferentiableAt ℝ w z.1) :
    acousticFieldDeriv (trialClockField δ r v)
      (acousticFieldDeriv (trialClockField δ s w) (fun q ↦ q.2 ^ m * f q.1)) z =
      z.2 ^ m * (acousticFieldDeriv v
        (fun q ↦ acousticFieldDeriv w f q - (m : ℝ) * δ * s * f q) z.1 -
        (m : ℝ) * δ * r * (acousticFieldDeriv w f z.1 - (m : ℝ) * δ * s * f z.1)) := by
  let g : E → ℝ := fun q ↦ acousticFieldDeriv w f q - (m : ℝ) * δ * s * f q
  have hnear : ∀ᶠ q in 𝓝 z, DifferentiableAt ℝ f q.1 :=
    (continuous_fst.continuousAt.eventually (hf.eventually (by simp))).mono
      (fun _ h ↦ h.differentiableAt (by simp))
  have he : acousticFieldDeriv (trialClockField δ s w) (fun q ↦ q.2 ^ m * f q.1)
      =ᶠ[𝓝 z] fun q ↦ q.2 ^ m * g q.1 :=
    hnear.mono fun _ h ↦ acousticFieldDeriv_trialClockField_monomial δ s w m h
  have hfd := hf.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g z.1 :=
    ((hf.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply hw).sub
      (hfd.const_mul ((m : ℝ) * δ * s))
  calc
    _ = acousticFieldDeriv (trialClockField δ r v) (fun q ↦ q.2 ^ m * g q.1) z :=
      DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
    _ = _ := acousticFieldDeriv_trialClockField_monomial δ r v m hg

end Clock


section Graph

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- The physical Cartesian direction lifted to the graph with independent scale. Its last component
implements `∂_τ - δ H ∂_H` at fixed oscillator angle. -/
@[expose] noncomputable def graphTrialVector (δ : ℝ) (ψ : Point → ℝ)
    (v : ST) (z : Point) : Point :=
  let w := v.2 + v.1 • z.1.2
  let T := Real.exp (-(z.1.1 + ψ z))
  let τ := (v.1 - fderiv ℝ ψ z ((0, w), 0)) /
    (T * (1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z))
  ((τ, T⁻¹ • w), -δ * τ * z.2)

/-- The Cartesian wave trace with slow differentiation at fixed angle. -/
@[expose] noncomputable def graphTrialWave (δ : ℝ) (ψ U : Point → ℝ) (z : Point) : ℝ :=
  graphWaveTrace (fun v ↦ acousticFieldDeriv (graphTrialVector δ ψ v)
    (acousticFieldDeriv (graphTrialVector δ ψ v) U) z)

/-- The graph-coordinate Lorentzian pairing with the phase-time coordinate. -/
@[expose] noncomputable def graphTrialPhasePair (δ : ℝ) (ψ U : Point → ℝ)
    (z : Point) : ℝ :=
  graphWaveTrace (fun v ↦ (graphTrialVector δ ψ v z).1.1 *
    acousticFieldDeriv (graphTrialVector δ ψ v) U z)

/-- The Lorentzian square of the phase-time gradient. -/
@[expose] noncomputable def graphTrialMassSq (δ : ℝ) (ψ : Point → ℝ) (z : Point) : ℝ :=
  graphWaveTrace (fun v ↦ (graphTrialVector δ ψ v z).1.1 ^ 2)

/-- The first-order normalized graph drift. -/
@[expose] noncomputable def graphTrialLiftedDrift (δ : ℝ) (ψ U : Point → ℝ) (z : Point) : ℝ :=
  graphTrialPhasePair δ ψ U z / graphTrialMassSq δ ψ z

/-- The acoustic coefficient, with `log m = ½ log (m²)` on the timelike region. -/
@[expose] noncomputable def graphTrialAcoustic (α δ : ℝ) (ψ : Point → ℝ) (z : Point) : ℝ :=
  (graphTrialWave δ ψ (fun w ↦ w.1.1) z +
    α * graphTrialPhasePair δ ψ (fun w ↦ Real.log (graphTrialMassSq δ ψ w)) z) /
      graphTrialMassSq δ ψ z + (1 + 2 * α) * δ

/-- The regular amplitude used inside the slow wave. Its logarithmic derivative
includes the contribution `αδ da` from the physical factor `H⁻ᵅ`. -/
@[expose] noncomputable def graphTrialRegularAmplitude (α δ : ℝ)
    (ψ : Point → ℝ) (z : Point) : ℝ :=
  Real.exp (α * (Real.log (graphTrialMassSq δ ψ z) / 2 + δ * z.1.1))

/-- The amplitude-conjugated slow wave, normalized by the phase mass square. -/
@[expose] noncomputable def graphTrialSlowWave (α δ : ℝ) (ψ U : Point → ℝ)
    (z : Point) : ℝ :=
  graphTrialWave δ ψ (fun w ↦ graphTrialRegularAmplitude α δ ψ w * U w) z /
    (graphTrialMassSq δ ψ z * graphTrialRegularAmplitude α δ ψ z)

/-- The independent-angle graph residual in the normalized scalar equation. -/
@[expose] noncomputable def graphTrialResidual (p : ℕ) (δ : ℝ)
    (ψ : Point → ℝ) (V : ℝ → Point → ℝ) (θ : ℝ) (z : Point) : ℝ :=
  let α := 2 / ((p : ℝ) - 1)
  let Vθ := fun w ↦ deriv (fun η ↦ V η w) θ
  deriv (fun η ↦ deriv (fun ξ ↦ V ξ z) η) θ + V θ z ^ p +
    z.2 * (2 * graphTrialLiftedDrift δ ψ Vθ z + graphTrialAcoustic α δ ψ z * Vθ z) +
    z.2 * (z.2 * graphTrialSlowWave α δ ψ (V θ) z)

/-- At each independent angle the drift kills the leading angle derivative,
including on a perturbed graph. -/
theorem graphTrialLiftedDrift_angle_deriv (δ : ℝ) (ψ : Point → ℝ) (P : ℝ → ℝ)
    (θ : ℝ) (z : Point) :
    graphTrialLiftedDrift δ ψ (fun _ ↦ deriv P θ) z = 0 := by
  simp only [graphTrialLiftedDrift, graphTrialPhasePair, acousticFieldDeriv, fderiv_fun_const,
    _root_.zero_apply, mul_zero, graphWaveTrace, LinearMap.coe_mk,
    AddHom.coe_mk, sum_const_zero, sub_zero, zero_div]

/-- The normalized Taylor coefficients of the physical leading drift are all zero. -/
theorem trialTaylorCoeff_graphTrialLiftedDrift_angle_deriv (δ : ℝ) (ψ : Point → ℝ)
    (P : ℝ → ℝ) (θ : ℝ) (z : ST) (n : ℕ) :
    trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ ψ (fun _ ↦ deriv P θ) (z, H)) n = 0 := by
  simp only [graphTrialLiftedDrift_angle_deriv, trialTaylorCoeff, iteratedDeriv_const, ite_self,
    zero_div]


private theorem contDiffAt_trialField {v : Point → Point} {U : Point → ℝ} {z : Point}
    (hv : ContDiffAt ℝ ∞ v z) (hU : ContDiffAt ℝ ∞ U z) :
    ContDiffAt ℝ ∞ (acousticFieldDeriv v U) z :=
  (hU.fderiv_right (by simp)).clm_apply hv

private theorem contDiffAt_trialTrace {U : ST → Point → ℝ} {z : Point}
    (hU : ∀ v, ContDiffAt ℝ ∞ (U v) z) :
    ContDiffAt ℝ ∞ (fun w ↦ graphWaveTrace (fun v ↦ U v w)) z :=
  (hU (1, 0)).sub (ContDiffAt.sum fun i _ ↦ hU (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- The lifted graph directions are smooth wherever the slow graph slope is nonzero. -/
theorem contDiffAt_graphTrialVector {δ : ℝ} {ψ : Point → ℝ} {z : Point}
    (hψ : ContDiffAt ℝ ∞ ψ z)
    (hw : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (v : ST) : ContDiffAt ℝ ∞ (graphTrialVector δ ψ v) z := by
  let w : Point → Space := fun s ↦ v.2 + v.1 • s.1.2
  let T : Point → ℝ := fun s ↦ Real.exp (-(s.1.1 + ψ s))
  have hT : ContDiffAt ℝ ∞ T z := ((contDiffAt_fst.fst.add hψ).neg).exp
  have hw' : ContDiffAt ℝ ∞ w z :=
    contDiffAt_const.add (contDiffAt_fst.snd.const_smul v.1)
  have hd : ContDiffAt ℝ ∞ (trialClockField δ 1 (fun _ : ST ↦ (1, 0))) z :=
    contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have hS : ContDiffAt ℝ ∞
      (fun s ↦ 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ s) z :=
    contDiffAt_const.add (contDiffAt_trialField hd hψ)
  have hτ : ContDiffAt ℝ ∞ (fun s ↦ (v.1 - fderiv ℝ ψ s ((0, w s), 0)) /
      (T s * (1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ s))) z :=
    (contDiffAt_const.sub ((hψ.fderiv_right (by simp)).clm_apply
      ((contDiffAt_const.prodMk hw').prodMk contDiffAt_const))).div
      (hT.mul hS) (mul_ne_zero (Real.exp_ne_zero _) hw)
  exact (hτ.prodMk ((hT.inv (Real.exp_ne_zero _)).smul hw')).prodMk
    ((contDiffAt_const.mul hτ).mul contDiffAt_snd)

private theorem contDiffAt_graphTrialMassSq {δ : ℝ} {ψ : Point → ℝ} {z : Point}
    (hv : ∀ v, ContDiffAt ℝ ∞ (graphTrialVector δ ψ v) z) :
    ContDiffAt ℝ ∞ (graphTrialMassSq δ ψ) z :=
  contDiffAt_trialTrace fun v ↦ ((hv v).fst.fst).pow 2

private theorem contDiffAt_graphTrialPhasePair {δ : ℝ} {ψ U : Point → ℝ} {z : Point}
    (hv : ∀ v, ContDiffAt ℝ ∞ (graphTrialVector δ ψ v) z)
    (hU : ContDiffAt ℝ ∞ U z) : ContDiffAt ℝ ∞ (graphTrialPhasePair δ ψ U) z :=
  contDiffAt_trialTrace fun v ↦ (hv v).fst.fst.mul (contDiffAt_trialField (hv v) hU)

private theorem contDiffAt_graphTrialWave {δ : ℝ} {ψ U : Point → ℝ} {z : Point}
    (hv : ∀ v, ContDiffAt ℝ ∞ (graphTrialVector δ ψ v) z)
    (hU : ContDiffAt ℝ ∞ U z) : ContDiffAt ℝ ∞ (graphTrialWave δ ψ U) z :=
  contDiffAt_trialTrace fun v ↦
    contDiffAt_trialField (hv v) (contDiffAt_trialField (hv v) hU)

private theorem trialTaylorCoeff_add {F G : ℝ → ℝ} (n : ℕ)
    (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) :
    trialTaylorCoeff (fun H ↦ F H + G H) n = trialTaylorCoeff F n + trialTaylorCoeff G n := by
  rw [trialTaylorCoeff, iteratedDeriv_fun_add (hF.of_le (by simp)) (hG.of_le (by simp))]
  exact add_div _ _ _

/-- Taylor expansion of the independent-angle expression into its angle,
drift, acoustic product, and slow-wave coefficients. The directional fields
are smooth by the graph slope and mass conditions at the expansion point. -/
theorem trialTaylorCoeff_graphTrialResidual (p : ℕ) (δ : ℝ)
    (ψ : Point → ℝ) (V : ℝ → Point → ℝ) (θ : ℝ) (z : ST) (n : ℕ)
    (hψ : ContDiffAt ℝ ∞ ψ (z, 0))
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, 0) ≠ 0)
    (hm : 0 < graphTrialMassSq δ ψ (z, 0))
    (hV : ContDiffAt ℝ ∞ (V θ) (z, 0))
    (hVθ : ContDiffAt ℝ ∞ (fun w ↦ deriv (fun η ↦ V η w) θ) (z, 0))
    (hVθθ : ContDiffAt ℝ ∞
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
  dsimp only
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let Vθ : Point → ℝ := fun w ↦ deriv (fun η ↦ V η w) θ
  let v : ℝ → ℝ := fun H ↦ V θ (z, H)
  let vθ : ℝ → ℝ := fun H ↦ Vθ (z, H)
  let D : ℝ → ℝ := fun H ↦ graphTrialLiftedDrift δ ψ Vθ (z, H)
  let B : ℝ → ℝ := fun H ↦ graphTrialAcoustic α δ ψ (z, H)
  let L : ℝ → ℝ := fun H ↦ graphTrialSlowWave α δ ψ (V θ) (z, H)
  have hslice : ContDiffAt ℝ ∞ (fun H : ℝ ↦ (z, H)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hv : ContDiffAt ℝ ∞ v 0 := hV.comp 0 hslice
  have hvθ : ContDiffAt ℝ ∞ vθ 0 := hVθ.comp 0 hslice
  have hvec := contDiffAt_graphTrialVector hψ hs
  have hmass := contDiffAt_graphTrialMassSq hvec
  have hlog := hmass.log hm.ne'
  have hD : ContDiffAt ℝ ∞ D 0 :=
    ((contDiffAt_graphTrialPhasePair hvec hVθ).div hmass hm.ne').comp 0 hslice
  have hB : ContDiffAt ℝ ∞ B 0 := by
    change ContDiffAt ℝ ∞ (fun H ↦ graphTrialAcoustic α δ ψ (z, H)) 0
    have hwave := contDiffAt_graphTrialWave hvec (contDiffAt_fst.fst :
      ContDiffAt ℝ ∞ (fun w : Point ↦ w.1.1) (z, 0))
    have hpair := contDiffAt_graphTrialPhasePair hvec hlog
    exact ((((hwave.add (contDiffAt_const.mul hpair)).div hmass hm.ne').add
      contDiffAt_const)).comp 0 hslice
  have hamp : ContDiffAt ℝ ∞ (graphTrialRegularAmplitude α δ ψ) (z, 0) :=
    (contDiffAt_const.mul ((hlog.div_const 2).add
      (contDiffAt_const.mul contDiffAt_fst.fst))).exp
  have hL : ContDiffAt ℝ ∞ L 0 :=
    ((contDiffAt_graphTrialWave hvec (hamp.mul hV)).div (hmass.mul hamp)
      (mul_ne_zero hm.ne' (Real.exp_ne_zero _))).comp 0 hslice
  have htwice : ContDiffAt ℝ ∞ (fun H ↦ 2 * D H) 0 := contDiffAt_const.mul hD
  have hmix := htwice.add (hB.mul hvθ)
  change trialTaylorCoeff
    (fun H ↦ _ + v H ^ p + H * (2 * D H + B H * vθ H) + H * (H * L H)) n =
      _ + cauchyPowCoeff (trialTaylorCoeff v) p n +
      layerShift (fun m ↦ 2 * trialTaylorCoeff D m +
        layerCauchyCoeff (trialTaylorCoeff B) (trialTaylorCoeff vθ) m) n +
      layerShift (layerShift (trialTaylorCoeff L)) n
  have hId : ContDiffAt ℝ ∞ (fun H : ℝ ↦ H) 0 := contDiffAt_id
  rw [trialTaylorCoeff_add n ((hVθθ.add (hv.pow p)).add (hId.mul hmix))
      (hId.mul (hId.mul hL)),
    trialTaylorCoeff_add n (hVθθ.add (hv.pow p)) (hId.mul hmix),
    trialTaylorCoeff_add n hVθθ (hv.pow p), trialTaylorCoeff_pow hv,
    trialTaylorCoeff_scale hmix, trialTaylorCoeff_scale (hId.mul hL)]
  have hL' : trialTaylorCoeff (fun H ↦ H * L H) = layerShift (trialTaylorCoeff L) :=
    funext (trialTaylorCoeff_scale hL)
  have hmix' : trialTaylorCoeff (fun H ↦ 2 * D H + B H * vθ H) =
      fun m ↦ 2 * trialTaylorCoeff D m +
        layerCauchyCoeff (trialTaylorCoeff B) (trialTaylorCoeff vθ) m := by
    funext m
    rw [trialTaylorCoeff_add m htwice (hB.mul hvθ),
      trialTaylorCoeff_mul (hB.of_le (by simp)) (hvθ.of_le (by simp))]
    congr 1
    rw [trialTaylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
    rfl
  rw [hL', hmix']

/-- Restriction of an independent-scale graph to the actual exponential clock. -/
@[expose] noncomputable def graphTrialClockRestriction (h δ : ℝ) (z : ST) : Point :=
  (z, h * Real.exp (-δ * z.1))

private theorem fderiv_graphTrialClockRestriction (h δ : ℝ) (z v : ST) :
    fderiv ℝ (graphTrialClockRestriction h δ) z v =
      (v, -δ * v.1 * (graphTrialClockRestriction h δ z).2) := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (-δ)
  change (fderiv ℝ (fun q : ST ↦ (id q, h * Real.exp (-δ * q.1))) z) v = _
  rw [((hasFDerivAt_id z).prodMk (h₁.exp.const_mul h)).fderiv]
  change (v, h * (Real.exp (-δ * z.1) * (-δ * v.1))) =
    (v, -δ * v.1 * (h * Real.exp (-δ * z.1)))
  congr 1
  ring

private theorem contDiff_graphTrialClockRestriction (h δ : ℝ) :
    ContDiff ℝ ∞ (graphTrialClockRestriction h δ) :=
  contDiff_id.prodMk (contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp))

/-- The lifted Cartesian velocity projects to the inverse-graph velocity
after restricting to the exponential clock. -/
theorem graphTrialVector_fst_clockRestriction {h δ : ℝ} {ψ : Point → ℝ}
    {z : ST} (hψ : DifferentiableAt ℝ ψ (graphTrialClockRestriction h δ z)) (v : ST) :
    (graphTrialVector δ ψ v (graphTrialClockRestriction h δ z)).1 =
      graphPhysicalVector (ψ ∘ graphTrialClockRestriction h δ) v z := by
  let c := graphTrialClockRestriction h δ
  have hc := (contDiff_graphTrialClockRestriction h δ).differentiable (by simp) z
  have hder (u : ST) : fderiv ℝ (ψ ∘ c) z u =
      fderiv ℝ ψ (c z) (u, -δ * u.1 * (c z).2) := by
    rw [fderiv_comp z hψ hc, ContinuousLinearMap.comp_apply, fderiv_graphTrialClockRestriction]
  unfold graphTrialVector graphPhysicalVector phaseGraphSlope
  dsimp only [c, graphTrialClockRestriction, Function.comp_apply]
  simp only [one_mul]
  change ((v.1 - fderiv ℝ ψ (c z) ((0, v.2 + v.1 • z.2), 0)) /
      (_ * (1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (c z))), _) =
    ((v.1 - fderiv ℝ (ψ ∘ c) z (0, v.2 + v.1 • z.2)) /
      (_ * (1 + fderiv ℝ (ψ ∘ c) z (1, 0))), _)
  rw [hder, hder]
  simp only [acousticFieldDeriv, trialClockField, mul_zero, zero_mul, mul_one]

/-- Restriction to the clock intertwines a lifted derivative with the
Cartesian graph derivative. -/
theorem acousticFieldDeriv_graphTrialVector_clockRestriction {h δ : ℝ}
    {ψ U : Point → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ (graphTrialClockRestriction h δ z))
    (hU : DifferentiableAt ℝ U (graphTrialClockRestriction h δ z)) (v : ST) :
    acousticFieldDeriv (graphTrialVector δ ψ v) U (graphTrialClockRestriction h δ z) =
      graphPhysicalDerivative (ψ ∘ graphTrialClockRestriction h δ) v
        (U ∘ graphTrialClockRestriction h δ) z := by
  let c := graphTrialClockRestriction h δ
  have hc := (contDiff_graphTrialClockRestriction h δ).differentiable (by simp) z
  rw [graphPhysicalDerivative, acousticFieldDeriv, fderiv_comp z hU hc,
    ContinuousLinearMap.comp_apply, fderiv_graphTrialClockRestriction,
    ← graphTrialVector_fst_clockRestriction hψ v]
  rfl

/-- The lifted graph wave restricts to the existing Cartesian graph wave
along the exponential clock. -/
theorem graphTrialWave_clockRestriction {h δ : ℝ} {ψ U : Point → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ (graphTrialClockRestriction h δ z))
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ
      (graphTrialClockRestriction h δ z) ≠ 0)
    (hU : ContDiffAt ℝ ∞ U (graphTrialClockRestriction h δ z)) :
    graphTrialWave δ ψ U (graphTrialClockRestriction h δ z) =
      graphWaveOperator (ψ ∘ graphTrialClockRestriction h δ)
        (U ∘ graphTrialClockRestriction h δ) z := by
  let c := graphTrialClockRestriction h δ
  let ψc := ψ ∘ c
  let Uc := U ∘ c
  have hc := (contDiff_graphTrialClockRestriction h δ).continuous.continuousAt (x := z)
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
      ((contDiffAt_trialField (contDiffAt_graphTrialVector hψ hs v) hU).differentiableAt
        (by simp)) v]
    exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
  change graphWaveTrace (fun v ↦ acousticFieldDeriv (graphTrialVector δ ψ v)
      (acousticFieldDeriv (graphTrialVector δ ψ v) U) (c z)) =
    graphWaveTrace (fun v ↦ graphPhysicalDerivative ψc v (graphPhysicalDerivative ψc v Uc) z)
  exact congrArg graphWaveTrace (funext hv)

/-- The mass square of the lifted graph agrees with the physical inverse
graph mass after clock restriction. -/
theorem graphTrialMassSq_clockRestriction {h δ : ℝ} {ψ : Point → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ (graphTrialClockRestriction h δ z))
    (hr : 0 ≤ physicalGraphRadicand (ψ ∘ graphTrialClockRestriction h δ) z) :
    graphTrialMassSq δ ψ (graphTrialClockRestriction h δ z) =
      physicalGraphMass (ψ ∘ graphTrialClockRestriction h δ) z ^ 2 := by
  rw [← graph_principal_coefficient_time_time_eq_mass_sq
    (hψ.comp z ((contDiff_graphTrialClockRestriction h δ).differentiable (by simp) z)) hr,
    graph_principal_coefficient_time_time]
  simp only [graphTrialMassSq, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk,
    graphTrialVector_fst_clockRestriction hψ]

/-- Upon clock restriction, the regular amplitude is the physical amplitude
with the constant scale prefactor removed. -/
theorem graphTrialRegularAmplitude_clockRestriction {h α δ : ℝ}
    {ψ : Point → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ (graphTrialClockRestriction h δ z))
    (hr : 0 ≤ physicalGraphRadicand (ψ ∘ graphTrialClockRestriction h δ) z)
    (hm : 0 < physicalGraphMass (ψ ∘ graphTrialClockRestriction h δ) z) :
    graphTrialRegularAmplitude α δ ψ (graphTrialClockRestriction h δ z) =
      (physicalGraphMass (ψ ∘ graphTrialClockRestriction h δ) z /
        Real.exp (-δ * z.1)) ^ α := by
  have he := Real.exp_pos (-δ * z.1)
  rw [graphTrialRegularAmplitude, graphTrialMassSq_clockRestriction hψ hr,
    Real.log_pow, Real.rpow_def_of_pos (div_pos hm he), Real.log_div hm.ne' he.ne',
    Real.log_exp]
  change Real.exp (α * ((2 : ℝ) * Real.log _ / 2 + δ * z.1)) =
    Real.exp ((Real.log _ - -δ * z.1) * α)
  congr 1
  ring

end Graph

section Operators

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- The chart basis lifts its time direction to the slow clock derivative. -/
@[expose] noncomputable def graphTrialBasis (δ : ℝ) (i : Fin 4) : Point → Point :=
  trialClockField δ (spacetimeBasisDirection i).1 (fun _ ↦ spacetimeBasisDirection i)

/-- The normalized drift coefficient of one lifted chart direction. -/
@[expose] noncomputable def graphTrialLiftedDriftCoeff (δ : ℝ) (ψ : Point → ℝ)
    (i : Fin 4) (z : Point) : ℝ :=
  graphWaveTrace (fun v ↦ (graphTrialVector δ ψ v z).1.1 *
    boxCoordinates (graphTrialVector δ ψ v z).1 i) / graphTrialMassSq δ ψ z

private theorem graphTrialVector_sum (δ : ℝ) (ψ : Point → ℝ) (v : ST) (z : Point) :
    graphTrialVector δ ψ v z = ∑ i : Fin 4,
      boxCoordinates (graphTrialVector δ ψ v z).1 i • graphTrialBasis δ i z := by
  let w := (graphTrialVector δ ψ v z).1
  have h : ∑ i : Fin 4, boxCoordinates w i • spacetimeBasisDirection i = w := by
    apply boxCoordinates.injective
    rw [map_sum]
    simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
    ext j
    simp [Pi.single_apply]
  let lift : ST →L[ℝ] Point := (ContinuousLinearMap.id ℝ ST).prod
    ((-δ * z.2) • ContinuousLinearMap.fst ℝ ℝ Space)
  have he (q : ST) : lift q = (q, -δ * q.1 * z.2) := by
    change (q, (-δ * z.2) * q.1) = _
    congr 1
    ring
  have hl (i : Fin 4) : lift (spacetimeBasisDirection i) = graphTrialBasis δ i z := he _
  have hvec : lift w = graphTrialVector δ ψ v z := he _
  conv_lhs => rw [← hvec, ← h, map_sum]
  simp only [map_smul, hl]
  rfl

/-- Cartesian first differentiation is a graph-jet coefficient contraction
against the lifted basis. -/
theorem acousticFieldDeriv_graphTrialVector (δ : ℝ) (ψ U : Point → ℝ)
    (v : ST) (z : Point) :
    acousticFieldDeriv (graphTrialVector δ ψ v) U z =
      ∑ i : Fin 4, boxCoordinates (graphTrialVector δ ψ v z).1 i *
        acousticFieldDeriv (graphTrialBasis δ i) U z := by
  unfold acousticFieldDeriv
  conv_lhs => rw [graphTrialVector_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The physical drift uses the first graph jet and the shifted chart basis. -/
theorem graphTrialLiftedDrift_eq_sum (δ : ℝ) (ψ U : Point → ℝ) (z : Point) :
    graphTrialLiftedDrift δ ψ U z = ∑ i : Fin 4,
      graphTrialLiftedDriftCoeff δ ψ i z * acousticFieldDeriv (graphTrialBasis δ i) U z := by
  unfold graphTrialLiftedDrift graphTrialPhasePair graphTrialLiftedDriftCoeff
  simp_rw [acousticFieldDeriv_graphTrialVector, Finset.mul_sum, ← mul_assoc]
  rw [show (fun v : ST ↦ ∑ i : Fin 4,
      ((graphTrialVector δ ψ v z).1.1 * boxCoordinates (graphTrialVector δ ψ v z).1 i) *
        acousticFieldDeriv (graphTrialBasis δ i) U z) =
      ∑ i : Fin 4, fun v : ST ↦
        ((graphTrialVector δ ψ v z).1.1 * boxCoordinates (graphTrialVector δ ψ v z).1 i) *
          acousticFieldDeriv (graphTrialBasis δ i) U z by
      funext v
      rw [Finset.sum_apply], map_sum, sum_div]
  apply sum_congr rfl
  intro i _
  rw [show (fun v : ST ↦
      ((graphTrialVector δ ψ v z).1.1 * boxCoordinates (graphTrialVector δ ψ v z).1 i) *
        acousticFieldDeriv (graphTrialBasis δ i) U z) =
      acousticFieldDeriv (graphTrialBasis δ i) U z • (fun v : ST ↦
        (graphTrialVector δ ψ v z).1.1 * boxCoordinates (graphTrialVector δ ψ v z).1 i) by
      funext v
      exact mul_comm _ _, map_smul, smul_eq_mul]
  ring

private theorem trialField_mul {v : Point → Point} {F G : Point → ℝ} {z : Point}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    acousticFieldDeriv v (fun q ↦ F q * G q) z =
      F z * acousticFieldDeriv v G z + G z * acousticFieldDeriv v F z := by
  change (fderiv ℝ (F * G) z) (v z) = _
  rw [(hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
  rfl

private theorem trialField_sum {ι : Type*} {S : Finset ι} {v : Point → Point}
    {F : ι → Point → ℝ} {z : Point} (h : ∀ i ∈ S, DifferentiableAt ℝ (F i) z) :
    acousticFieldDeriv v (fun q ↦ ∑ i ∈ S, F i q) z =
      ∑ i ∈ S, acousticFieldDeriv v (F i) z := by
  simp only [acousticFieldDeriv, fderiv_fun_sum h, _root_.sum_apply]

private theorem trialField_second_mul {v : Point → Point} {F G : Point → ℝ} {z : Point}
    (hv : ContDiffAt ℝ ∞ v z) (hF : ContDiffAt ℝ ∞ F z) (hG : ContDiffAt ℝ ∞ G z) :
    acousticFieldDeriv v (acousticFieldDeriv v (fun q ↦ F q * G q)) z =
      F z * acousticFieldDeriv v (acousticFieldDeriv v G) z +
      2 * acousticFieldDeriv v F z * acousticFieldDeriv v G z +
      G z * acousticFieldDeriv v (acousticFieldDeriv v F) z := by
  have hdF := (hF.of_le (by simp) : ContDiffAt ℝ 1 F z).eventually (by simp)
  have hdG := (hG.of_le (by simp) : ContDiffAt ℝ 1 G z).eventually (by simp)
  have he : acousticFieldDeriv v (fun q ↦ F q * G q) =ᶠ[𝓝 z]
      (fun q ↦ F q * acousticFieldDeriv v G q + G q * acousticFieldDeriv v F q) :=
    (hdF.and hdG).mono fun _ h ↦ trialField_mul (h.1.differentiableAt (by simp))
      (h.2.differentiableAt (by simp))
  have hF₁ := hF.differentiableAt (by simp)
  have hG₁ := hG.differentiableAt (by simp)
  have hF₂ := (contDiffAt_trialField hv hF).differentiableAt (by simp)
  have hG₂ := (contDiffAt_trialField hv hG).differentiableAt (by simp)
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
        trialField_mul hF₁ hG₂, trialField_mul hG₁ hF₂]
      ring

/-- The Cartesian jet of the amplitude-weighted profile uses derivatives of
the profile through order two, with the graph derivatives contained in the
Cartesian direction and the amplitude. -/
theorem graphTrialCartesian_second_mul (δ : ℝ) {ψ A U : Point → ℝ} (v : ST)
    {z : Point} (hv : ContDiffAt ℝ ∞ (graphTrialVector δ ψ v) z)
    (hA : ContDiffAt ℝ ∞ A z) (hU : ContDiffAt ℝ ∞ U z) :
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
  have hb (i : Fin 4) : ContDiffAt ℝ ∞ (b i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).contDiff.contDiffAt.comp z hv.fst
  have hd (i : Fin 4) : ContDiffAt ℝ ∞ (d i) z :=
    contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have hu (i : Fin 4) := contDiffAt_trialField (hd i) hU
  have hsecond : acousticFieldDeriv X (acousticFieldDeriv X U) z =
      ∑ i : Fin 4, (b i z * (∑ j : Fin 4, b j z *
        acousticFieldDeriv (d j) (acousticFieldDeriv (d i) U) z) +
          acousticFieldDeriv (d i) U z * acousticFieldDeriv X (b i) z) := by
    have he : acousticFieldDeriv X U =
        fun q ↦ ∑ i : Fin 4, b i q * acousticFieldDeriv (d i) U q :=
      funext fun q ↦ acousticFieldDeriv_graphTrialVector δ ψ U v q
    rw [he, trialField_sum (F := fun i q ↦ b i q * acousticFieldDeriv (d i) U q) (fun i _ ↦
      ((hb i).differentiableAt (by simp)).mul ((hu i).differentiableAt (by simp)))]
    apply sum_congr rfl
    intro i _
    rw [trialField_mul ((hb i).differentiableAt (by simp)) ((hu i).differentiableAt (by simp))]
    exact congrArg (fun t ↦ b i z * t + acousticFieldDeriv (d i) U z *
      acousticFieldDeriv X (b i) z)
      (acousticFieldDeriv_graphTrialVector δ ψ (acousticFieldDeriv (d i) U) v z)
  change acousticFieldDeriv X (acousticFieldDeriv X (fun q ↦ A q * U q)) z = _
  rw [trialField_second_mul hv hA hU, hsecond, acousticFieldDeriv_graphTrialVector δ ψ U v z]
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

/-- Ordered coefficient functions of the normalized slow graph wave.
The wave trace is applied after computing the amplitude-weighted Cartesian jet. -/
@[expose] noncomputable def graphTrialSlowWaveCoeffs (α δ : ℝ) (ψ : Point → ℝ) :
    AcousticVariationCoefficients (Fin 4) Point :=
  let A := graphTrialRegularAmplitude α δ ψ
  let den := fun z ↦ graphTrialMassSq δ ψ z * A z
  let X := graphTrialVector δ ψ
  let b := fun v i z ↦ boxCoordinates (X v z).1 i
  { principal := fun z i j ↦ graphWaveTrace (fun v ↦ A z * b v j z * b v i z) / den z
    first := fun z i ↦ graphWaveTrace (fun v ↦
      A z * acousticFieldDeriv (X v) (b v i) z +
        2 * acousticFieldDeriv (X v) A z * b v i z) / den z
    zeroth := fun z ↦ graphTrialWave δ ψ A z / den z }

private theorem trialTrace_sum {ι : Type*} (S : Finset ι) (f : ι → ST → ℝ) :
    graphWaveTrace (fun v ↦ ∑ i ∈ S, f i v) = ∑ i ∈ S, graphWaveTrace (f i) := by
  rw [show (fun v ↦ ∑ i ∈ S, f i v) = ∑ i ∈ S, f i by
    funext v
    rw [Finset.sum_apply], map_sum]

private theorem trialTrace_mul (f : ST → ℝ) (c : ℝ) :
    graphWaveTrace (fun v ↦ f v * c) = graphWaveTrace f * c := by
  simp_rw [mul_comm _ c]
  exact map_smul graphWaveTrace c f

/-- The normalized slow wave is the ordered graph-jet operator evaluated
on the lifted basis. All scale dependence in differentiating its input
is carried by that basis. -/
theorem graphTrialSlowWave_eq_eval (α δ : ℝ) {ψ U : Point → ℝ} {z : Point}
    (hψ : ContDiffAt ℝ ∞ ψ z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ z ≠ 0)
    (hm : 0 < graphTrialMassSq δ ψ z) (hU : ContDiffAt ℝ ∞ U z) :
    graphTrialSlowWave α δ ψ U z =
      (graphTrialSlowWaveCoeffs α δ ψ).eval (graphTrialBasis δ) U z := by
  let A := graphTrialRegularAmplitude α δ ψ
  let X := graphTrialVector δ ψ
  let b := fun v i z ↦ boxCoordinates (X v z).1 i
  let d := graphTrialBasis δ
  let den := graphTrialMassSq δ ψ z * A z
  have hX := contDiffAt_graphTrialVector hψ hs
  have hlog := (contDiffAt_graphTrialMassSq hX).log hm.ne'
  have hA : ContDiffAt ℝ ∞ A z :=
    (contDiffAt_const.mul ((hlog.div_const 2).add
      (contDiffAt_const.mul contDiffAt_fst.fst))).exp
  have he : (fun v ↦ acousticFieldDeriv (X v)
        (acousticFieldDeriv (X v) (fun q ↦ A q * U q)) z) =
      fun v ↦ (∑ j : Fin 4, ∑ i : Fin 4, A z * b v j z * b v i z *
        acousticFieldDeriv (d i) (acousticFieldDeriv (d j) U) z) +
      (∑ i : Fin 4, (A z * acousticFieldDeriv (X v) (b v i) z +
        2 * acousticFieldDeriv (X v) A z * b v i z) * acousticFieldDeriv (d i) U z) +
      acousticFieldDeriv (X v) (acousticFieldDeriv (X v) A) z * U z :=
    funext fun v ↦ graphTrialCartesian_second_mul δ v (hX v) hA hU
  change graphWaveTrace (fun v ↦ acousticFieldDeriv (X v)
    (acousticFieldDeriv (X v) (fun q ↦ A q * U q)) z) / den = _
  rw [he]
  have htraceAdd (f g : ST → ℝ) :
      graphWaveTrace (fun v ↦ f v + g v) = graphWaveTrace f + graphWaveTrace g :=
    map_add graphWaveTrace f g
  simp only [htraceAdd, trialTrace_sum, trialTrace_mul, add_div, sum_div]
  unfold AcousticVariationCoefficients.eval graphTrialSlowWaveCoeffs
  dsimp only
  have hswap (f : Fin 4 → Fin 4 → ℝ) : (∑ j, ∑ i, f i j) = ∑ i, ∑ j, f i j :=
    Finset.sum_comm
  rw [hswap]
  simp only [mul_div_right_comm, A, b, d, X, den, graphTrialWave, htraceAdd]

end Operators

section Composition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic coefficient map applied to an analytic graph-jet path has
the Taylor coefficients obtained by summing over ordered positive degrees. -/
theorem trialTaylorCoeff_comp_of_hasFPowerSeriesAt
    {B : E → ℝ} {F : ℝ → E} {q : FormalMultilinearSeries ℝ E ℝ}
    {s : FormalMultilinearSeries ℝ ℝ E}
    (hB : HasFPowerSeriesAt B q (F 0)) (hF : HasFPowerSeriesAt F s 0) (n : ℕ) :
    trialTaylorCoeff (B ∘ F) n =
      ∑ c : Composition n, q c.length (fun i ↦ s (c.blocksFun i) (fun _ ↦ 1)) := by
  obtain ⟨r, hr⟩ := hB.comp hF
  have h := hr.factorial_smul (y := 1) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h
  rw [trialTaylorCoeff, ← h, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  rfl

private def trialOnePart {n : ℕ} (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  disjoint := fun i _ j _ hij ↦ (hij (Subsingleton.elim i j)).elim
  cover x := ⟨0, x, rfl⟩

private theorem partSize_lt_of_ne_trialOnePart {n : ℕ} (hn : 0 < n)
    (c : OrderedFinpartition n) (hc : c ≠ trialOnePart hn) (i : Fin c.length) :
    c.partSize i < n := by
  by_contra! h
  have hsize : c.partSize i = n := le_antisymm (c.partSize_le i) h
  have hSum : ∑ j, c.partSize j = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hall (j : Fin c.length) : j = i := by
    by_contra hj
    have hpair : c.partSize i + c.partSize j ≤ n := by
      have hsub : ({i, j} : Finset (Fin c.length)) ⊆ univ := subset_univ _
      suffices c.partSize i + c.partSize j ≤ ∑ k, c.partSize k from this.trans_eq hSum
      have hi : i ∉ ({j} : Finset (Fin c.length)) := fun hmem ↦ hj (mem_singleton.mp hmem).symm
      simpa only [sum_insert hi, sum_singleton] using
        (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ Nat.zero_le (c.partSize k)))
    have := c.partSize_pos j
    omega
  have hlen : c.length = 1 := by
    have hinj : Function.Injective (fun _ : Fin c.length ↦ (0 : Fin 1)) :=
      fun j k _ ↦ (hall j).trans (hall k).symm
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    have := c.length_pos hn
    omega
  apply hc
  rcases c with ⟨l, s, hsp, emb, hem, hmono, hdisj, hcov⟩
  change l = 1 at hlen
  subst l
  have hs : s = fun _ ↦ n := funext fun j ↦ congrArg s (hall j) |>.trans hsize
  subst s
  have he : emb = fun _ ↦ id :=
    funext fun j ↦ (hem j).eq_id
  subst emb
  rfl

/-- If two smooth jet paths first differ at degree `n`, their normalized
composition coefficients differ by the first derivative on the new jet.
All higher Taylor forms use only the common lower derivatives. -/
theorem trialTaylorCoeff_comp_sub_of_agree_lt {B : E → ℝ} {F G : ℝ → E} {n : ℕ}
    (hn : 0 < n) (hB : ContDiffAt ℝ n B (F 0))
    (hF : ContDiffAt ℝ n F 0) (hG : ContDiffAt ℝ n G 0)
    (h : ∀ j < n, iteratedDeriv j F 0 = iteratedDeriv j G 0) :
    trialTaylorCoeff (B ∘ F) n - trialTaylorCoeff (B ∘ G) n =
      fderiv ℝ B (F 0) (((n.factorial : ℝ)⁻¹) •
        (iteratedDeriv n F 0 - iteratedDeriv n G 0)) := by
  classical
  have h₀ : F 0 = G 0 := by simpa only [iteratedDeriv_zero] using h 0 hn
  have hBG : ContDiffAt ℝ n B (G 0) := h₀ ▸ hB
  rw [trialTaylorCoeff, trialTaylorCoeff,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hB hF le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hBG hG le_rfl, ← h₀,
    ← sub_div, ← sum_sub_distrib]
  rw [sum_eq_single (trialOnePart hn)]
  · change (iteratedFDeriv ℝ 1 B (F 0) (fun _ ↦ iteratedDeriv n F 0) -
      iteratedFDeriv ℝ 1 B (F 0) (fun _ ↦ iteratedDeriv n G 0)) / (n.factorial : ℝ) = _
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, map_smul, map_sub,
      smul_eq_mul, div_eq_inv_mul]
  · intro c _ hc
    have he : (fun j : Fin c.length ↦ iteratedDeriv (c.partSize j) F 0) =
        fun j ↦ iteratedDeriv (c.partSize j) G 0 :=
      funext fun i ↦ h _ (partSize_lt_of_ne_trialOnePart hn c hc i)
    rw [he, sub_self]
  · exact fun hm ↦ (hm (mem_univ _)).elim

/-- In the acoustic summand the additional factor of `H` raises the degree
by one. The fixed leading angle derivative multiplies the new jet variation. -/
theorem trialTaylorCoeff_acoustic_comp_sub_of_agree_lt {B : E → ℝ}
    {F G : ℝ → E} {m : ℕ} (hm : 0 < m) (hB : ContDiffAt ℝ ∞ B (F 0))
    (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0)
    (h : ∀ j < m, iteratedDeriv j F 0 = iteratedDeriv j G 0)
    (P : ℝ → ℝ) (θ : ℝ) :
    trialTaylorCoeff (fun H ↦ H * (deriv P θ * B (F H))) (m + 1) -
      trialTaylorCoeff (fun H ↦ H * (deriv P θ * B (G H))) (m + 1) =
      deriv P θ * fderiv ℝ B (F 0) (((m.factorial : ℝ)⁻¹) •
        (iteratedDeriv m F 0 - iteratedDeriv m G 0)) := by
  have h₀ : F 0 = G 0 := by simpa only [iteratedDeriv_zero] using h 0 hm
  have hBG : ContDiffAt ℝ ∞ B (G 0) := h₀ ▸ hB
  have hPF : ContDiffAt ℝ ∞ (fun H ↦ deriv P θ * B (F H)) 0 :=
    contDiffAt_const.mul (hB.comp 0 hF)
  have hPG : ContDiffAt ℝ ∞ (fun H ↦ deriv P θ * B (G H)) 0 :=
    contDiffAt_const.mul (hBG.comp 0 hG)
  rw [trialTaylorCoeff_scale hPF, trialTaylorCoeff_scale hPG]
  change trialTaylorCoeff (fun H ↦ deriv P θ * (B ∘ F) H) m -
    trialTaylorCoeff (fun H ↦ deriv P θ * (B ∘ G) H) m = _
  have hconst (g : ℝ → ℝ) :
      trialTaylorCoeff (fun H ↦ deriv P θ * g H) m =
        deriv P θ * trialTaylorCoeff g m := by
    rw [trialTaylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
    rfl
  rw [hconst, hconst, ← mul_sub,
    trialTaylorCoeff_comp_sub_of_agree_lt hm (hB.of_le (by simp))
      (hF.of_le (by simp)) (hG.of_le (by simp)) h]

/-- At degree `m+1`, a new degree-`m` acoustic variation acting on the
unchanged leading angle derivative contributes its shifted coefficient times
that angle derivative. This evaluates the shift on the variation alone. -/
theorem trialTaylorCoeff_shiftedAcoustic_monomial
    {ι : Type*} [Fintype ι] (L : AcousticVariationCoefficients ι E)
    (a : E →L[ℝ] ℝ) (δ : ℝ) (m : ℕ) (v : ι → E → E) (r : ι → ℝ)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hv : ∀ i, DifferentiableAt ℝ (v i) x)
    (hr : ∀ i, ∀ᶠ y in 𝓝 x, a (v i y) = r i) (P : ℝ → ℝ) (θ : ℝ) :
    trialTaylorCoeff (fun H ↦ H * deriv P θ *
      L.eval v (fun y ↦ (H * Real.exp (-δ * (a y - a x))) ^ m * f y) x) (m + 1) =
      deriv P θ * (L.shift r ((m : ℝ) * δ)).eval v f x := by
  have he (H : ℝ) : H * Real.exp (-δ * (a x - a x)) = H := by rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have h (H : ℝ) :
      L.eval v (fun y ↦ (H * Real.exp (-δ * (a y - a x))) ^ m * f y) x =
        H ^ m * (L.shift r ((m : ℝ) * δ)).eval v f x := by
    have hexp (y : E) : H * Real.exp (-δ * (a y - a x)) =
        (H * Real.exp (δ * a x)) * Real.exp (-δ * a y) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hexp]
    rw [L.eval_trial_power a _ δ m v r hf hv hr, ← hexp x, he H]
  simp_rw [h, show ∀ H : ℝ, H * deriv P θ *
      (H ^ m * (L.shift r ((m : ℝ) * δ)).eval v f x) =
      H ^ (m + 1) * (deriv P θ * (L.shift r ((m : ℝ) * δ)).eval v f x) by
        intro H
        rw [pow_succ]
        ring]
  rw [trialTaylorCoeff_monomial, ite_eq_left rfl]

end Composition

end NLW
