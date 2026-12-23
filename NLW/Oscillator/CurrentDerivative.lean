module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import NLW.Oscillator.Virial

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Frequency derivative of the normalized Bloch current

The mixed current identity for a twisted Hill solution gives the derivative of
its Bloch phase after integration over a period and application of the virial identity.
-/

public section

open scoped ComplexConjugate Topology
open Filter

namespace NLW

/-- The Hermitian current pairing `R* J S` in the scaled Hill coordinates. -/
@[expose] noncomputable def hillCurrentPairing (x y u v : ℂ) : ℂ :=
  (conj x * v - conj y * u) / (2 * Complex.I)

private theorem hasDerivAt_ofReal_current {f : ℝ → ℝ} {q s : ℝ}
    (h : HasDerivAt f q s) : HasDerivAt (fun r => (f r : ℂ)) (q : ℂ) s :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h

private theorem hasDerivAt_conj_current {f : ℝ → ℂ} {q : ℂ} {s : ℝ}
    (h : HasDerivAt f q s) : HasDerivAt (fun r => conj (f r)) (conj q) s :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

private theorem hasDerivAt_swap_partials {F : ℝ → ℝ → ℂ} {U : Set ℝ}
    {k t : ℝ} (hU : IsOpen U) (hk : k ∈ U)
    (hF : ∀ u ∈ U, ∀ s, ContDiffAt ℝ 2 (Function.uncurry F) (u, s)) :
    HasDerivAt (fun s => deriv (fun u => F u s) k)
      (deriv (fun u => deriv (F u) t) k) t := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hFirst u s : HasDerivAt (fun r : ℝ => (r, s)) e₁ u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u s)
  have hSecond u s : HasDerivAt (fun r : ℝ => (u, r)) e₂ s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  have h₁ u (hu : u ∈ U) s :
      deriv (fun r => F r s) u = fderiv ℝ (Function.uncurry F) (u, s) e₁ := by
    have h := ((hF u hu s).differentiableAt (by decide)).hasFDerivAt
    exact (h.comp_hasDerivAt u (hFirst u s)).deriv
  have h₂ u (hu : u ∈ U) s :
      deriv (F u) s = fderiv ℝ (Function.uncurry F) (u, s) e₂ := by
    have h := ((hF u hu s).differentiableAt (by decide)).hasFDerivAt
    exact (h.comp_hasDerivAt s (hSecond u s)).deriv
  have hd := ((hF k hk t).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd₁ := (ContinuousLinearMap.apply ℝ ℂ e₁).hasFDerivAt.comp_hasDerivAt t
    (hd.hasFDerivAt.comp_hasDerivAt t (hSecond k t))
  have hd₂ := (ContinuousLinearMap.apply ℝ ℂ e₂).hasFDerivAt.comp_hasDerivAt k
    (hd.hasFDerivAt.comp_hasDerivAt k (hFirst k t))
  have hEq₂ : (fun u => deriv (F u) t) =ᶠ[𝓝 k]
      (fun u => fderiv ℝ (Function.uncurry F) (u, t) e₂) :=
    Filter.mem_of_superset (hU.mem_nhds hk) fun u hu => h₂ u hu t
  rw [hEq₂.deriv_eq]
  have hd₂eq : deriv (fun u => fderiv ℝ (Function.uncurry F) (u, t) e₂) k =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (k, t) e₁ e₂ := hd₂.deriv
  rw [hd₂eq]
  have hsym := (hF k hk t).isSymmSndFDerivAt (by simp) e₂ e₁
  exact (hd₁.congr_deriv hsym).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h₁ k hk s)

private theorem current_skew_product {x y : ℂ} (h : (conj x * y).im = 1) :
    conj x * y - conj y * x = 2 * Complex.I := by
  have hc : conj y * x = conj (conj x * y) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hc]
  apply Complex.ext
  · simp [Complex.mul_re]
  · rw [Complex.sub_im, Complex.conj_im, h]
    norm_num [Complex.mul_im]

private theorem hasDerivAt_bloch_phase (b s : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp ((↑(b * r) : ℂ) * Complex.I))
      ((b : ℂ) * Complex.I * Complex.exp ((↑(b * s) : ℂ) * Complex.I)) s := by
  have h := (hasDerivAt_ofReal_current ((hasDerivAt_id s).const_mul b)).mul_const Complex.I
  have he := (Complex.hasStrictFDerivAt_exp_real _).hasFDerivAt.comp_hasDerivAt s h
  refine he.congr_deriv ?_
  change Complex.exp ((↑(b * s) : ℂ) * Complex.I) * (↑(b * 1) * Complex.I) = _
  rw [mul_one, mul_comm]

variable {U : Set ℝ} {X Y : ℝ → ℝ → ℂ} {β V : ℝ → ℝ} {k t : ℝ}

section Twisted

variable (hU : IsOpen U) (hk : k ∈ U)
  (hXs : ∀ u ∈ U, ∀ s, ContDiffAt ℝ 2 (Function.uncurry X) (u, s))
  (hYs : ∀ u ∈ U, ∀ s, ContDiffAt ℝ 2 (Function.uncurry Y) (u, s))
  (hβ : DifferentiableAt ℝ β k)
  (hX : ∀ u ∈ U, ∀ s, HasDerivAt (X u)
    ((u : ℂ) * Y u s - (β u : ℂ) * Complex.I * X u s) s)
  (hY : ∀ u ∈ U, ∀ s, HasDerivAt (Y u)
    (-(↑(u + V s / u) : ℂ) * X u s - (β u : ℂ) * Complex.I * Y u s) s)

include hU hk hXs hYs hβ hX hY

/-- Differentiate the two twisted Hill equations in frequency and commute the partial derivatives. -/
theorem hasDerivAt_twisted_hill_frequency_derivatives (hk0 : k ≠ 0) :
    HasDerivAt (fun s => deriv (fun u => X u s) k)
      (Y k t + (k : ℂ) * deriv (fun u => Y u t) k -
        (↑(deriv β k : ℝ) : ℂ) * Complex.I * X k t -
        (β k : ℂ) * Complex.I * deriv (fun u => X u t) k) t ∧
    HasDerivAt (fun s => deriv (fun u => Y u s) k)
      (-(↑(1 - V t / k ^ 2 : ℝ) : ℂ) * X k t -
        (↑(k + V t / k) : ℂ) * deriv (fun u => X u t) k -
        (↑(deriv β k : ℝ) : ℂ) * Complex.I * Y k t -
        (β k : ℂ) * Complex.I * deriv (fun u => Y u t) k) t := by
  have hSlice (F : ℝ → ℝ → ℂ) (hf : ContDiffAt ℝ 2 (Function.uncurry F) (k, t)) :
      HasDerivAt (fun u => F u t) (deriv (fun u => F u t) k) k := by
    have hd := hf.differentiableAt (by decide)
    exact (hd.comp k
      ((hasDerivAt_id k).prodMk (hasDerivAt_const k t)).differentiableAt).hasDerivAt
  have hx := hSlice X (hXs k hk t)
  have hy := hSlice Y (hYs k hk t)
  have hId := hasDerivAt_id k
  have hTwist := (hasDerivAt_ofReal_current hβ.hasDerivAt).mul_const Complex.I
  have hPot : HasDerivAt (fun u => u + V t / u) (1 - V t / k ^ 2) k := by
    refine (hId.fun_add ((hasDerivAt_const k (V t)).fun_div hId hk0)).congr_deriv ?_
    simp only [id_eq, zero_mul, mul_one, zero_add, sub_eq_add_neg, neg_div]
  have hRightX := ((hasDerivAt_ofReal_current hId).fun_mul hy).fun_sub (hTwist.fun_mul hx)
  have hRightY := ((hasDerivAt_ofReal_current hPot).neg.fun_mul hx).fun_sub (hTwist.fun_mul hy)
  have hEqX : (fun u => deriv (X u) t) =ᶠ[𝓝 k]
      (fun u => (u : ℂ) * Y u t - (β u : ℂ) * Complex.I * X u t) :=
    Filter.mem_of_superset (hU.mem_nhds hk) fun u hu => (hX u hu t).deriv
  have hEqY : (fun u => deriv (Y u) t) =ᶠ[𝓝 k]
      (fun u => -(↑(u + V t / u) : ℂ) * X u t - (β u : ℂ) * Complex.I * Y u t) :=
    Filter.mem_of_superset (hU.mem_nhds hk) fun u hu => (hY u hu t).deriv
  constructor
  · refine (hasDerivAt_swap_partials hU hk hXs).congr_deriv ?_
    rw [hEqX.deriv_eq]
    calc
      _ = _ := hRightX.deriv
      _ = _ := by simp only [id_eq, Complex.ofReal_one, one_mul]; ring
  · refine (hasDerivAt_swap_partials hU hk hYs).congr_deriv ?_
    rw [hEqY.deriv_eq]
    calc
      _ = _ := hRightY.deriv
      _ = _ := by simp only [Pi.neg_apply]; ring

/-- The angle derivative of `R₊* J ∂ₖR₊` is the signed
Hill quadratic form times `i`, minus `i β'(k)`. -/
theorem hasDerivAt_twisted_hill_mixed_current (hk0 : k ≠ 0)
    (hCurrent : (conj (X k t) * Y k t).im = 1) :
    HasDerivAt (fun s => hillCurrentPairing (X k s) (Y k s)
      (deriv (fun u => X u s) k) (deriv (fun u => Y u s) k))
      (Complex.I * (↑((1 / 2) * ((1 - V t / k ^ 2) * ‖X k t‖ ^ 2 + ‖Y k t‖ ^ 2) : ℝ) -
        (↑(deriv β k : ℝ) : ℂ))) t := by
  obtain ⟨hxk, hyk⟩ := hasDerivAt_twisted_hill_frequency_derivatives
    hU hk hXs hYs hβ hX hY hk0 (t := t)
  have hx := hasDerivAt_conj_current (hX k hk t)
  have hy := hasDerivAt_conj_current (hY k hk t)
  unfold hillCurrentPairing
  refine (((hx.fun_mul hyk).sub (hy.fun_mul hxk)).div_const (2 * Complex.I)).congr_deriv ?_
  have hc := current_skew_product hCurrent
  apply (div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).2
  simp only [map_sub, map_neg, map_mul, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hβI :
      (↑(deriv β k : ℝ) : ℂ) * Complex.I * (conj (X k t) * Y k t - conj (Y k t) * X k t) =
        (↑(deriv β k : ℝ) : ℂ) * Complex.I * (2 * Complex.I) := by rw [hc]
  linear_combination -hβI -
    ((↑(1 - V t / k ^ 2 : ℝ) : ℂ) * (conj (X k t) * X k t) +
      conj (Y k t) * Y k t) * Complex.I_mul_I

/-- For a smooth periodic twisted Hill solution with unit current at angle zero,
the derivative of its Bloch phase equals the period average of the squared
position norm. The period may be any positive common period of the two components. -/
theorem deriv_bloch_phase_eq_average_norm_sq {T : ℝ} (hT : 0 < T) (hk0 : 0 < k)
    (hV : ContinuousOn V (Set.uIcc 0 T))
    (hPX : ∀ u ∈ U, Function.Periodic (X u) T)
    (hPY : ∀ u ∈ U, Function.Periodic (Y u) T)
    (hCurrent : (conj (X k 0) * Y k 0).im = 1) :
    deriv β k = (∫ s in 0..T, ‖X k s‖ ^ 2) / T := by
  -- Removing the twist preserves both squared norms and the cross product.
  let phase (s : ℝ) := Complex.exp ((↑(β k * s) : ℂ) * Complex.I)
  let x (s : ℝ) := phase s * X k s
  let y (s : ℝ) := phase s * Y k s
  have hx s : HasDerivAt x ((k : ℂ) * y s) s := by
    refine ((hasDerivAt_bloch_phase (β k) s).fun_mul (hX k hk s)).congr_deriv ?_
    dsimp [phase, y]
    ring
  have hy s : HasDerivAt y (-(↑(k + V s / k) : ℂ) * x s) s := by
    refine ((hasDerivAt_bloch_phase (β k) s).fun_mul (hY k hk s)).congr_deriv ?_
    dsimp [phase, x]
    ring
  have hPhaseNorm s : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hCross s : conj (x s) * y s = conj (X k s) * Y k s := by
    have hs : conj (phase s) * phase s = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hPhaseNorm]
      norm_num
    dsimp only [x, y]
    rw [map_mul, mul_mul_mul_comm, hs, one_mul]
  have hXNorm s : ‖x s‖ = ‖X k s‖ := by dsimp only [x]; rw [norm_mul, hPhaseNorm, one_mul]
  have hYNorm s : ‖y s‖ = ‖Y k s‖ := by dsimp only [y]; rw [norm_mul, hPhaseNorm, one_mul]
  have hCurrentAll s : (conj (X k s) * Y k s).im = 1 := by
    rw [← hCross s, hill_current_eq hx hy s 0, hCross 0, hCurrent]
  have hEndX u (hu : u ∈ U) : X u T = X u 0 := by
    simpa only [zero_add] using hPX u hu 0
  have hEndY u (hu : u ∈ U) : Y u T = Y u 0 := by
    simpa only [zero_add] using hPY u hu 0
  -- Periodicity on a neighborhood also matches the frequency derivatives.
  have hEndXNear : (fun u => X u T) =ᶠ[𝓝 k] (fun u => X u 0) :=
    Filter.mem_of_superset (hU.mem_nhds hk) fun u hu => hEndX u hu
  have hEndYNear : (fun u => Y u T) =ᶠ[𝓝 k] (fun u => Y u 0) :=
    Filter.mem_of_superset (hU.mem_nhds hk) fun u hu => hEndY u hu
  let mixed (s : ℝ) : ℝ := (hillCurrentPairing (X k s) (Y k s)
    (deriv (fun u => X u s) k) (deriv (fun u => Y u s) k)).im
  let signed (s : ℝ) : ℝ := (1 / 2) * ((1 - V s / k ^ 2) * ‖X k s‖ ^ 2 + ‖Y k s‖ ^ 2)
  have hMixedEnd : mixed T = mixed 0 := by
    dsimp only [mixed]
    rw [hEndX k hk, hEndY k hk, hEndXNear.deriv_eq, hEndYNear.deriv_eq]
  have hMixed s : HasDerivAt mixed (signed s - deriv β k) s := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_twisted_hill_mixed_current hU hk hXs hYs hβ hX hY hk0.ne' (hCurrentAll s))
    refine h.congr_deriv ?_
    change (Complex.I * ((signed s : ℂ) - (↑(deriv β k : ℝ) : ℂ))).im =
      signed s - deriv β k
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have hSigned : ContinuousOn signed (Set.uIcc 0 T) :=
    continuousOn_const.mul (((continuousOn_const.sub (hV.div_const _)).mul
      ((HasDerivAt.continuousOn fun s _ => hX k hk s).norm.pow 2)).add
      ((HasDerivAt.continuousOn fun s _ => hY k hk s).norm.pow 2))
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hMixed s) ((hSigned.sub continuousOn_const).intervalIntegrable)
  rw [hMixedEnd, sub_self, intervalIntegral.integral_sub hSigned.intervalIntegrable
    (continuous_const.intervalIntegrable 0 T), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hIntegral
  have hVirial := hill_signed_quadratic_integral hk0 hV (fun s _ => hx s)
    (fun s _ => hy s) (by rw [hCross, hCross, hEndX k hk, hEndY k hk])
  simp_rw [hXNorm, hYNorm] at hVirial
  change (∫ s in 0..T, signed s) = _ at hVirial
  rw [hVirial] at hIntegral
  apply (eq_div_iff hT.ne').2
  rw [mul_comm, ← sub_eq_zero]
  exact sub_eq_zero.mpr (sub_eq_zero.mp hIntegral).symm

end Twisted

end NLW
