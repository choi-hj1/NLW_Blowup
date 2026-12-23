module

public import NLW.Angular.IncidentJets
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Angular.BurgersMean
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # The outgoing Burgers flow

The spatial translation and the angular characteristic displacement are obtained
by integrating the time-dependent coefficients from time one. Inversion of the
angular characteristic gives the solution on the open subcritical set.
-/

public section

open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial translation accumulated from time one. -/
@[expose] noncomputable def outgoingTranslation (v : ℝ → E) (t : ℝ) : E :=
  ∫ s in (1 : ℝ)..t, v s

/-- The multiplicative amplitude factor for `q_t = a q`, normalized at time one. -/
@[expose] noncomputable def outgoingDamping (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (1 : ℝ)..t, a s)

/-- The angular displacement per unit initial value, accumulated from time one. -/
@[expose] noncomputable def outgoingDisplacement (a c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..t, c s * outgoingDamping a s

/-- The points at which the angular characteristic map has strictly positive Jacobian. -/
@[expose] def outgoingFlowSubcritical (v : ℝ → E) (a c : ℝ → ℝ) (A : E → ℝ) :
    Set (ℝ × E × ℝ) :=
  {p | |outgoingDisplacement a c p.1 * A (p.2.1 - outgoingTranslation v p.1)| < 1}

/-- The outgoing wave given by the cosine profile at the translated spatial footpoint. -/
@[expose] noncomputable def outgoingFlow (v : ℝ → E) (a c : ℝ → ℝ) (A : E → ℝ)
    (p : ℝ × E × ℝ) : ℝ :=
  let amp := A (p.2.1 - outgoingTranslation v p.1)
  (outgoingDamping a p.1 * amp) *
    burgCosProfile (outgoingDisplacement a c p.1 * amp, p.2.2)

/-- The amplitude factor is strictly positive. -/
theorem outgoingDamping_pos (a : ℝ → ℝ) (t : ℝ) : 0 < outgoingDamping a t :=
  Real.exp_pos _

/-- A nonnegative linear coefficient gives an amplitude factor at most one
when evolving backwards from time one. -/
theorem outgoingDamping_le_one {a : ℝ → ℝ} {t : ℝ} (ht : t ≤ 1)
    (ha : ∀ s ∈ Set.Icc t 1, 0 ≤ a s) : outgoingDamping a t ≤ 1 := by
  have h : (∫ s in (1 : ℝ)..t, a s) ≤ 0 := by
    rw [intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht ha)
  simpa only [outgoingDamping, Real.exp_zero] using Real.exp_le_exp.mpr h

section Calculus

variable [CompleteSpace E]

private theorem contDiff_interval_integral {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (t₀ : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ s in t₀..t, f s) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hf.continuous.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt, ?_⟩
  have h : deriv (fun t => ∫ s in t₀..t, f s) = f :=
    funext fun t => (hf.continuous.integral_hasStrictDerivAt t₀ t).hasDerivAt.deriv
  rw [h]
  exact hf

/-- The translation has the given velocity. -/
theorem hasDerivAt_outgoingTranslation {v : ℝ → E} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (outgoingTranslation v) (v t) t :=
  (hv.integral_hasStrictDerivAt 1 t).hasDerivAt

/-- The amplitude factor solves its scalar linear equation. -/
theorem hasDerivAt_outgoingDamping {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (outgoingDamping a) (outgoingDamping a t * a t) t :=
  (ha.integral_hasStrictDerivAt 1 t).hasDerivAt.exp

/-- The displacement rate is the Burgers coefficient times the amplitude factor. -/
theorem hasDerivAt_outgoingDisplacement {a c : ℝ → ℝ} (ha : Continuous a)
    (hc : Continuous c) (t : ℝ) :
    HasDerivAt (outgoingDisplacement a c) (c t * outgoingDamping a t) t := by
  have hdamp : Continuous (outgoingDamping a) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_outgoingDamping ha s).continuousAt
  exact ((hc.mul hdamp).integral_hasStrictDerivAt 1 t).hasDerivAt

/-- A smooth velocity gives a smooth spatial translation. -/
theorem contDiff_outgoingTranslation {v : ℝ → E} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (outgoingTranslation v) :=
  contDiff_interval_integral hv 1

/-- A smooth linear coefficient gives a smooth amplitude factor. -/
theorem contDiff_outgoingDamping {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (outgoingDamping a) :=
  (contDiff_interval_integral ha 1).exp

/-- Smooth scalar coefficients give a smooth angular displacement. -/
theorem contDiff_outgoingDisplacement {a c : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (outgoingDisplacement a c) :=
  contDiff_interval_integral (hc.mul (contDiff_outgoingDamping ha)) 1

end Calculus

/-- The outgoing wave takes the prescribed cosine data at time one. -/
@[simp] theorem outgoingFlow_one (v : ℝ → E) (a c : ℝ → ℝ) (A : E → ℝ) (y : E)
    (θ : ℝ) : outgoingFlow v a c A (1, y, θ) = A y * Real.cos θ := by
  have hθ : burgInverse (0, θ) = θ := by
    simpa only [zero_mul, add_zero] using burg_inverse_spec 0 θ
  simp only [outgoingFlow, outgoingTranslation, outgoingDamping, outgoingDisplacement,
    intervalIntegral.integral_same, sub_zero, Real.exp_zero, one_mul, zero_mul,
    burgCosProfile, hθ]

/-- Every point at the initial time lies in the subcritical set. -/
@[simp] theorem mem_outgoingFlowSubcritical_one (v : ℝ → E) (a c : ℝ → ℝ) (A : E → ℝ)
    (y : E) (θ : ℝ) : (1, y, θ) ∈ outgoingFlowSubcritical v a c A := by
  simp [outgoingFlowSubcritical, outgoingDisplacement]

section Smooth

variable [CompleteSpace E] {v : ℝ → E} {a c : ℝ → ℝ} {A : E → ℝ}

/-- The set of subcritical space-time-angle points is open for smooth data and coefficients. -/
theorem isOpen_outgoingFlowSubcritical (hv : ContDiff ℝ ∞ v) (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A) :
    IsOpen (outgoingFlowSubcritical v a c A) := by
  have hfoot : Continuous (fun p : ℝ × E × ℝ => p.2.1 - outgoingTranslation v p.1) :=
    (continuous_fst.comp continuous_snd).sub
      ((contDiff_outgoingTranslation hv).continuous.comp continuous_fst)
  exact isOpen_lt
    ((((contDiff_outgoingDisplacement ha hc).continuous.comp continuous_fst).mul
      (hA.continuous.comp hfoot)).abs) continuous_const

/-- The outgoing wave is jointly smooth at every subcritical point. -/
theorem contDiffAt_outgoingFlow (hv : ContDiff ℝ ∞ v) (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A) {p : ℝ × E × ℝ}
    (hp : p ∈ outgoingFlowSubcritical v a c A) :
    ContDiffAt ℝ ∞ (outgoingFlow v a c A) p := by
  have hfoot : ContDiffAt ℝ ∞
      (fun q : ℝ × E × ℝ => q.2.1 - outgoingTranslation v q.1) p :=
    contDiffAt_snd.fst.sub ((contDiff_outgoingTranslation hv).contDiffAt.comp p contDiffAt_fst)
  have hamp := hA.contDiffAt.comp p hfoot
  have hdisp := (contDiff_outgoingDisplacement ha hc).contDiffAt.comp p contDiffAt_fst
  have hprofile := (contDiffAt_burgCosProfile (p :=
    (outgoingDisplacement a c p.1 * A (p.2.1 - outgoingTranslation v p.1), p.2.2)) hp).comp p
    ((hdisp.mul hamp).prodMk contDiffAt_snd.snd)
  have hdamp := (contDiff_outgoingDamping ha).contDiffAt.comp p contDiffAt_fst
  exact (hdamp.mul hamp).mul hprofile

/-- The outgoing wave is smooth on the open subcritical set. -/
theorem contDiffOn_outgoingFlow (hv : ContDiff ℝ ∞ v) (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (outgoingFlow v a c A) (outgoingFlowSubcritical v a c A) :=
  fun _ hp => (contDiffAt_outgoingFlow hv ha hc hA hp).contDiffWithinAt

/-- The derivative along the outgoing characteristic equals the linear amplitude rate. -/
theorem fderiv_outgoingFlow_apply_characteristic (hv : ContDiff ℝ ∞ v)
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A)
    {p : ℝ × E × ℝ} (hp : p ∈ outgoingFlowSubcritical v a c A) :
    fderiv ℝ (outgoingFlow v a c A) p
      (1, v p.1, c p.1 * outgoingFlow v a c A p) =
        a p.1 * outgoingFlow v a c A p := by
  let y₀ := p.2.1 - outgoingTranslation v p.1
  let θ₀ := burgInverse (outgoingDisplacement a c p.1 * A y₀, p.2.2)
  let path (s : ℝ) : ℝ × E × ℝ :=
    (s, y₀ + outgoingTranslation v s, θ₀ + (outgoingDisplacement a c s * A y₀) * Real.cos θ₀)
  have hpath_at : path p.1 = p := by
    have hangle : θ₀ + (outgoingDisplacement a c p.1 * A y₀) * Real.cos θ₀ = p.2.2 :=
      burg_inverse_spec _ _
    simp only [path, hangle, y₀, sub_add_cancel, Prod.mk.eta]
  have hangle : HasDerivAt
      (fun s => θ₀ + (outgoingDisplacement a c s * A y₀) * Real.cos θ₀)
      (c p.1 * outgoingFlow v a c A p) p.1 := by
    have hs := hasDerivAt_outgoingDisplacement ha.continuous hc.continuous p.1
    refine (((hs.mul_const (A y₀)).mul_const (Real.cos θ₀)).const_add θ₀).congr_deriv ?_
    change c p.1 * outgoingDamping a p.1 * A y₀ * Real.cos θ₀ =
      c p.1 * (outgoingDamping a p.1 * A y₀ * Real.cos θ₀)
    ring
  have hpath : HasDerivAt path (1, v p.1, c p.1 * outgoingFlow v a c A p) p.1 :=
    (hasDerivAt_id' p.1).prodMk
      (((hasDerivAt_outgoingTranslation hv.continuous p.1).const_add y₀).prodMk hangle)
  have hcont : ContinuousAt (fun s => |outgoingDisplacement a c s * A y₀|) p.1 :=
    ((contDiff_outgoingDisplacement ha hc).continuous.continuousAt.mul continuousAt_const).abs
  have hstrip : ∀ᶠ s in 𝓝 p.1, |outgoingDisplacement a c s * A y₀| < 1 :=
    hcont.eventually_lt continuousAt_const hp
  have hwave : outgoingFlow v a c A ∘ path =ᶠ[𝓝 p.1]
      (fun s => outgoingDamping a s * A y₀ * Real.cos θ₀) := by
    filter_upwards [hstrip] with s hs
    simp only [Function.comp_apply, path, outgoingFlow, add_sub_cancel_right, burgCosProfile,
      burg_inverse_left hs]
  have hrhs : HasDerivAt (fun s => outgoingDamping a s * A y₀ * Real.cos θ₀)
      (a p.1 * outgoingFlow v a c A p) p.1 := by
    refine (((hasDerivAt_outgoingDamping ha.continuous p.1).mul_const (A y₀)).mul_const
      (Real.cos θ₀)).congr_deriv ?_
    change outgoingDamping a p.1 * a p.1 * A y₀ * Real.cos θ₀ =
      a p.1 * (outgoingDamping a p.1 * A y₀ * Real.cos θ₀)
    ring
  have hdiff := (contDiffAt_outgoingFlow hv ha hc hA hp).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hpath hpath_at.symm).unique
    (hrhs.congr_of_eventuallyEq hwave)

/-- The outgoing wave solves `q_t + v · ∂_y q - a q + c q ∂_θ q = 0` before crossing.
The spatial term is the Fréchet derivative in direction `(0, v t, 0)`. -/
theorem outgoingFlow_pde (hv : ContDiff ℝ ∞ v) (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (hA : ContDiff ℝ ∞ A) {t θ : ℝ} {y : E}
    (hp : (t, y, θ) ∈ outgoingFlowSubcritical v a c A) :
    deriv (fun s => outgoingFlow v a c A (s, y, θ)) t +
        fderiv ℝ (outgoingFlow v a c A) (t, y, θ) (0, v t, 0) -
        a t * outgoingFlow v a c A (t, y, θ) +
        c t * outgoingFlow v a c A (t, y, θ) *
          deriv (fun z => outgoingFlow v a c A (t, y, z)) θ = 0 := by
  let q := outgoingFlow v a c A
  have hdiff := (contDiffAt_outgoingFlow hv ha hc hA hp).differentiableAt (by simp)
  have ht : HasDerivAt (fun s : ℝ => (s, y, θ)) (1, 0, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (y, θ))
  have hz : HasDerivAt (fun z : ℝ => (t, y, z)) (0, 0, 1) θ :=
    (hasDerivAt_const θ t).prodMk ((hasDerivAt_const θ y).prodMk (hasDerivAt_id' θ))
  have ht' := (hdiff.hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hz' := (hdiff.hasFDerivAt.comp_hasDerivAt θ hz).deriv
  change deriv (fun s => q (s, y, θ)) t = _ at ht'
  change deriv (fun z => q (t, y, z)) θ = _ at hz'
  have hsum : (1, v t, c t * q (t, y, θ)) =
      ((1, 0, 0) : ℝ × E × ℝ) + (0, v t, 0) + (c t * q (t, y, θ)) • (0, 0, 1) := by
    simp
  have h := fderiv_outgoingFlow_apply_characteristic hv ha hc hA hp
  change fderiv ℝ q (t, y, θ) (1, v t, c t * q (t, y, θ)) = a t * q (t, y, θ) at h
  rw [hsum, map_add, map_add, map_smul, smul_eq_mul, ← ht', ← hz'] at h
  change deriv (fun s => q (s, y, θ)) t + fderiv ℝ q (t, y, θ) (0, v t, 0) -
    a t * q (t, y, θ) + c t * q (t, y, θ) * deriv (fun z => q (t, y, z)) θ = 0
  rw [sub_add_eq_add_sub, h, sub_self]

end Smooth

section Angular

variable {v : ℝ → E} {a c : ℝ → ℝ} {A : E → ℝ} {t θ : ℝ} {y : E}

/-- The outgoing profile is periodic with period `2π` in the angle. -/
theorem periodic_outgoingFlow (hp : (t, y, θ) ∈ outgoingFlowSubcritical v a c A) :
    Function.Periodic (fun z => outgoingFlow v a c A (t, y, z)) (2 * Real.pi) := by
  intro z
  exact congrArg (fun u => (outgoingDamping a t * A (y - outgoingTranslation v t)) * u)
    (periodic_burgCosProfile hp z)

/-- The outgoing profile has zero integral over an angular period. -/
theorem integral_outgoingFlow_eq_zero (hp : (t, y, θ) ∈ outgoingFlowSubcritical v a c A) :
    (∫ z in (0 : ℝ)..2 * Real.pi, outgoingFlow v a c A (t, y, z)) = 0 := by
  simp only [outgoingFlow, burgCosProfile, intervalIntegral.integral_const_mul,
    integral_cos_burg_inverse_eq_zero hp, mul_zero]

/-- The magnitude of the wave is bounded by the damped footpoint amplitude. -/
theorem abs_outgoingFlow_le :
    |outgoingFlow v a c A (t, y, θ)| ≤ outgoingDamping a t * |A (y - outgoingTranslation v t)| := by
  simp only [outgoingFlow, abs_mul, abs_of_pos (outgoingDamping_pos a t)]
  exact mul_le_of_le_one_right (mul_nonneg (outgoingDamping_pos a t).le (abs_nonneg _))
    (Real.abs_cos_le_one _)

/-- The angle derivative is bounded by the damped amplitude divided by the
lower bound on the angular characteristic Jacobian. -/
theorem abs_deriv_outgoingFlow_angle_le (hp : (t, y, θ) ∈ outgoingFlowSubcritical v a c A) :
    |deriv (fun z => outgoingFlow v a c A (t, y, z)) θ| ≤
      (outgoingDamping a t * |A (y - outgoingTranslation v t)|) /
        (1 - |outgoingDisplacement a c t * A (y - outgoingTranslation v t)|) := by
  let amp := A (y - outgoingTranslation v t)
  let k := outgoingDisplacement a c t * amp
  let z₀ := burgInverse (k, θ)
  have hk : |k| < 1 := hp
  have hderiv := ((hasDerivAt_burg_inverse_angle hk θ).cos.const_mul
    (outgoingDamping a t * amp)).deriv
  change deriv (fun z => outgoingFlow v a c A (t, y, z)) θ =
    outgoingDamping a t * amp * (-Real.sin z₀ * (1 / (1 - k * Real.sin z₀))) at hderiv
  have hden : 1 - |k| ≤ 1 - k * Real.sin z₀ := by
    apply sub_le_sub_left _ 1
    calc
      k * Real.sin z₀ ≤ |k * Real.sin z₀| := le_abs_self _
      _ ≤ |k| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hpos : 0 < 1 - |k| := sub_pos.mpr hk
  have hpos' : 0 < 1 - k * Real.sin z₀ := hpos.trans_le hden
  have hdamp := outgoingDamping_pos a t
  rw [hderiv, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hdamp,
    abs_of_pos (one_div_pos.mpr hpos')]
  change outgoingDamping a t * |amp| * (|Real.sin z₀| * (1 / (1 - k * Real.sin z₀))) ≤
    outgoingDamping a t * |amp| / (1 - |k|)
  rw [div_eq_mul_one_div (outgoingDamping a t * |amp|)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hdamp.le (abs_nonneg _))
  exact (mul_le_of_le_one_left (one_div_nonneg.mpr hpos'.le) (Real.abs_sin_le_one _)).trans
    (one_div_le_one_div_of_le hpos hden)

end Angular

end NLW
