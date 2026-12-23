module

public import NLW.Acoustic.VanishCloseLowActualQuantize
public import NLW.Scalar.PhysicalCarrierClosure

import all NLW.Acoustic.VanishCloseLowActualQuantize
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The carrier system on the Fourier side

Lemma 8.7. The amplitudes `(u, v)` of a smooth compactly supported displacement solve a first order
system in the position. Its spatial Fourier transform is exact: the drift and the square of the
metric root are Weyl operators, and the remaining source is a multiplication of the displacement and
the residual.

* `vanishCloseLowActualFirst`, `vanishCloseLowActualSecond`: the two amplitudes.
* `vanishCloseLowActualSource`: the source of lower order.
* `physicalCarrierAngularProfile_rows`: the two rows on the Fourier side.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "𝓟" => physicalCarrierAngularProfile

/-- The first amplitude `u` of the displacement `w`. -/
@[expose] def vanishCloseLowActualFirst (p : ℕ) (P g H θ : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (c δ : ℝ)
    (w : CT → ℂ) (x : CT) : ℂ := (physicalCarrierAmplitudes p P g H θ B c δ w x).1

/-- The second amplitude `v` of the displacement `w`. -/
@[expose] def vanishCloseLowActualSecond (p : ℕ) (P g H θ : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (c δ : ℝ)
    (w : CT → ℂ) (x : CT) : ℂ := (physicalCarrierAmplitudes p P g H θ B c δ w x).2

/-- The residual of the shifted equation with the rapid and the slow potential. -/
@[expose] def vanishCloseLowActualResidual (p : ℕ) (P H θ : ℝ → ℝ) (B : Fin 3 → CT → ℝ)
    (G : Fin 3 → Fin 3 → CT → ℝ) (W : CT → ℝ) (c : ℝ) (w : CT → ℂ) : CT → ℂ :=
  scalarShiftedOperator B G
    (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W x) c w

/-- The source of lower order in both rows. -/
@[expose] def vanishCloseLowActualSource (p : ℕ) (P H θ : ℝ → ℝ) (B : Fin 3 → CT → ℝ)
    (G : Fin 3 → Fin 3 → CT → ℝ) (W : CT → ℝ) (c δ : ℝ) (w : CT → ℂ) (x : CT) : ℂ :=
  (W x + δ ^ 2 / 4 - 1 + vanishCloseLowActualHessian G x / 4) • w x -
    vanishCloseLowActualResidual p P H θ B G W c w x

section Scale

variable {H θ : ℝ → ℝ} {δ : ℝ}

/-- The scale and the angle are smooth. -/
theorem contDiff_vanishCloseLowActual_scale (hH : ∀ t, HasDerivAt H (-δ * H t) t) :
    ContDiff ℝ ∞ H := by
  have h₁ (t : ℝ) : HasDerivAt (fun s ↦ H s * Real.exp (δ * s)) 0 t := by
    have h₂ : HasDerivAt (fun s : ℝ ↦ Real.exp (δ * s)) (Real.exp (δ * t) * (δ * 1)) t :=
      ((hasDerivAt_id t).const_mul δ).exp
    refine ((hH t).mul h₂).congr_deriv ?_
    ring
  have h₃ (t : ℝ) : H t = H 0 * Real.exp (-(δ * t)) := by
    have h := is_const_of_deriv_eq_zero (fun t ↦ (h₁ t).differentiableAt) (fun t ↦ (h₁ t).deriv) t 0
    rw [mul_zero, Real.exp_zero, mul_one] at h
    rw [← h, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [show H = fun t ↦ H 0 * Real.exp (-(δ * t)) from funext h₃]
  fun_prop

theorem contDiff_vanishCloseLowActual_angle (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ t, 0 < H t)
    (hθ : ∀ t, HasDerivAt θ (H t)⁻¹ t) : ContDiff ℝ ∞ θ := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hθ t).differentiableAt, ?_⟩
  rw [show deriv θ = fun t ↦ (H t)⁻¹ from funext fun t ↦ (hθ t).deriv]
  exact hH.inv fun t ↦ (hH₀ t).ne'

end Scale

section Source

variable {p : ℕ} {P H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ}
  {c δ : ℝ} {w : CT → ℂ}

theorem continuous_vanishCloseLowActualHessian (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) :
    Continuous (vanishCloseLowActualHessian G) := by
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have h₁ : ContDiff ℝ ∞ fun y ↦ fderiv ℝ (G i j) y (scalarSpatialDirection j) :=
    ((hG i j).fderiv_right (by simp)).clm_apply contDiff_const
  exact ((h₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

/-- The residual of a smooth compactly supported displacement is continuous with compact support. -/
theorem continuous_vanishCloseLowActualResidual (hP : Continuous P) (hH : Continuous H)
    (hH₀ : ∀ t, 0 < H t) (hθ : Continuous θ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) (hW : Continuous W) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    Continuous (vanishCloseLowActualResidual p P H θ B G W c w) ∧
      HasCompactSupport (vanishCloseLowActualResidual p P H θ B G W c w) := by
  have hA {u : CT → ℂ} (hu : IsTest u) : IsTest (scalarTransport B u + c • u) :=
    (isTest_transport hB hu).add (hu.const_smul c)
  have h₁ := (hA (hA ⟨hw, hc⟩)).add (isTest_divergence hG ⟨hw, hc⟩)
  have h₂ : Continuous fun x : CT ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W x := by
    have h₃ : Continuous fun x : CT ↦ (H x.1)⁻¹ :=
      (hH.comp continuous_fst).inv₀ fun x ↦ (hH₀ _).ne'
    have h₄ : Continuous fun x : CT ↦ P (θ x.1) := hP.comp (hθ.comp continuous_fst)
    exact ((h₃.pow 2).mul (continuous_const.mul (h₄.pow _))).add hW
  exact ⟨h₁.1.continuous.add (h₂.smul hw.continuous), h₁.2.add hc.smul_left⟩

/-- The source of a smooth compactly supported displacement is continuous with compact support. -/
theorem continuous_vanishCloseLowActualSource (hP : Continuous P) (hH : Continuous H)
    (hH₀ : ∀ t, 0 < H t) (hθ : Continuous θ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) (hW : Continuous W) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    Continuous (vanishCloseLowActualSource p P H θ B G W c δ w) ∧
      HasCompactSupport (vanishCloseLowActualSource p P H θ B G W c δ w) := by
  obtain ⟨h₁, h₂⟩ := continuous_vanishCloseLowActualResidual (p := p) (c := c) hP hH hH₀ hθ hB hG hW
    hw hc
  have h₃ := continuous_vanishCloseLowActualHessian hG
  let k (x : CT) : ℝ := W x + δ ^ 2 / 4 - 1 + vanishCloseLowActualHessian G x / 4
  have h₄ : Continuous k :=
    ((hW.add continuous_const).sub continuous_const).add (h₃.div_const 4)
  have h₅ : Continuous fun x ↦ k x • w x := h₄.smul hw.continuous
  have h₆ : HasCompactSupport fun x ↦ k x • w x := hc.smul_left (f := k)
  have he : vanishCloseLowActualSource p P H θ B G W c δ w =
    fun x ↦ k x • w x - vanishCloseLowActualResidual p P H θ B G W c w x := rfl
  rw [he]
  exact ⟨h₅.sub h₁, h₆.sub h₂⟩

end Source

section Rows

variable {K : Set Space} {y₀ : Space} {κ D δ c : ℝ} {p : ℕ} {P g H θ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

private theorem profile_combination {d u v R S : CT → ℂ} {k : ℝ → ℝ} (hk : Continuous k) (a : ℂ)
    (hd : Continuous d ∧ HasCompactSupport d) (hu : Continuous u ∧ HasCompactSupport u)
    (hv : Continuous v ∧ HasCompactSupport v) (hR : Continuous R ∧ HasCompactSupport R)
    (hS : Continuous S ∧ HasCompactSupport S) (x : FT) :
    𝓟 (fun y ↦ ((-1) * d y + a * u y) + (v y + (k y.1 : ℂ) * (R y + S y))) x =
      ((-1) * 𝓟 d x + a * 𝓟 u x) + (𝓟 v x + (k x.1 : ℂ) * (𝓟 R x + 𝓟 S x)) := by
  have hk' : Continuous fun y : CT ↦ (k y.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hk.comp continuous_fst)
  have h₁ : Continuous (fun y ↦ (-1) * d y) ∧ HasCompactSupport fun y ↦ (-1) * d y :=
    ⟨continuous_const.mul hd.1, hd.2.mul_left⟩
  have h₂ : Continuous (fun y ↦ a * u y) ∧ HasCompactSupport fun y ↦ a * u y :=
    ⟨continuous_const.mul hu.1, hu.2.mul_left⟩
  have h₃ : Continuous (fun y ↦ R y + S y) ∧ HasCompactSupport fun y ↦ R y + S y :=
    ⟨hR.1.add hS.1, hR.2.add hS.2⟩
  have h₄ : Continuous (fun y ↦ (k y.1 : ℂ) * (R y + S y)) ∧
      HasCompactSupport fun y ↦ (k y.1 : ℂ) * (R y + S y) := ⟨hk'.mul h₃.1, h₃.2.mul_left⟩
  have h₅ : Continuous (fun y ↦ (-1) * d y + a * u y) ∧
      HasCompactSupport fun y ↦ (-1) * d y + a * u y := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  have h₆ : Continuous (fun y ↦ v y + (k y.1 : ℂ) * (R y + S y)) ∧
      HasCompactSupport fun y ↦ v y + (k y.1 : ℂ) * (R y + S y) :=
    ⟨hv.1.add h₄.1, hv.2.add h₄.2⟩
  rw [physicalCarrierAngularProfile_add h₅.1 h₅.2 h₆.1 h₆.2,
    physicalCarrierAngularProfile_add h₁.1 h₁.2 h₂.1 h₂.2,
    physicalCarrierAngularProfile_add hv.1 hv.2 h₄.1 h₄.2,
    physicalCarrierAngularProfile_smul (fun _ ↦ -1), physicalCarrierAngularProfile_smul (fun _ ↦ a),
    physicalCarrierAngularProfile_smul (fun t ↦ (k t : ℂ)),
    physicalCarrierAngularProfile_add hR.1 hR.2 hS.1 hS.2]

/-- The rows of the amplitudes on the Fourier side. -/
theorem physicalCarrierAngularProfile_rows (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBb : ∀ i (y : CT), B i y = b y.1 (WithLp.toLp 2 y.2) i) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (hGA : ∀ i j (y : CT), G i j y = A y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i)
    (hsym : ∀ i j, G i j = G j i) (hW : Continuous W) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (x : FT) :
    let u := vanishCloseLowActualFirst p P g H θ B c δ w
    let v := vanishCloseLowActualSecond p P g H θ B c δ w
    let F := Op y₀ (vanishCloseLowActualSquare A) (𝓟 w) x +
      𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) x
    𝓟 (scalarTimeDeriv u) x = -Complex.I * Op y₀ (vanishCloseLowActualDrift b) (𝓟 u) x -
        ((c + δ / 2 : ℝ) : ℂ) * 𝓟 u x + 𝓟 v x +
          ((H x.1 * (oscillatorAlpha p * P (θ x.1) / smallHillEnergy p P g) : ℝ) : ℂ) * F ∧
      𝓟 (scalarTimeDeriv v) x = -Complex.I * Op y₀ (vanishCloseLowActualDrift b) (𝓟 v) x -
        ((c - δ / 2 : ℝ) : ℂ) * 𝓟 v x -
          ((g (θ x.1) / smallHillEnergy p P g : ℝ) : ℂ) * F := by
  intro u v F
  have hH := contDiff_vanishCloseLowActual_scale h.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.scale_pos h.hasDerivAt_angle
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  obtain ⟨⟨hu', hus⟩, ⟨hv', hvs⟩⟩ := physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP
    hg hH (fun t ↦ (h.scale_pos t).ne') hθ hB hw
  have hu : ContDiff ℝ ∞ u := hu'
  have hv : ContDiff ℝ ∞ v := hv'
  have huc : HasCompactSupport u := hc.of_isClosed_subset (isClosed_tsupport _) hus
  have hvc : HasCompactSupport v := hc.of_isClosed_subset (isClosed_tsupport _) hvs
  obtain ⟨h₁, h₂⟩ := physical_carrier_system (m := G) (W := W) (c := c) (w := w) hp ho hP hg h₀ hH
    (fun t ↦ (h.scale_pos t).ne') h.hasDerivAt_scale hθ h.hasDerivAt_angle hB hw
  let R (y : CT) : ℂ := w y + (scalarDivergenceOperator G w y -
    (1 / 4 : ℝ) • (vanishCloseLowActualHessian G y • w y))
  have hdiv := isTest_divergence hG ⟨hw, hc⟩
  have hR₁ : Continuous (fun y ↦ scalarDivergenceOperator G w y -
      (1 / 4 : ℝ) • (vanishCloseLowActualHessian G y • w y)) ∧ HasCompactSupport (fun y ↦
        scalarDivergenceOperator G w y - (1 / 4 : ℝ) • (vanishCloseLowActualHessian G y • w y)) :=
    ⟨hdiv.1.continuous.sub (((continuous_vanishCloseLowActualHessian hG).smul
      hw.continuous).const_smul (1 / 4 : ℝ)), hdiv.2.sub
        ((hc.smul_left (f := vanishCloseLowActualHessian G)).smul_left (f := fun _ ↦ (1 / 4 : ℝ)))⟩
  have hR : Continuous R ∧ HasCompactSupport R := ⟨hw.continuous.add hR₁.1, hc.add hR₁.2⟩
  have hS := continuous_vanishCloseLowActualSource (p := p) (c := c) (δ := δ) hPc hH.continuous
    h.scale_pos hθ.continuous hB hG hW hw hc
  have hF : 𝓟 R x + 𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) x = F := by
    rw [physicalCarrierAngularProfile_add hw.continuous hc hR₁.1 hR₁.2,
      ← vanishCloseLowActualSymbolOp_square hK hy₀ h.metric hG hGA hsym hw hc]
  have hdr {s : CT → ℂ} (hs : ContDiff ℝ ∞ s) (hsc : HasCompactSupport s) :
      (-1) * 𝓟 (rowsDrift B s) x = -Complex.I * Op y₀ (vanishCloseLowActualDrift b) (𝓟 s) x := by
    rw [vanishCloseLowActualSymbolOp_drift hK hy₀ h.drift hB hBb hs hsc]
    linear_combination (-𝓟 (rowsDrift B s) x) * Complex.I_mul_I
  have hds {s : CT → ℂ} (hs : ContDiff ℝ ∞ s) (hsc : HasCompactSupport s) :
      Continuous (rowsDrift B s) ∧ HasCompactSupport (rowsDrift B s) :=
    ⟨(isTest_rowsDrift hB hs hsc).1.continuous, (isTest_rowsDrift hB hs hsc).2⟩
  have hrhs (y : CT) : scalarDivergenceOperator G w y + (W y + δ ^ 2 / 4) • w y -
      vanishCloseLowActualResidual p P H θ B G W c w y =
        R y + vanishCloseLowActualSource p P H θ B G W c δ w y := by
    simp only [R, vanishCloseLowActualSource]
    module
  constructor
  · have hk : Continuous fun t ↦ H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) :=
      hH.continuous.mul ((continuous_const.mul (hPc.comp hθ.continuous)).div_const _)
    have he : scalarTimeDeriv u = fun y ↦ ((-1) * rowsDrift B u y +
        (-((c + δ / 2 : ℝ) : ℂ)) * u y) + (v y +
          ((H y.1 * (oscillatorAlpha p * P (θ y.1) / smallHillEnergy p P g) : ℝ) : ℂ) *
            (R y + vanishCloseLowActualSource p P H θ B G W c δ w y)) := by
      funext y
      have h₃ := congrFun h₁ y
      rw [scalarTransport_eq_rowsDrift] at h₃
      change scalarTimeDeriv u y + rowsDrift B u y + (c + δ / 2) • u y = v y +
        (H y.1 * (oscillatorAlpha p * P (θ y.1) / smallHillEnergy p P g)) •
          (scalarDivergenceOperator G w y + (W y + δ ^ 2 / 4) • w y -
            vanishCloseLowActualResidual p P H θ B G W c w y) at h₃
      rw [hrhs, Complex.real_smul, Complex.real_smul] at h₃
      linear_combination h₃
    rw [he, profile_combination hk _ (hds hu huc) ⟨hu.continuous, huc⟩ ⟨hv.continuous, hvc⟩ hR hS,
      hF, hdr hu huc]
    ring
  · have hk : Continuous fun t ↦ -(g (θ t) / smallHillEnergy p P g) :=
      ((hgc.comp hθ.continuous).div_const _).neg
    have he : scalarTimeDeriv v = fun y ↦ ((-1) * rowsDrift B v y +
        (-((c - δ / 2 : ℝ) : ℂ)) * v y) + (0 * v y +
          ((-(g (θ y.1) / smallHillEnergy p P g) : ℝ) : ℂ) *
            (R y + vanishCloseLowActualSource p P H θ B G W c δ w y)) := by
      funext y
      have h₃ := congrFun h₂ y
      rw [scalarTransport_eq_rowsDrift] at h₃
      change scalarTimeDeriv v y + rowsDrift B v y + (c - δ / 2) • v y =
        (-(g (θ y.1) / smallHillEnergy p P g)) •
          (scalarDivergenceOperator G w y + (W y + δ ^ 2 / 4) • w y -
            vanishCloseLowActualResidual p P H θ B G W c w y) at h₃
      rw [hrhs, Complex.real_smul, Complex.real_smul] at h₃
      linear_combination h₃
    have h₀' : 𝓟 (fun y ↦ 0 * v y) x = 0 := by
      rw [physicalCarrierAngularProfile_smul (fun _ ↦ 0), zero_mul]
    have hz : Continuous (fun y ↦ 0 * v y) ∧ HasCompactSupport fun y ↦ 0 * v y :=
      ⟨continuous_const.mul hv.continuous, hvc.mul_left⟩
    rw [he, profile_combination hk _ (hds hv hvc) ⟨hv.continuous, hvc⟩ hz hR hS, hF, hdr hv hvc, h₀']
    push_cast
    ring

end Rows

end NLW
