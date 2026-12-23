module

public import NLW.Acoustic.VanishCloseLowActualData
public import NLW.Acoustic.VanishCloseLowActualPair

import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Scalar.AdjointGraphConvergence
import NLW.Scalar.LowCarrierPhysicalEvolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low equations of one displacement

Lemma 8.7. For the data of one displacement, the cut transforms `U` and `V` of the two amplitudes
solve the two low equations. The errors consist of the rate of the cutoff, the damping, the
commutators of the cutoff with the drift and the metric, and the source of lower order.

* `vanishCloseLowActualError₁`, `vanishCloseLowActualError₂`: the errors.
* `VanishCloseLowActualData.rows`: the two equations.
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

/-- The error of the first low equation. -/
@[expose] def vanishCloseLowActualError₁ (y₀ : Space) (p : ℕ) (P g χ : ℝ → ℝ) (A : ℝ → Space → Mat)
    (b : ℝ → Space → Space) (H θ : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (G : Fin 3 → Fin 3 → CT → ℝ)
    (W : CT → ℝ) (c δ : ℝ) (w : CT → ℂ) : FT → ℂ :=
  vanishCloseLowActualCutError y₀ (vanishCloseLowActualBand χ H) (vanishCloseLowActualBandRate δ χ H)
    (vanishCloseLowActualDrift b) (vanishCloseLowActualSquare A)
    (fun t ↦ ((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ))
    ((c + δ / 2 : ℝ) : ℂ) (𝓟 (vanishCloseLowActualFirst p P g H θ B c δ w)) (𝓟 w)
    (𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w))

/-- The error of the second low equation. -/
@[expose] def vanishCloseLowActualError₂ (y₀ : Space) (p : ℕ) (P g χ : ℝ → ℝ) (A : ℝ → Space → Mat)
    (b : ℝ → Space → Space) (H θ : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (G : Fin 3 → Fin 3 → CT → ℝ)
    (W : CT → ℝ) (c δ : ℝ) (w : CT → ℂ) : FT → ℂ :=
  vanishCloseLowActualCutError y₀ (vanishCloseLowActualBand χ H) (vanishCloseLowActualBandRate δ χ H)
    (vanishCloseLowActualDrift b) (vanishCloseLowActualSquare A)
    (fun t ↦ ((-(g (θ t) / smallHillEnergy p P g) : ℝ) : ℂ))
    ((c - δ / 2 : ℝ) : ℂ) (𝓟 (vanishCloseLowActualSecond p P g H θ B c δ w)) (𝓟 w)
    (𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w))

/-- A field with compact support in positive times vanishes near time zero and for large times. -/
theorem exists_vanishCloseLowActual_times {w : CT → ℂ} (hc : HasCompactSupport w)
    (hs : ∀ x ∈ tsupport w, 0 < x.1) :
    ∃ a₀ R : ℝ, 0 < a₀ ∧ 0 < R ∧ ∀ t, t ≤ a₀ ∨ R ≤ t → ∀ y, (t, y) ∉ tsupport w := by
  rcases (tsupport w).eq_empty_or_nonempty with he | hne
  · exact ⟨1, 1, one_pos, one_pos, fun t _ y ↦ by rw [he]; exact notMem_empty _⟩
  obtain ⟨x, hx, hmin⟩ := hc.isCompact.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨z, hz, hmax⟩ := hc.isCompact.exists_isMaxOn hne continuous_fst.continuousOn
  refine ⟨x.1 / 2, z.1 + 1, half_pos (hs x hx), by linarith only [hs z hz], fun t ht y hy ↦ ?_⟩
  have h₁ : x.1 ≤ t := hmin hy
  have h₂ : t ≤ z.1 := hmax hy
  have h₃ := hs x hx
  rcases ht with ht | ht <;> linarith only [h₁, h₂, h₃, ht]

section Rows

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ ε Λ₁ Λ₀ : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

local notation "cf" => vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ
local notation "u₁" => vanishCloseLowActualFirst p P g H θ B c δ w
local notation "u₂" => vanishCloseLowActualSecond p P g H θ B c δ w

/-- The transforms of the displacement and of the source vanish at every time whose slice misses the
support of `w`. -/
theorem vanishCloseLowActualSource_eq_zero {t : ℝ} (ht : ∀ y, (t, y) ∉ tsupport w) (ξ : Space) :
    𝓟 w (t, ξ) = 0 ∧ 𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) (t, ξ) = 0 := by
  have hw (y : Fin 3 → ℝ) : w (t, y) = 0 := image_eq_zero_of_notMem_tsupport (ht y)
  refine ⟨physicalCarrierAngularProfile_eq_zero hw ξ, physicalCarrierAngularProfile_eq_zero
    (fun y ↦ ?_) ξ⟩
  have hsub : tsupport (vanishCloseLowActualResidual p P H θ B G W c w) ⊆ tsupport w :=
    tsupport_scalarShiftedOperator_subset _ _ _ _ _
  rw [vanishCloseLowActualSource, hw, image_eq_zero_of_notMem_tsupport fun h ↦ ht y (hsub h),
    smul_zero, sub_zero]

namespace VanishCloseLowActualData

/-- The two amplitudes are smooth with support in the support of the displacement. -/
theorem amplitudes (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε) :
    (ContDiff ℝ ∞ u₁ ∧ tsupport u₁ ⊆ tsupport w) ∧ ContDiff ℝ ∞ u₂ ∧ tsupport u₂ ⊆ tsupport w := by
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  exact physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH
    (fun t ↦ (h.geometry.scale_pos t).ne') hθ h.drift_smooth h.smooth

/-- The displacement in terms of the amplitudes on the Fourier side. -/
theorem displacement (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε) (x : FT) :
    𝓟 w x = (g (θ x.1) : ℂ) * 𝓟 u₁ x +
      ((H x.1 * (oscillatorAlpha p * P (θ x.1)) : ℝ) : ℂ) * 𝓟 u₂ x := by
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  have huc : HasCompactSupport u₁ := h.compact.of_isClosed_subset (isClosed_tsupport _) hus
  have hvc : HasCompactSupport u₂ := h.compact.of_isClosed_subset (isClosed_tsupport _) hvs
  let k₁ (t : ℝ) : ℂ := (g (θ t) : ℂ)
  let k₂ (t : ℝ) : ℂ := ((H t * (oscillatorAlpha p * P (θ t)) : ℝ) : ℂ)
  have hk₁ : Continuous k₁ := Complex.continuous_ofReal.comp (hgc.comp hθ.continuous)
  have hk₂ : Continuous k₂ := Complex.continuous_ofReal.comp
    (hH.continuous.mul (continuous_const.mul (hPc.comp hθ.continuous)))
  have he : w = fun y : CT ↦ k₁ y.1 * u₁ y + k₂ y.1 * u₂ y := by
    funext y
    have h₁ := physical_carrier_displacement (b := B) (c := c) (δ := δ) (w := w) (H := H) (θ := θ)
      hp ho hP hg h₀ (fun t ↦ (h.geometry.scale_pos t).ne') y
    dsimp only at h₁
    rw [Complex.real_smul, Complex.real_smul] at h₁
    exact h₁
  have h₂ : 𝓟 w x = 𝓟 (fun y : CT ↦ k₁ y.1 * u₁ y + k₂ y.1 * u₂ y) x := congrArg (𝓟 · x) he
  have h₃ : Continuous (fun y : CT ↦ k₁ y.1 * u₁ y) ∧ HasCompactSupport fun y : CT ↦ k₁ y.1 * u₁ y :=
    ⟨(hk₁.comp continuous_fst).mul hu.continuous, huc.mul_left⟩
  have h₄ : Continuous (fun y : CT ↦ k₂ y.1 * u₂ y) ∧ HasCompactSupport fun y : CT ↦ k₂ y.1 * u₂ y :=
    ⟨(hk₂.comp continuous_fst).mul hv.continuous, hvc.mul_left⟩
  rw [h₂, physicalCarrierAngularProfile_add h₃.1 h₃.2 h₄.1 h₄.2,
    physicalCarrierAngularProfile_smul k₁, physicalCarrierAngularProfile_smul k₂]

/-- The coefficients of the pair recombine to the displacement. -/
theorem combination (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε) (x : FT) :
    cf 0 x.1 * vanishCloseLowActualCarrier χ H u₁ x + cf 1 x.1 * vanishCloseLowActualCarrier χ H u₂ x =
        ((H x.1 * (oscillatorAlpha p * P (θ x.1) / smallHillEnergy p P g) : ℝ) : ℂ) *
          (vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 w x) ∧
      cf 2 x.1 * vanishCloseLowActualCarrier χ H u₁ x + cf 3 x.1 * vanishCloseLowActualCarrier χ H u₂ x =
        -((-(g (θ x.1) / smallHillEnergy p P g) : ℝ) : ℂ) *
          (vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 w x) := by
  by_cases ht : 0 < x.1
  · rw [h.displacement hp ho hP hg h₀ x]
    simp only [vanishCloseLowActualCoefficient, ite_eq_left ht, vanishCloseLowActualCarrier,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    constructor <;> ring
  · have h₁ : 𝓟 w x = 0 := (vanishCloseLowActualSource_eq_zero (p := p) (P := P) (H := H) (θ := θ)
      (B := B) (G := G) (W := W) (c := c) (δ := δ) (t := x.1) (fun y hy ↦ ht (h.start _ hy)) x.2).1
    simp only [vanishCloseLowActualCoefficient, ite_eq_right ht, h₁, zero_mul, mul_zero, add_zero, and_self]

/-- The two low equations. -/
theorem rows (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε) (x : FT) :
    let U := vanishCloseLowActualCarrier χ H u₁
    let V := vanishCloseLowActualCarrier χ H u₂
    vanishCloseLowActualCarrierRate δ χ H u₁ x =
        -Complex.I * Op y₀ (vanishCloseLowActualDrift b) U x + V x +
          Op y₀ (vanishCloseLowActualSquare A) (fun x ↦ cf 0 x.1 * U x + cf 1 x.1 * V x) x +
            vanishCloseLowActualError₁ y₀ p P g χ A b H θ B G W c δ w x ∧
      vanishCloseLowActualCarrierRate δ χ H u₂ x =
        -Complex.I * Op y₀ (vanishCloseLowActualDrift b) V x -
          Op y₀ (vanishCloseLowActualSquare A) (fun x ↦ cf 2 x.1 * U x + cf 3 x.1 * V x) x +
            vanishCloseLowActualError₂ y₀ p P g χ A b H θ B G W c δ w x := by
  intro U V
  obtain ⟨h₁, h₂⟩ := physicalCarrierAngularProfile_rows (c := c) hK hy₀ hp ho hP hg h₀ h.geometry
    h.drift_smooth h.drift_eq (contDiff_vanishCloseLowActual_metric h.geometry h.metric_eq)
    h.metric_eq h.symmetric h.potential_continuous h.smooth h.compact x
  have h₃ := vanishCloseLowActualOp_smul
    (fun t ↦ vanishCloseLowActualAmp y₀ (vanishCloseLowActualSquare A t))
    (fun t ↦ ((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ))
    (fun x ↦ vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 w x) x
  have h₄ := vanishCloseLowActualOp_smul
    (fun t ↦ vanishCloseLowActualAmp y₀ (vanishCloseLowActualSquare A t))
    (fun t ↦ -((-(g (θ t) / smallHillEnergy p P g) : ℝ) : ℂ))
    (fun x ↦ vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 w x) x
  change Op y₀ (vanishCloseLowActualSquare A) _ x = _ * Op y₀ (vanishCloseLowActualSquare A) _ x at h₃ h₄
  have hU : vanishCloseLowActualCarrier χ H u₁ =
    fun x ↦ vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 u₁ x := rfl
  have hV : vanishCloseLowActualCarrier χ H u₂ =
    fun x ↦ vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 u₂ x := rfl
  have h₅ := fun x ↦ (h.combination (χ := χ) hp ho hP hg h₀ x).1
  have h₆ := fun x ↦ (h.combination (χ := χ) hp ho hP hg h₀ x).2
  constructor
  · rw [funext h₅, h₃]
    dsimp only [vanishCloseLowActualCarrierRate, vanishCloseLowActualError₁,
      vanishCloseLowActualCutError, U, V]
    rw [h₁, hU, hV]
    ring
  · rw [funext h₆, h₄]
    dsimp only [vanishCloseLowActualCarrierRate, vanishCloseLowActualError₂,
      vanishCloseLowActualCutError, U, V]
    rw [h₂, hV]
    push_cast
    ring

end VanishCloseLowActualData

end Rows

end NLW
