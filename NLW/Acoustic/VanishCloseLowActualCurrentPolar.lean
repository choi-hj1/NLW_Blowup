module

public import NLW.Acoustic.VanishCloseLowActualRatio
public import NLW.Scalar.WeylLpExtraction

import NLW.Acoustic.VanishCloseLowActualCoordinate
import NLW.Acoustic.VanishCloseLowActualTransform
import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairing of a velocity with the position component

Step 4 of the proof of Lemma 8.11. The current is the imaginary part of the pairing of the velocity
with the position component `Op(λ) w`. In the pairing this component can be replaced, up to a small
error, by `Op(λ / ⟨ξ⟩)` applied to the field `⟨ξ⟩ ŵ`, and the imaginary part of a sesquilinear form
is a combination of the quadratic forms of three polarizations.

* `exists_lowActual_velocity_ratio_le`: the reduction to the field `⟨ξ⟩ ŵ`.
* `two_mul_im_vanishCloseLowActualInner`: the polarization identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {K : Set Space} {y₀ : Space} {κ D M : ℝ}

/-- The position component is `Op(λ / ⟨ξ⟩)` of the field `⟨ξ⟩ ŵ` up to the `L²` norm of `w`. -/
private theorem exists_position_sub_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ {A : ℝ → Space → Mat} {w : CT → ℂ} {ε : ℝ},
      VanishCloseLowActualField K y₀ D A → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      ContDiff ℝ ∞ w → HasCompactSupport w → Le 0 (𝓟 w) ε →
      VanishCloseLowActualSymbol K y₀ 0 M (vanishCloseLowActualRatio A) ∧
      Le 0 (fun s ↦ Op y₀ (vanishCloseLowActualRatio A) (vanishCloseLowActualBracket w) s -
        vanishCloseLowActualPosition y₀ A w s) (C * ε) := by
  obtain ⟨M₁, hM₁, hl⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M₂, hM₂, hj, hj'⟩ := exists_lowActual_bracket_symbols K y₀
  have hM₃ : 0 ≤ 2 ^ 14 * (M₁ * M₂) := by positivity
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := 0) (add_nonneg hM₂ hM₃) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, C₁, hM₃, hC₁, fun {A w ε} hA hE hw hc hε ↦ ?_⟩
  have hq : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (M₁ * M₂)) (vanishCloseLowActualRatio A) := by
    have h₁ := (hl hA hE).mul hj'
    rwa [add_neg_cancel] at h₁
  refine ⟨hq, ?_⟩
  have hzO : Op y₀ (fun _ _ ξ ↦ (J ξ : ℂ)) (𝓟 w) = vanishCloseLowActualBracket w :=
    funext fun x ↦ vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ ξ ↦ (J ξ : ℂ)) (𝓟 w) x
  have hprod : (fun t y ξ ↦ vanishCloseLowActualRatio A t y ξ * (J ξ : ℂ)) =
      vanishCloseLowActualLength A := by
    funext t y ξ
    change _ * (((J ξ)⁻¹ : ℝ) : ℂ) * (J ξ : ℂ) = _
    rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (japaneseBracket_pos ξ).ne',
      Complex.ofReal_one, mul_one]
  have h₁ := hcomp (hq.mono (le_add_of_nonneg_left hM₂)) (hj.mono (le_add_of_nonneg_right hM₃))
    (physicalCarrierAngularProfile_decay hw hc) hε
  rw [hzO] at h₁
  simp only [hprod] at h₁
  exact h₁

/-- Step 4 of the proof of Lemma 8.11: the form of a symbol `a` of order zero in a field `v` and in
the position component of a displacement `w` is the form of `a λ / ⟨ξ⟩` in `v` and in the field `⟨ξ⟩
ŵ`, up to the products of the bounds and of the small norms. -/
theorem exists_lowActual_velocity_ratio_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ → Space → Mat} {w : CT → ℂ} {a : Sym} {v : FT → ℂ} {N ε : ℝ},
      VanishCloseLowActualField K y₀ D A → (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) →
      ContDiff ℝ ∞ w → HasCompactSupport w → Le 1 (𝓟 w) N → Le 0 (𝓟 w) ε →
      VanishCloseLowActualSymbol K y₀ 0 M a → VanishCloseLowActualBounded v → Le 0 v N →
      Le (-1) v ε → ‖⟪Op y₀ a v, vanishCloseLowActualPosition y₀ A w⟫ₗ -
        ⟪Op y₀ (fun t y ξ ↦ vanishCloseLowActualRatio A t y ξ * a t y ξ) v,
          vanishCloseLowActualBracket w⟫ₗ‖ ≤ C * (ε * N) := by
  obtain ⟨M₁, C₁, hM₁, hC₁, hpos⟩ := exists_position_sub_le (D := D) hK hy₀ hκ
  have hM' : 0 ≤ M + M₁ := add_nonneg hM hM₁
  obtain ⟨C₂, hC₂, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM'
    (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_lowActual_symbol_comp_bounded_le hK hy₀ (j := 0) (k := 0)
    (r := 0) (r' := -1) hM' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, hop'⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
    (show 0 ≤ 2 ^ 14 * (M₁ * M) by positivity) (by norm_num) (by norm_num)
  refine ⟨C₂ * C₁ + C₃, by positivity, fun {A w a v N ε} hA hE hw hc hN hε ha hvb hv hv₁ ↦ ?_⟩
  let q := vanishCloseLowActualRatio A
  let x := vanishCloseLowActualPosition y₀ A w
  let z := vanishCloseLowActualBracket w
  let y := Op y₀ q z
  obtain ⟨hq, hxy⟩ := hpos hA hE hw hc hε
  have hz' {u : FT → ℂ} {C : ℝ} (h : Le 0 u C) : Le (-0) u C := by rwa [neg_zero]
  have ha' := ha.mono (le_add_of_nonneg_right hM₁ : M ≤ M + M₁)
  have hq' := hq.mono (le_add_of_nonneg_left hM : M₁ ≤ M + M₁)
  obtain ⟨hzb, hz₀, -⟩ := lowActual_bracket_le hw hc hN hε
  have hav := hop ha' hv
  have hy : Le 0 y (C₂ * N) := hop hq' hz₀
  have hqr : (fun t y ξ ↦ conj (q t y ξ)) = q := by
    funext t y ξ
    simp only [q, vanishCloseLowActualRatio, vanishCloseLowActualLength, map_mul, Complex.conj_ofReal]
  -- the error of the position component
  have h₁ : ⟪Op y₀ a v, x⟫ₗ = ⟪Op y₀ a v, y⟫ₗ - ⟪Op y₀ a v, fun s ↦ y s - x s⟫ₗ := by
    have hx : Le 0 x (C₂ * N + C₁ * ε) := by
      refine (congrArg (Le 0 · _) (funext fun s ↦ ?_)).mp (hy.sub hxy)
      exact sub_sub_cancel _ _
    rw [vanishCloseLowActualInner_sub_right hav (hz' hy) (hz' hx), sub_sub_cancel]
  -- the operator of the ratio on the other side
  have h₂ : ⟪Op y₀ a v, y⟫ₗ = ⟪Op y₀ q (Op y₀ a v), z⟫ₗ := by
    rw [hq.inner_op hK hy₀ hav hz₀, hqr]
  have h₃ := hcomp hq' ha' hvb hv₁
  have hqa : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (M₁ * M)) fun t y ξ ↦ q t y ξ * a t y ξ := by
    have h := hq.mul ha
    rwa [add_zero] at h
  have h₄ := vanishCloseLowActualInner_sub_left (hop hq' hav) (hop' hqa hv) (hz' hz₀)
  have h₅ := norm_vanishCloseLowActualInner_le h₃ (hz' hz₀)
  have h₆ := norm_vanishCloseLowActualInner_le hav (hz' hxy)
  have h₇ : ⟪Op y₀ a v, x⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ q t y ξ * a t y ξ) v, z⟫ₗ =
      ⟪fun s ↦ Op y₀ q (Op y₀ a v) s - Op y₀ (fun t y ξ ↦ q t y ξ * a t y ξ) v s, z⟫ₗ -
        ⟪Op y₀ a v, fun s ↦ y s - x s⟫ₗ := by
    rw [h₁, h₂, h₄]
    ring
  change ‖⟪Op y₀ a v, x⟫ₗ - ⟪Op y₀ (fun t y ξ ↦ q t y ξ * a t y ξ) v, z⟫ₗ‖ ≤ _
  rw [h₇]
  refine (norm_sub_le _ _).trans ((add_le_add h₅ h₆).trans_eq ?_)
  ring

/-- Step 4 of the proof of Lemma 8.11: for a real symbol the imaginary part of the sesquilinear form
is a combination of the quadratic forms of the polarizations. -/
theorem two_mul_im_vanishCloseLowActualInner (hK : IsCompact K) (hy₀ : y₀ ∉ K) {a : Sym}
    (ha : VanishCloseLowActualSymbol K y₀ 0 M a) (har : ∀ t y ξ, conj (a t y ξ) = a t y ξ)
    {u v : FT → ℂ} {N N' : ℝ} (hub : VanishCloseLowActualBounded u) (hvb : VanishCloseLowActualBounded v)
    (hu : Le 0 u N) (hv : Le 0 v N') :
    2 * (⟪Op y₀ a v, u⟫ₗ).im =
      (⟪Op y₀ a (weylLpPolarization u v 3), weylLpPolarization u v 3⟫ₗ).re -
        (⟪Op y₀ a (weylLpPolarization u v 0), weylLpPolarization u v 0⟫ₗ).re -
          (⟪Op y₀ a (weylLpPolarization u v 1), weylLpPolarization u v 1⟫ₗ).re := by
  obtain ⟨C, hC, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) ha.nonneg
    (by norm_num) (by norm_num)
  have hz' {u : FT → ℂ} {C : ℝ} (h : Le 0 u C) : Le (-0) u C := by rwa [neg_zero]
  let v' : FT → ℂ := fun x ↦ -Complex.I * v x
  let s := ⟪Op y₀ a v, u⟫ₗ
  have hv' : Le 0 v' (1 * N') := hv.mul (c := fun _ ↦ -Complex.I) measurable_const zero_le_one
    fun _ _ ↦ by rw [norm_neg, Complex.norm_I]
  have hvb' : VanishCloseLowActualBounded v' :=
    hvb.smul (c := fun _ : ℝ ↦ -Complex.I) measurable_const
  have hOv : Op y₀ a v' = fun x ↦ -Complex.I * Op y₀ a v x :=
    funext fun x ↦ vanishCloseLowActualOp_smul _ (fun _ ↦ -Complex.I) v x
  have hO : Op y₀ a (fun x ↦ u x + v' x) = fun x ↦ Op y₀ a u x + Op y₀ a v' x :=
    funext fun x ↦ ha.op_add hK hy₀ (by norm_num) hub hvb' x
  have hau := hop ha hu
  have hav := hop ha hv'
  have h₁ := vanishCloseLowActualInner_add_left hau hav (hz' (hu.add hv'))
  have h₂ := vanishCloseLowActualInner_add_right hau (hz' hu) (hz' hv')
  have h₃ := vanishCloseLowActualInner_add_right hav (hz' hu) (hz' hv')
  have h₄ : ⟪Op y₀ a v', v'⟫ₗ = ⟪Op y₀ a v, v⟫ₗ := by
    rw [hOv]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change -Complex.I * Op y₀ a v x * conj (-Complex.I * v x) = Op y₀ a v x * conj (v x)
    rw [map_mul, map_neg, Complex.conj_I]
    linear_combination -(Op y₀ a v x * conj (v x)) * Complex.I_mul_I
  have h₅ : ⟪Op y₀ a v', u⟫ₗ = -Complex.I * s := by
    rw [hOv]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_const_mul (-Complex.I)
      fun x ↦ Op y₀ a v x * conj (u x))
    exact mul_assoc _ _ _
  have h₆ : ⟪Op y₀ a u, v'⟫ₗ = Complex.I * conj s := by
    have h₇ : ⟪Op y₀ a u, v⟫ₗ = conj s := by
      rw [ha.inner_op hK hy₀ hu hv, conj_vanishCloseLowActualInner]
      refine congrArg (fun a : Sym ↦ ⟪u, Op y₀ a v⟫ₗ) ?_
      funext t y ξ
      exact har t y ξ
    rw [← h₇]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_const_mul Complex.I
      fun x ↦ Op y₀ a u x * conj (v x))
    change Op y₀ a u x * conj (-Complex.I * v x) = Complex.I * (Op y₀ a u x * conj (v x))
    rw [map_mul, map_neg, Complex.conj_I]
    ring
  have h₈ : ⟪Op y₀ a (fun x ↦ u x + v' x), fun x ↦ u x + v' x⟫ₗ =
      ⟪Op y₀ a u, u⟫ₗ + Complex.I * conj s + (-Complex.I * s + ⟪Op y₀ a v, v⟫ₗ) := by
    rw [hO, h₁, h₂, h₃, h₄, h₅, h₆]
  change 2 * s.im = (⟪Op y₀ a (fun x ↦ u x + v' x), fun x ↦ u x + v' x⟫ₗ).re - (⟪Op y₀ a u, u⟫ₗ).re -
    (⟪Op y₀ a v, v⟫ₗ).re
  rw [h₈]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

end NLW
