module

public import NLW.Acoustic.SeedTrialOpFarOperator
public import NLW.Acoustic.SeedTrialOpPhase
public import NLW.Acoustic.SeedTrialOpShift
import NLW.Acoustic.SeedTrialOpAction
import NLW.Radial.DirectionalLinearTransfer
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.ScaleLimit
import NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction of the base at the angles of the outer representation

Proof of Lemma 6.2, the change of the unknown (5.2). Let `A₀(x, Θ, y)` be the correction of the
radial background as a function of the angles of the potential `G`, with derivatives of size `ε ^
(3/2)`. After the translation of the angles by the phase of the radial background it satisfies the
conditions of the outer prescription: the derivatives are polynomially bounded, and `∂_κ G^app` is
bounded below by a power of `ε`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

variable {q : JoinedParams}

theorem seedTrialOpShift_mem_smallPeriodic (Ω : ℝ × ℝ) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) {u : Smooth}
    (hu : u ∈ smallPeriodic) : seedTrialOpShift Ω s hs u ∈ smallPeriodic := by
  intro i z
  have h₁ : seedTrialOpShiftPoint Ω s (z + smallTorusUnit i) = seedTrialOpShiftPoint Ω s z + smallTorusUnit i := by
    have h₀ : (z + smallTorusUnit i).1 = z.1 := add_zero _
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (z + smallTorusUnit i).2.1 + s (z + smallTorusUnit i).1 • Ω = z.2.1 + s z.1 • Ω + (smallTorusUnit i).2.1
    rw [h₀]
    exact add_right_comm _ _ _
  change (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s (z + smallTorusUnit i)) = _
  rw [h₁]
  exact hu i _

/-- The field `ε ∂_κ` at fixed angles of `G` is `∂_x` before the translation. -/
theorem seedTrialOpHat_shift {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) (u : Smooth) (w : Outer) :
    (seedTrialOpHat q none (seedTrialOpShift q.Ω (seedTrialOpFarPhase q) (contDiff_seedTrialOpFarPhase hq) u) :
      Outer → ℝ) w = (joinedSmoothRadial u : Outer → ℝ) (seedTrialOpShiftPoint q.Ω (seedTrialOpFarPhase q) w) := by
  have hs := contDiff_seedTrialOpFarPhase hq
  have hs' : ContDiff ℝ ∞ (deriv (seedTrialOpFarPhase q)) := (contDiff_infty_iff_deriv.1 hs).2
  have ht : seedTrialOpTurnField q = joinedSmoothRadialFunction (deriv (seedTrialOpFarPhase q)) hs' := by
    refine Subtype.ext (funext fun z => ?_)
    change q.α * (seedTrialOpRadialOf _ : Outer → ℝ) z = deriv (seedTrialOpFarPhase q) z.1
    rw [coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarTurn hq), deriv_seedTrialOpFarPhase hq]
  have h₁ : q.outerField (some none) (seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hs u) =
      seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hs
        (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) u + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) u) := by
    rw [q.outerField_time_apply, seedTrialOpShift_letter, seedTrialOpShift_letter, map_add, map_smul, map_smul]
  have h₂ : seedTrialOpHat q none (seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hs u) =
      seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hs (joinedSmoothRadial u) := by
    rw [seedTrialOpHat_none, h₁, ht]
    change joinedSmoothRadial (seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hs u) - _ = _
    rw [seedTrialOpShift_radial q.Ω hs u q.S hs', add_sub_cancel_right]
  rw [h₂]
  rfl

/-- The powers of `ε` in the lower bound of the slope of the base. -/
private theorem eventually_powers (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    C * ε ^ (3 / 2 : ℝ) ≤ 1 ∧ 8 * (C * ε ^ (1 / 2 : ℝ)) ≤ (radialCut ε)⁻¹ ∧ ε ≤ 1 / 4 ∧ ε ≤ (radialCut ε)⁻¹ := by
  have hlim {r : ℝ} (hr : 0 < r) (D : ℝ) : Tendsto (fun ε : ℝ => D * ε ^ r) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := ((Real.continuousAt_rpow_const 0 r (.inr hr.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul D
    rwa [Real.zero_rpow hr.ne', mul_zero] at h₁
  filter_upwards [self_mem_nhdsWithin, (hlim (show (0 : ℝ) < 3 / 2 by norm_num) C).eventually_le_const one_pos,
    (hlim (show (0 : ℝ) < 15 / 32 by norm_num) (8 * C)).eventually_le_const one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε h₁ h₂ h₃
  have hε : 0 < ε := hε
  have hK : (radialCut ε)⁻¹ = ε ^ (1 / 32 : ℝ) := by
    rw [radialCut, ← Real.rpow_neg hε.le]
    norm_num
  have h₄ : 0 < ε ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hε _
  refine ⟨h₁, ?_, h₃.2.le, ?_⟩
  · have h₅ : ε ^ (1 / 2 : ℝ) = ε ^ (15 / 32 : ℝ) * ε ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_add hε]
      norm_num
    have h₆ := mul_le_mul_of_nonneg_right h₂ h₄.le
    rw [hK, h₅]
    linarith only [h₆, show 8 * (C * (ε ^ (15 / 32 : ℝ) * ε ^ (1 / 32 : ℝ))) =
      8 * C * ε ^ (15 / 32 : ℝ) * ε ^ (1 / 32 : ℝ) by ring]
  · rw [hK]
    simpa using Real.rpow_le_rpow_of_exponent_ge hε (h₃.2.le.trans (by norm_num)) (show (1 / 32 : ℝ) ≤ 1 by norm_num)

/-- Proof of Lemma 6.2, the change of the unknown (5.2): the correction of the radial background
after the translation of the angles. Let `A₀` be a smooth periodic function whose derivatives of
order at most `m + 1` on the unit sphere are at most `C ε ^ (3/2)`. For all small `ε` the function
`A(x, Θ, y) = A₀(x, Θ - (H_b / ε) Ω, y)` satisfies the conditions of the outer prescription of order
`m + 1`. The exponent `a` depends only on `m`, and `C` is given before `ε`. -/
theorem exists_eventually_seedTrialOpCorrection (m : ℕ) : ∃ a ≥ 2, ∀ ℓ Ω₀ C : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A₀ : Smooth, A₀ ∈ smallPeriodic →
          (∀ w : Outer, ‖w.2.2‖ = 1 → q.orderJet w (m + 1) A₀ ≤ C * ε ^ (3 / 2 : ℝ)) →
          ∃ A : Smooth, SeedTrialOpCorrection (m + 1) a q A ∧ ∀ w : Outer, 17 / 20 ≤ 1 + q.ε * w.1 →
            1 + q.ε * w.1 ≤ q.K → (A : Outer → ℝ) w =
              (A₀ : Outer → ℝ) (w.1, w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, w.2.2) := by
  obtain ⟨c₁, h₁⟩ := exists_orderJet_shift_le (m + 1)
  obtain ⟨c₂, h₂⟩ := exists_seedTrialOpFarPhase_jetLe (m + 1)
  refine ⟨c₁ + 2, by omega, fun ℓ Ω₀ C hℓ => ?_⟩
  filter_upwards [eventually_joinedLinearOrderSmall 0 (2 * Ω₀) hℓ, eventually_seedTrialOpFar (m + 2) hℓ,
    eventually_joinedActual_rounding hℓ, eventually_rounded_radial_scale_le_pow hℓ c₂, eventually_powers C]
    with ε hsm hfar hround hpow hεC p hp hpε q hε hq hα hΩ A₀ hA₀ hjet
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hs := hsm p hp hpε q hε hq hα hΩ'
  have hf : SeedTrialOpFarAll (m + 1 + 1) q := hfar p hp hpε q hε hq hα
  obtain ⟨hα₀, -, hr, -⟩ := hround p hp hpε
  have hαM := hpow _ hα₀ hr
  rw [← hα] at hαM
  subst hε
  obtain ⟨hC₁, hC₂, hε₄, hεK⟩ := hεC
  have hε := q.eps_pos
  have hrange := hs.range
  have h4 := hs.trialOp_four_le
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hη : q.α * q.ε⁻¹ ^ c₂ ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hαM (pow_nonneg hε.le _)
  have hph := contDiff_seedTrialOpFarPhase hf
  have hpt (w : Outer) (hw : ‖w.2.2‖ = 1) : ‖(seedTrialOpShiftPoint q.Ω (seedTrialOpFarPhase q) w).2.2‖ = 1 := hw
  refine ⟨seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hph A₀,
    ⟨seedTrialOpShift_mem_smallPeriodic q.Ω hph hA₀, fun w hw => ?_, fun w hw => ?_⟩, fun w hw₁ hw₂ => ?_⟩
  · have hin : SeedTrialOpFarIn (m + 1 + 1) q w.1 := ⟨hf, by linarith only [hw.lower], hw.upper⟩
    have hspot : SeedTrialOpSpot q w :=
      ⟨h4, by linarith only [hrange.four_le_S], hs.omega.trans hs.omega_le, hw.norm⟩
    have hb := h₁ hspot hph ((h₂ q w.1 hin).mono hη) A₀
    refine hb.trans ((mul_le_mul_of_nonneg_left ((hjet _ (hpt w hw.norm)).trans hC₁) (pow_nonneg h0 _)).trans ?_)
    rw [mul_one]
    exact pow_le_pow_right₀ h1 (by omega)
  · have hx : SeedTrialOpFar (m + 1 + 1) q w.1 :=
      hf w.1 (by linarith only [hw.lower]) (by linarith only [hw.upper, q.K_pos])
    have hd : |(joinedSmoothRadial A₀ : Outer → ℝ) (seedTrialOpShiftPoint q.Ω (seedTrialOpFarPhase q) w)| ≤
        C * q.ε ^ (3 / 2 : ℝ) :=
      ((smallJet_field_le (joinedLinearPoint _) (joinedLinearOrderLetter q.S) 0 none A₀).trans
        (smallJet_mono _ _ (by omega) A₀)).trans (hjet _ (hpt w hw.norm))
    have hfirst : 2 * seedTrialOpFirstAt q (seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hph A₀) w none =
        seedTrialOpFarRatio q w.1 + 2 * (q.ε⁻¹ *
          (joinedSmoothRadial A₀ : Outer → ℝ) (seedTrialOpShiftPoint q.Ω (seedTrialOpFarPhase q) w)) := by
      rw [← seedTrialOpHat_shift hf]
      rw [seedTrialOpFirstAt, seedTrialOpShellFirst, ite_eq_left rfl]
      change 2 * (1 / 2 * (seedTrialOpRadialOf _ : Outer → ℝ) w + _) = _
      rw [coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio (m + 1)) hf),
        seedTrialOpFarCut_eq_one hw.lower hw.upper, one_mul, mul_add, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
      rfl
    have hsqrt : q.ε⁻¹ * q.ε ^ (3 / 2 : ℝ) = q.ε ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one, inv_mul_cancel_left₀ hε.ne']
    have hd₂ : -(C * q.ε ^ (1 / 2 : ℝ)) ≤ q.ε⁻¹ *
        (joinedSmoothRadial A₀ : Outer → ℝ) (seedTrialOpShiftPoint q.Ω (seedTrialOpFarPhase q) w) := by
      have h₅ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hd) h0
      rw [← hsqrt]
      linarith only [h₅, show q.ε⁻¹ * -(C * q.ε ^ (3 / 2 : ℝ)) = -(C * (q.ε⁻¹ * q.ε ^ (3 / 2 : ℝ))) by ring]
    have hR : 1 / 2 * (radialCut q.ε)⁻¹ ≤ seedTrialOpFarRatio q w.1 := by
      refine le_trans ?_ hx.ratio_ge
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hx.height_pos hw.upper) (by norm_num)
    have hlow : 1 / 4 * q.ε ≤
        2 * seedTrialOpFirstAt q (seedTrialOpShift q.Ω (seedTrialOpFarPhase q) hph A₀) w none := by
      rw [hfirst]
      linarith only [hd₂, hR, hC₂, hεK]
    have h₆ : 1 ≤ q.ε⁻¹ ^ 2 * (1 / 4 * q.ε) := by
      have h₇ : q.ε⁻¹ ^ 2 * (1 / 4 * q.ε) = 1 / 4 * (q.ε⁻¹ * (q.ε⁻¹ * q.ε)) := by ring
      rw [h₇, inv_mul_cancel₀ hε.ne', mul_one]
      linarith only [h4]
    exact (h₆.trans (mul_le_mul_of_nonneg_left hlow (pow_nonneg h0 2))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (by linarith only [hlow, hε]))
  · rw [← seedTrialOpFarPhase_eq hf hw₁ hw₂]
    rfl

end NLW
