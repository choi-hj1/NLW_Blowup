module

public import NLW.Acoustic.SeedTrialOpFarSmall
public import NLW.Acoustic.SeedTrialOpOuterOnly
public import NLW.Acoustic.SeedTrialOpPhase
public import NLW.Acoustic.SeedTrialOpShift
import NLW.Acoustic.SeedTrialOpFarPeriodic
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearDefsTame
import NLW.Radial.ScaleLimit
import NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient at the angles of the two representations

Proof of Lemma 6.2, the change of the unknown (5.2). The large coefficient `P₁ = χ (1 / R_b - 1 /
R^app)` of the linear theory is a function of the angles of the potential `G`, and the coefficient
`seedTrialOpWave` of the trial operator is the same function of the angles of `F`, which are
translated by the phase `-H_b / ε`. The operator `∂_x ((seedTrialOpWave
- P₁) ∂_x)` is a small operator with the bound `ε ^ (-C) α`. The derivatives of `P₁` are needed
through two more orders.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- The relation of the large coefficient `P₁` with the coefficient `seedTrialOpWave` of the trial operator with
the base correction `A`, and the bounds of the derivatives of `P₁` of order at most `m`. Only values and
derivatives on the unit sphere enter, except for the support and the periodicity. -/
structure SeedTrialOpWaveBase (m a : ℕ) (q : JoinedParams) (A P₁ : Smooth) : Prop where
  periodic : P₁ ∈ smallPeriodic
  upper : ∀ w : Outer, 94 / 100 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0
  left : ∀ w : Outer, ‖w.2.2‖ = 1 → 1 + q.ε * w.1 ≤ 88 / 100 → (P₁ : Outer → ℝ) w = 0
  value : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K →
    (seedTrialOpWave q A : Outer → ℝ) w =
      (P₁ : Outer → ℝ) (w.1, w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, w.2.2)
  jet : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K →
    q.orderJet w m P₁ ≤ q.ε⁻¹ ^ a

variable (q : JoinedParams)

/-- A cutoff which is zero for `κ ≤ 0.86` and one for `κ ≥ 0.88`. -/
private noncomputable def leftCut (x : ℝ) : ℝ := Real.smoothTransition (50 * (1 + q.ε * x) - 43)

private theorem contDiff_leftCut : ContDiff ℝ ∞ (leftCut q) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The difference of the two large coefficients. The cutoff changes it only outside the unit sphere. -/
noncomputable def seedTrialOpWaveGap (A P₁ : Smooth) : Smooth :=
  joinedSmoothRadialFunction (leftCut q) (contDiff_leftCut q) * (seedTrialOpWave q A - P₁)

/-- The operator `∂_x (D ∂_x)` for the difference `D` of the two large coefficients. -/
@[expose] noncomputable def seedTrialOpWaveShift (A P₁ : Smooth) : JoinedSmallOperator where
  outer₂ k n := if k = none ∧ n = none then seedTrialOpWaveGap q A P₁ else 0
  outer₁ k := if k = none then joinedSmoothRadial (seedTrialOpWaveGap q A P₁) else 0
  outer₀ := 0
  ball₂ _ _ := 0
  ball₁ _ := 0
  ball₀ := 0

variable {q} {A P₁ : Smooth}

private theorem gap_apply (w : Outer) : (seedTrialOpWaveGap q A P₁ : Outer → ℝ) w =
    leftCut q w.1 * ((seedTrialOpWave q A : Outer → ℝ) w - (P₁ : Outer → ℝ) w) := rfl

/-- The operator applied to a function. -/
theorem smallOuter_seedTrialOpWaveShift (F : Smooth) :
    q.smallOuter (seedTrialOpWaveShift q A P₁) F =
      joinedSmoothRadial (seedTrialOpWaveGap q A P₁ * joinedSmoothRadial F) := by
  rw [q.smallOuter_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h₂ : ∑ k : Frame, ∑ n : Frame, (seedTrialOpWaveShift q A P₁).outer₂ k n * q.outerField k (q.outerField n F) =
      seedTrialOpWaveGap q A P₁ * joinedSmoothRadial (joinedSmoothRadial F) := by
    refine (Finset.sum_eq_single none (fun k _ hk => Finset.sum_eq_zero fun n _ => ?_) fun h =>
      absurd (Finset.mem_univ _) h).trans ((Finset.sum_eq_single none (fun n _ hn => ?_) fun h =>
        absurd (Finset.mem_univ _) h).trans ?_)
    · change (if k = none ∧ n = none then seedTrialOpWaveGap q A P₁ else 0) * _ = _
      rw [ite_eq_right fun h => hk h.1, zero_mul]
    · change (if (none : Frame) = none ∧ n = none then seedTrialOpWaveGap q A P₁ else 0) * _ = _
      rw [ite_eq_right fun h => hn h.2, zero_mul]
    · rfl
  have h₁ : ∑ k : Frame, (seedTrialOpWaveShift q A P₁).outer₁ k * q.outerField k F =
      joinedSmoothRadial (seedTrialOpWaveGap q A P₁) * joinedSmoothRadial F := by
    refine (Finset.sum_eq_single none (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
    · change (if k = none then joinedSmoothRadial (seedTrialOpWaveGap q A P₁) else 0) * _ = _
      rw [ite_eq_right hk, zero_mul]
    · rfl
  rw [h₂, h₁]
  change _ + _ + (0 : Smooth) * F = _
  rw [zero_mul, add_zero, mul_comm (joinedSmoothRadial F)]

section Values

variable (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A))

include hW

private theorem wave_eq_zero {w : Outer} (h : 1 + q.ε * w.1 ≤ 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) ∨
    94 / 100 * q.K ≤ 1 + q.ε * w.1) : (seedTrialOpWave q A : Outer → ℝ) w = 0 := by
  rw [seedTrialOpWave, hW.coe_eq, seedTrialOpFarWeight_eq_zero h, zero_mul]

variable {m a : ℕ} (hP : SeedTrialOpWaveBase m a q A P₁) (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20)

include hP hed

/-- On the unit sphere the cutoff has no effect. -/
theorem seedTrialOpWaveGap_apply {w : Outer} (hw : ‖w.2.2‖ = 1) : (seedTrialOpWaveGap q A P₁ : Outer → ℝ) w =
    (seedTrialOpWave q A : Outer → ℝ) w - (P₁ : Outer → ℝ) w := by
  rw [gap_apply]
  rcases le_or_gt (1 + q.ε * w.1) (88 / 100) with h | h
  · rw [hP.left w hw h, wave_eq_zero hW (.inl (by linarith)), sub_zero, mul_zero]
  · rw [leftCut, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem gap_eventually_zero {w : Outer} (hw : 1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1) :
    (seedTrialOpWaveGap q A P₁ : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ) := by
  have hc : Continuous fun v : Outer => 1 + q.ε * v.1 := by fun_prop
  rcases hw with hw | hw
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show 1 + q.ε * w.1 < 86 / 100 by linarith))]
      with v hv
    rw [gap_apply, leftCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    rfl
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with v hv
    rw [gap_apply, hP.upper v hv, wave_eq_zero hW (.inr hv.le), sub_zero, mul_zero]
    rfl

variable {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

/-- On the unit sphere the difference is the change of `P₁` under the translation of the angles. -/
private theorem gap_eq_shift {w : Outer} (hw : ‖w.2.2‖ = 1) (h₁ : 17 / 20 < 1 + q.ε * w.1)
    (h₂ : 1 + q.ε * w.1 < q.K) : (seedTrialOpWaveGap q A P₁ : Outer → ℝ) w =
      ((seedTrialOpShift q.Ω (seedTrialOpFarPhase q) (contDiff_seedTrialOpFarPhase hq) P₁ - P₁ : Smooth) :
        Outer → ℝ) w := by
  rw [seedTrialOpWaveGap_apply hW hP hed hw, hP.value w hw h₁ h₂, ← seedTrialOpFarPhase_eq hq h₁.le h₂.le]
  rfl

end Values

/-- Proof of Lemma 6.2, the change of the unknown (5.2): the change of the large coefficient under
the translation of the angles between the two representations gives a small operator of order `m`
with the bound `ε ^ (-c) α`, and the derivatives of its coefficients have the same bound. The
exponent depends only on `m` and on the exponent `a` in the bound of the derivatives of `P₁`. -/
theorem exists_seedTrialOpWaveShift_small (m a : ℕ) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A P₁ : Smooth, A ∈ smallPeriodic → SeedTrialOpWaveBase (m + 2) a q A P₁ →
          SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A) →
            (seedTrialOpWaveShift q A P₁).Small q m (ε⁻¹ ^ c * q.α) ∧
              SeedTrialOpCoeffSup q m (seedTrialOpWaveShift q A P₁) (ε⁻¹ ^ c * q.α) := by
  obtain ⟨c₁, h₁⟩ := exists_orderJet_shift_sub_le (m + 1)
  obtain ⟨c₂, h₂⟩ := exists_seedTrialOpFarPhase_jetLe (m + 1)
  refine ⟨c₁ + c₂ + a + 3, fun ℓ Ω₀ hℓ => ?_⟩
  have hedge : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (1 / 8 : ℝ) < 3 / 20 := by
    have h : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ := (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by norm_num)
  filter_upwards [eventually_joinedLinearOrderSmall 0 (2 * Ω₀) hℓ, eventually_seedTrialOpFar (m + 2) hℓ,
    eventually_joinedActual_rounding hℓ, eventually_rounded_radial_scale_le_pow hℓ c₂, hedge]
    with ε hsm hfar hround hpow hed p hp hpε q hε hq hα hΩ A P₁ hA hP hW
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
  have hε := q.eps_pos
  have hrange := hs.range
  have hK := hrange.four_le_K
  have h4 := hs.trialOp_four_le
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hα := q.alpha_pos.le
  have hη : q.α * q.ε⁻¹ ^ c₂ ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hαM (pow_nonneg hε.le _)
  let D := seedTrialOpWaveGap q A P₁
  have hB : 0 ≤ q.ε⁻¹ ^ (c₁ + c₂ + a) * q.α := mul_nonneg (pow_nonneg h0 _) hα
  -- the derivatives of the difference on the sphere
  have hzero (w : Outer) (hw : 1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1) (k : ℕ) :
      q.orderJet w k D = 0 :=
    (joinedLinearJet_congr _ k (gap_eventually_zero hW hP hed hw)).trans (smallJet_zero _ _ _)
  have hjet (w : Outer) (hw : ‖w.2.2‖ = 1) (hw₂ : 1 + q.ε * w.1 ≤ q.K) :
      q.orderJet w (m + 1) D ≤ q.ε⁻¹ ^ (c₁ + c₂ + a) * q.α := by
    by_cases h : 1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1
    · rw [hzero w h]
      exact hB
    rw [not_or, not_le, not_lt] at h
    have hlt : 1 + q.ε * w.1 < q.K := by linarith only [h.2, hK]
    let U : Set ℝ := {x | 17 / 20 < 1 + q.ε * x ∧ 1 + q.ε * x < q.K}
    have hc : Continuous fun x : ℝ => 1 + q.ε * x := by fun_prop
    have hU : IsOpen U := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    have hin : SeedTrialOpFarIn (m + 1 + 1) q w.1 := ⟨hf, by linarith only [h.1], hw₂⟩
    have hspot : SeedTrialOpSpot q w := ⟨h4, by linarith only [hrange.four_le_S], hs.omega.trans hs.omega_le, hw⟩
    have hb := h₁ hspot (contDiff_seedTrialOpFarPhase hf) (h₂ q w.1 hin) hη P₁ (B := q.ε⁻¹ ^ a)
      fun Θ => hP.jet (w.1, Θ, w.2.2) hw h.1 hlt
    refine (joinedLinearOrder_jet_congr hU (z := w) ⟨⟨h.1, hlt⟩, hw⟩ (m + 1) fun v hv =>
      gap_eq_shift hW hP hed hf hv.2 hv.1.1 hv.1.2).trans_le (hb.trans_eq ?_)
    rw [pow_add, pow_add]
    ring
  have hD : D ∈ smallPeriodic := mul_mem (radialFunction_mem_smallPeriodic _)
    (sub_mem (seedTrialOpWave_mem_smallPeriodic q hW hA) hP.periodic)
  have ho : SeedTrialOpOuterOnly q (seedTrialOpWaveShift q A P₁) := by
    refine ⟨fun k n => ?_, ⟨fun k n => ?_, fun k => ?_, zero_mem _⟩, ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩,
      fun w hw => ?_⟩
    · change (if k = none ∧ n = none then D else 0) = if n = none ∧ k = none then D else 0
      simp only [and_comm]
    · change (if k = none ∧ n = none then D else 0) ∈ smallPeriodic
      split_ifs
      exacts [hD, zero_mem _]
    · change (if k = none then joinedSmoothRadial D else 0) ∈ smallPeriodic
      split_ifs
      exacts [radial_mem_smallPeriodic hD, zero_mem _]
    · have h₃ : (D : Outer → ℝ) w = 0 := abs_eq_zero.1 (hzero w hw 0)
      have h₄ : (joinedSmoothRadial D : Outer → ℝ) w = 0 := abs_nonpos_iff.1
        ((smallJet_field_le (joinedLinearPoint w) (joinedLinearOrderLetter q.S) 0 none D).trans_eq (hzero w hw 1))
      refine ⟨fun k n => ?_, fun k => ?_, rfl⟩
      · change ((if k = none ∧ n = none then D else 0 : Smooth) : Outer → ℝ) w = 0
        split_ifs
        exacts [h₃, rfl]
      · change ((if k = none then joinedSmoothRadial D else 0 : Smooth) : Outer → ℝ) w = 0
        split_ifs
        exacts [h₄, rfl]
  have hpt (w : Outer) (hw : ‖w.2.2‖ = 1) (_ : 17 / 20 ≤ 1 + q.ε * w.1) (hw₂ : 1 + q.ε * w.1 ≤ q.K) :
      (seedTrialOpWaveShift q A P₁).OuterForall fun e => q.orderJet w m e ≤ q.ε⁻¹ ^ (c₁ + c₂ + a) * q.α := by
    have h₄ : q.orderJet w m (0 : Smooth) ≤ q.ε⁻¹ ^ (c₁ + c₂ + a) * q.α := (smallJet_zero _ _ _).trans_le hB
    refine ⟨fun k n => ?_, fun k => ?_, h₄⟩
    · change q.orderJet w m (if k = none ∧ n = none then D else 0) ≤ _
      split_ifs
      exacts [(smallJet_mono _ _ (Nat.le_succ m) D).trans (hjet w hw hw₂), h₄]
    · change q.orderJet w m (if k = none then joinedSmoothRadial D else 0) ≤ _
      split_ifs
      exacts [(smallJet_field_le (joinedLinearPoint w) (joinedLinearOrderLetter q.S) m none D).trans
        (hjet w hw hw₂), h₄]
  have hup : q.ε⁻¹ ^ (c₁ + c₂ + a) * q.α ≤ q.ε⁻¹ ^ (c₁ + c₂ + a + 3) * q.α :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hα
  refine ⟨?_, ho.coeffSup (hB.trans hup) fun w hw hw₁ hw₂ => ?_⟩
  · have h₅ := ho.small hrange h4 (m := m) (i₀ := none) (z := 0) (r := 0) (fun y => ?_) le_rfl hα
      (c := c₁ + c₂ + a) fun w hw hw₁ hw₂ => ?_
    · rwa [add_zero] at h₅
    · rw [map_zero]
      exact (q.slotNorm_zero (some y)).le
    · have hle : q.ε⁻¹ ^ (c₁ + c₂ + a) * q.α ≤ q.ε⁻¹ ^ (c₁ + c₂ + a) *
          (q.α + seedTrialOpFieldJet q m ((0 : q.fieldSpace) : Ball × Smooth).2 w) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (seedTrialOpFieldJet_nonneg q m _ w)) (pow_nonneg h0 _)
      obtain ⟨e₂, e₁, e₀⟩ := hpt w hw hw₁ hw₂
      exact ⟨fun k n => (e₂ k n).trans hle, fun k => (e₁ k).trans hle, e₀.trans hle⟩
  · obtain ⟨e₂, e₁, e₀⟩ := hpt w hw hw₁ hw₂
    exact ⟨fun k n => (e₂ k n).trans hup, fun k => (e₁ k).trans hup, e₀.trans hup⟩

end NLW
