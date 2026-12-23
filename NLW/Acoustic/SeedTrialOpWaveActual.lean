module

public import NLW.Acoustic.SeedTrialOpWaveShift
public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.WaveActualCoefficientGlobal
import NLW.Acoustic.SeedLinearizedLift
import NLW.Radial.JoinedLinearBasicBounds
import NLW.Radial.JoinedLinearOrderDirections
import NLW.Radial.JoinedLinearDefsPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient of the seed and the trial operator

Proof of Lemma 6.2, the large coefficient after the translation in (5.2). Let `P₁` be the large
coefficient `χ (1 / R_b - 1 / R^app)` of the angular construction, as a function of the angles of
the potential `G`, and let `A` be the outer representation of the correction of the base. On the
unit sphere `A(x, Θ, y) = χ_K(κ) U(2π (Θ - (H_b / ε) Ω), κ, y)`, where `U` is the inward correction.
Then the coefficient of the trial operator at `(x, Θ, y)` is `P₁` at the translated angles, and the
bounds of the wave class of order `m + 1` give the conditions of the shift operator of order `m`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Cover" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- On the unit sphere, for `1 - (3 / 4) ε ^ (1 / 8) < κ < K`, the function `A` is the inward correction `U` with its
cutoff, at the angles which are translated by the phase of the radial background. The angles of `U` have period
`2 π`. Nothing is asked for smaller `κ`, where the cutoff of the outer prescription vanishes, since the inward histories
start at `κ = 1 - ε ^ (1 / 8)`. -/
@[expose] def SeedTrialOpRepresents (q : JoinedParams) (U : Cover → ℝ) (A : Smooth) : Prop :=
  ∀ w : Outer, ‖w.2.2‖ = 1 → 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K → (A : Outer → ℝ) w =
    inwardRadialCutoff ((1 + q.ε * w.1) / q.K) * U ((2 * Real.pi) •
      (w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω), 1 + q.ε * w.1, w.2.2)

/-- The coefficient of `(ε ∂_κ)²` for `α = 0`. -/
private theorem C₂_zero (L κ : ℝ) (u : Option (Option (Fin 3)) → ℝ) :
    seedTrialOpC₂ 0 L κ u none none = 2 * κ - (u none)⁻¹ := by
  have hi : (2 * (2 * u none))⁻¹ = 1 / 4 * (u none)⁻¹ := by
    rw [← mul_assoc, mul_inv]
    norm_num
  have hU : seedTrialOpUnit none none none none = 1 := by simp [seedTrialOpUnit]
  have hV : seedTrialOpUnit none none (some none) none = 0 := by simp [seedTrialOpUnit]
  have hX (i : Fin 3) : seedTrialOpUnit none none (some (some i)) (some (some i)) = 0 := by simp [seedTrialOpUnit]
  simp only [seedTrialOpC₂, seedTrialOpPrincipal, SeedTrialOpInv.numerator, SeedTrialOpInv.slope, seedTrialOpInvOf,
    seedTrialOpArgOf, zero_mul, mul_zero, sub_zero, add_zero, one_mul, mul_one, inv_one, hi, hU, hV, hX,
    sum_const_zero]
  ring

/-- The difference `1 / R_b - 1 / R^app`. -/
private theorem gap_eq (q : JoinedParams) (A : Smooth) (z : Outer) : seedTrialOpFarGap q A z =
    1 / 2 * ((seedTrialOpFirstAt q 0 z none)⁻¹ - (seedTrialOpFirstAt q A z none)⁻¹) := by
  have h : seedTrialOpTrialAt q 0 z = 0 := by
    funext n
    rw [seedTrialOpTrialAt, seedTrialOpShellTrial_zero]
    rfl
  rw [seedTrialOpFarGap, seedTrialOpFarC₂, seedTrialOpFarC₂, h, add_zero, add_zero, C₂_zero, C₂_zero]
  ring

variable {q : JoinedParams} {U : Cover → ℝ} {A : Smooth}

/-- The derivative of the correction at fixed angles of `G`. -/
private theorem deriv_correction (hq : SeedTrialOpFarAll 1 q) (hA : SeedTrialOpRepresents q U A) {w : Outer}
    (hw : ‖w.2.2‖ = 1) (h₀ : 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) < 1 + q.ε * w.1) (h₁ : 17 / 20 < 1 + q.ε * w.1)
    (h₂ : 1 + q.ε * w.1 < q.K) :
    deriv (fun κ => inwardRadialCutoff (κ / q.K) * U ((2 * Real.pi) •
      (w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω), κ, w.2.2)) (1 + q.ε * w.1) =
        q.ε⁻¹ * (seedTrialOpHat q none A : Outer → ℝ) w := by
  have hε := q.eps_pos.ne'
  let Θ₀ : Angles := w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω
  let p : ℝ × ℝ × Space := (0, 1 + q.ε * w.1, w.2.2)
  have hx : (1 + q.ε * w.1 - 1) / q.ε = w.1 := by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε]
  have hpt (κ : ℝ) : seedLinearizedPoint q Θ₀ (0, κ, w.2.2) =
      ((κ - 1) / q.ε, Θ₀ - q.phaseAt (radialXi q.α q.L κ) • q.Ω, w.2.2) := by
    change ((κ - 1) / q.ε, Θ₀ + (0 : ℝ) • (q.ε⁻¹ • q.Ω) - _, w.2.2) = _
    rw [zero_smul, add_zero]
  have hp₀ : seedLinearizedPoint q Θ₀ p = w := by
    rw [hpt]
    exact Prod.ext hx (Prod.ext (add_sub_cancel_right _ _) rfl)
  have hp : SeedLinearizedHeight q p.2.1 := ⟨h₁, h₂⟩
  have hf := fderiv_seedLinearizedLift (Θ := Θ₀) (M := 0) hq hp 0 A none
  rw [seedLinearizedHat_zero, seedLinearizedLift, hp₀, zero_mul, neg_zero, Real.exp_zero, one_mul] at hf
  have hd := ((contDiffAt_seedLinearizedLift (Θ := Θ₀) hp 0 A).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun κ : ℝ => ((0 : ℝ), κ, w.2.2)) ((0 : ℝ), (1 : ℝ), (0 : Space)) (1 + q.ε * w.1) :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hc := (hd.comp_hasDerivAt (1 + q.ε * w.1) hl).deriv
  rw [← hf]
  refine Eq.trans ?_ hc
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hp.eventually, lt_mem_nhds h₀] with κ hκ hκ₀
  have h₃ : 1 + q.ε * ((κ - 1) / q.ε) = κ := by rw [mul_div_cancel₀ _ hε, add_sub_cancel]
  change _ = Real.exp (-(0 * 0)) * (A : Outer → ℝ) (seedLinearizedPoint q Θ₀ (0, κ, w.2.2))
  rw [zero_mul, neg_zero, Real.exp_zero, one_mul, hpt, hA ((κ - 1) / q.ε, Θ₀ - q.phaseAt (radialXi q.α q.L κ) • q.Ω, w.2.2)
    hw (by rw [h₃]; exact hκ₀) (by rw [h₃]; exact hκ.upper)]
  simp only [h₃, sub_add_cancel]
  rfl

/-- Proof of Lemma 6.2 and (5.2): the coefficient of the trial operator is the large coefficient at
the translated angles. -/
theorem seedTrialOpWave_eq_waveActualOuter (hq : SeedTrialOpFarAll 1 q) (hA : SeedTrialOpRepresents q U A)
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A)) {w : Outer}
    (hw : ‖w.2.2‖ = 1) (h₁ : 17 / 20 < 1 + q.ε * w.1) (h₂ : 1 + q.ε * w.1 < q.K) :
    (seedTrialOpWave q A : Outer → ℝ) w = waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U
      (w.1, w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, w.2.2) := by
  have hK := q.K_pos
  rcases le_or_gt (1 + q.ε * w.1) (1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ)) with h₀ | h₀
  · rw [seedTrialOpWave, hW.coe_eq, seedTrialOpFarWeight_eq_zero (.inl h₀), zero_mul, waveActualOuter,
      waveActualLeft_eq_zero q.eps_pos h₀, zero_mul]
  have hd := deriv_correction hq hA hw h₀ h₁ h₂
  have hx : SeedTrialOpFar 1 q w.1 := hq w.1 (by linarith only [h₁]) (by linarith only [h₂, hK])
  let R : ℝ := radialRatio q.α q.L q.v (radialXi q.α q.L (1 + q.ε * w.1))
  let D : ℝ := q.ε⁻¹ * (seedTrialOpHat q none A : Outer → ℝ) w
  have hR : (seedTrialOpRatioField q : Outer → ℝ) w = R := by
    rw [seedTrialOpRatioField, coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio 0) hq)]
    change seedTrialOpFarCut q w.1 * seedTrialOpFarRatio q w.1 = _
    rw [seedTrialOpFarCut_eq_one h₁.le h₂.le, one_mul, hx.linearized_ratio_eq]
    rfl
  have hfirst (B : Smooth) : seedTrialOpFirstAt q B w none =
      1 / 2 * R + q.ε⁻¹ * (seedTrialOpHat q none B : Outer → ℝ) w := by
    rw [seedTrialOpFirstAt, seedTrialOpShellFirst, ite_eq_left rfl]
    change 1 / 2 * (seedTrialOpRatioField q : Outer → ℝ) w + _ = _
    rw [hR]
    rfl
  have hgap : seedTrialOpFarGap q A w = 1 / R - 1 / (R + 2 * D) := by
    have h₀ : (seedTrialOpHat q none 0 : Outer → ℝ) w = 0 := by
      rw [map_zero]
      rfl
    rw [gap_eq, hfirst, hfirst, h₀, mul_zero, add_zero,
      show 1 / 2 * R + q.ε⁻¹ * (seedTrialOpHat q none A : Outer → ℝ) w = 1 / 2 * (R + 2 * D) by ring, mul_inv, mul_inv]
    norm_num
    ring
  rw [seedTrialOpWave, hW.apply hw, hgap, waveActualOuter]
  change _ = waveActualLeft q.ε (1 + q.ε * w.1) * (1 / R - 1 / (R + 2 * deriv (fun κ => inwardRadialCutoff (κ / q.K) *
    U ((2 * Real.pi) • (w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω), κ, w.2.2)) (1 + q.ε * w.1)))
  rw [hd, seedTrialOpFarWeight]
  rcases le_or_gt (1 + q.ε * w.1) (91 / 100 * q.K) with h | h
  · rw [seedTrialOpBlend_eq_zero hK h, sub_zero, mul_one]
  · -- the correction vanishes near this point
    have hD : D = 0 := by
      refine hd.symm.trans ?_
      have h₃ : (fun κ => inwardRadialCutoff (κ / q.K) * U ((2 * Real.pi) •
          (w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω), κ, w.2.2)) =ᶠ[𝓝 (1 + q.ε * w.1)]
            fun _ => 0 := by
        filter_upwards [lt_mem_nhds (show 1 / 2 * q.K < 1 + q.ε * w.1 by linarith only [h, hK])] with κ hκ
        rw [inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 hκ.le), zero_mul]
      rw [h₃.deriv_eq, deriv_const]
    change _ * (1 / R - 1 / (R + 2 * D)) = _ * (1 / R - 1 / (R + 2 * D))
    rw [hD, mul_zero, add_zero, sub_self, mul_zero, mul_zero]

/-- The derivatives of the large coefficient on the unit sphere: the bounds of the wave class of order `m + 1` hold
almost everywhere, and by continuity they hold everywhere on the sphere. -/
private theorem exists_orderJet_le (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {q : JoinedParams} {N : ℕ} {cW : ℝ}
    {w : JoinedWaveClass N} {P₁ : Smooth}, q.IsWave (m + 1) cW w P₁ → ∀ z : Outer, ‖z.2.2‖ = 1 →
      q.orderJet z (m + 2) P₁ ≤ C * (w.C₁ * q.ε) := by
  obtain ⟨C, hC, h⟩ := exists_orderJet_le_ordered (m + 2)
  refine ⟨C, hC, fun {q N cW w P₁} hP z hz => h q.S _ P₁ (mul_nonneg w.C₁_nonneg q.eps_pos.le) fun k b hk => ?_⟩
  have hs : JoinedRadialSupport q.largeSupport P₁ := hP.large.support
  exact (JoinedParams.outerInside_of_largeSupport (derivationPower_mem_smallPeriodic k
    (derivationWord_mem_smallPeriodic q.S b hP.periodic)) (JoinedParams.radialSupport_power isClosed_Icc
      (JoinedParams.radialSupport_word isClosed_Icc hs q.S b) k)).abs_le_of_ae
        (mul_nonneg w.C₁_nonneg q.eps_pos.le) (hP.large.bound b k (by omega)) hz

/-- Proof of Lemma 6.2, the large coefficient after the translation in (5.2): let `P₁` be the large
coefficient of the inward correction `U` on the unit sphere, in the wave class of order `m + 1`, and
let `A` represent `U` in the outer variables. Then the conditions `SeedTrialOpWaveBase` hold through
the order `m + 2`, with every exponent `a`, for small `ε`. How small `ε` must be depends on the
constant of the wave class. -/
theorem eventually_seedTrialOpWaveBase (m a : ℕ) {N : ℕ} (cW : ℝ) (W : JoinedWaveClass N) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ∀ (U : Cover → ℝ) (A P₁ : Smooth),
        q.IsWave (m + 1) cW W P₁ →
        (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
          waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z) →
        SeedTrialOpRepresents q U A →
        SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A) →
          SeedTrialOpWaveBase (m + 2) a q A P₁ := by
  obtain ⟨C, hC, hjet⟩ := exists_orderJet_le m
  have hedge : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (1 / 8 : ℝ) < 3 / 20 := by
    have h : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ := (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by norm_num)
  have hC₁ : 0 < C * W.C₁ + 1 := by
    have := mul_nonneg (zero_le_one.trans hC) W.C₁_nonneg
    linarith
  filter_upwards [eventually_seedTrialOpFar 1 hℓ, hedge, Ioo_mem_nhdsGT (inv_pos.2 hC₁)]
    with ε hfar hed hεI p hp hpε q hε hq hα U A P₁ hP hsph hA hW
  have hf : SeedTrialOpFarAll 1 q := hfar p hp hpε q hε hq hα
  subst hε
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  have hs : JoinedRadialSupport q.largeSupport P₁ := hP.large.support
  refine ⟨hP.periodic, fun w hw => hs w fun h => ?_, fun w hw h => ?_, fun w hw h₁ h₂ => ?_, fun w hw _ _ => ?_⟩
  · have h₁ : w.1 ≤ (q.K / 2 - 1) / q.ε := h.2
    rw [le_div_iff₀ hε] at h₁
    linarith only [h₁, hw, q.K_pos, mul_comm w.1 q.ε]
  · rw [hsph w hw, waveActualOuter, waveActualLeft_eq_zero hε (by linarith only [h, hed]), zero_mul]
  · rw [seedTrialOpWave_eq_waveActualOuter hf hA hW hw h₁ h₂]
    exact (hsph (w.1, w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, w.2.2) hw).symm
  · refine (hjet hP w hw).trans (le_trans ?_ (one_le_pow₀ h1))
    have h₃ := mul_le_mul_of_nonneg_left hεI.2.le hC₁.le
    rw [mul_inv_cancel₀ hC₁.ne'] at h₃
    linarith only [h₃, hε, show C * (W.C₁ * q.ε) = C * W.C₁ * q.ε by ring]

end NLW
