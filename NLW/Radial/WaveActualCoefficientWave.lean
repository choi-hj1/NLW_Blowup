module

public import NLW.Radial.WaveActualCoefficientGlobal
public import NLW.Radial.WaveActualCoefficientCompare
public import NLW.Radial.WaveActualCoefficientEnvelope
public import NLW.Radial.WavePacketActualIncident
public import NLW.Acoustic.NullCoordinates

import all NLW.Angular.InwardSpherePatch
import NLW.Acoustic.BaseFamilySeedInputsField
import NLW.Radial.JoinedConeRemainder
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.JoinedLinearBaseShoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient of the seed has the properties used in Section 5

Lemma 6.2: the coefficient `P₁ = χ (1/R_b - 1/R^app)` satisfies `JoinedParams.IsWave`, assuming the
bounds of the coefficients of the stage, of the layer and of the envelopes. Of (5.7) this contains
the support, the derivatives of `P₁` through order `m + 1` at most `C₁ ε`, and `|∂ₓ P₁ - ε W| ≤ C
ε^(3/2)` in supremum, with waves `W` as in (5.6). Neither `P₁ = ε Σ pᵢ + o(ε)` nor bounds of the
derivatives of the remainder are proved.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The radius of the sphere of the outer representation is `J / ε`. -/
theorem waveActual_radius_mul (q : JoinedParams) :
    q.S * q.ε = nullSphereRadius (q.α * (q.ε ^ 2 * q.ℓ)) := by
  have hl : 0 < q.α * (q.ε ^ 2 * q.ℓ) :=
    mul_pos q.alpha_pos (mul_pos (pow_pos q.eps_pos 2) q.ell_pos)
  have h₁ : q.S * q.ε = Real.sinh (radialXi q.α (q.ε ^ 2 * q.ℓ) 1) :=
    div_mul_cancel₀ _ q.eps_pos.ne'
  rw [h₁, sinh_radialXi_eq q.alpha_pos (mul_pos (pow_pos q.eps_pos 2) q.ell_pos) one_pos, mul_one,
    nullSphereRadius]

theorem waveActual_chartRadius (q : JoinedParams) :
    q.ε ^ (-1 / 256 : ℝ) / q.ε = q.chartRadius := by
  rw [JoinedParams.chartRadius, div_eq_iff q.eps_pos.ne']
  nth_rw 3 [← Real.rpow_one q.ε]
  rw [← Real.rpow_add q.eps_pos]
  norm_num

private theorem slope_eq_zero {N : ℕ} {Λ ε : ℝ} {lam : ℝ × ℝ → ℝ} {χ : Space → ℝ} {Θ : ℝ × ℝ}
    {y : Space} (h : χ y = 0) : wavePacketIncidentSlope N Λ ε lam χ Θ y = 0 := by
  rw [wavePacketIncidentSlope]
  exact Finset.sum_eq_zero fun i _ => by rw [h, zero_mul, mul_zero]

private theorem slopeSum_eq_zero {aStar J D d ε K R x : ℝ} {N Λ : ℕ} (hε : 0 < ε) (hK : 0 < K)
    (P : InwardPacketData N Λ aStar J D d) (Θ : ℝ × ℝ) (y : UnitSphere)
    (hx : 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ) ∨ K < 1 + ε * x) :
    waveActualSlopeSum P ε K R x Θ y = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have h₁ : waveActualTaper ε K (D / ε) (wavePacketCoordinates (P.centers k) R (y, x)) = 0 := by
    have h₀ : wavePacketCoordinates (P.centers k) R (y, x) 0 = x := rfl
    rw [waveActualTaper, h₀]
    rcases hx with hx | hx
    · have hη : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
      rw [waveActualLeft_eq_zero hε (by linarith only [hx, hη]), zero_mul, zero_mul]
    · rw [inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 (by linarith only [hx, hK])), mul_zero,
        zero_mul]
  by_cases hy : y ∈ wavePacketRegion (P.centers k) R (6 * (D / ε))
  · rw [indicator_of_mem hy, slope_eq_zero h₁]
  · exact indicator_of_notMem hy _

private theorem contDiff_physical (ε : ℝ) : ContDiff ℝ ∞ (waveActualPhysical ε) := by
  unfold waveActualPhysical waveActualKappa
  fun_prop

/-- Lemma 6.2: `IsWave` for the coefficient `P₁ = χ (1/R_b - 1/R^app)`, which is the part of (5.7)
and (5.6) described in the module header. Fix the angular construction: `N`, `Λ`, the labels, the
bounds `Benv` of the derivatives of the envelopes, the largest stage `M`, and the common bound `B`
of the coefficients of the stage and of the layer. The class `w` of constants is chosen here, before
`ℓ`. Then for every `ℓ > 0`, all small `ε` and every odd exponent in the rounding interval, let
`R^app` be the velocity of the radial background with the correction `χ_K (U + Q)`, where `U` is the
inward correction of a stage `r ≤ M` on `κ ≥ 1 - ε^(1/8)` and `Q` is a layer potential. Every smooth
periodic function `P₁` with the support `1/2 ≤ κ ≤ K/2` which agrees with `χ (1/R_b - 1/R^app)` on
the unit sphere satisfies `IsWave`.

The hypotheses on the stage are the bounds `WaveActualBudget` of its coefficients, the identity of
its leading fast coefficient with the profile of the incident waves (`hlead`), and the bounds of the
derivatives of the envelopes (`henv`). The hypothesis on the layer is `WaveActualLayer`. The phase
velocity of the parameters `q` is that of the angular construction, for angles of period one. -/
theorem exists_isWave_waveActualOuter {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (labels : IncidentLabels N Λ) (m M : ℕ) {B : ℝ} (hB : 0 ≤ B) {Benv : ℕ → ℝ}
    (hBenv : ∀ n, 0 ≤ Benv n) : ∃ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
      q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
    ∀ {a aStar J D d : ℝ}, a = 1 - ε ^ (1 / 8 : ℝ) → J = nullSphereRadius (q.α * (ε ^ 2 * ℓ)) →
      D = ε ^ (-1 / 256 : ℝ) → 0 < d →
    ∀ (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
      (pr : ∀ k, InitialProfile a labels (P.envelope k)) {r : ℕ}, r ≤ M →
      (∀ k, S.fast () k 0 = (pr k).F0) → WaveActualBudget (m + 3) r B ε P S →
      (∀ n k y, ‖iteratedFDeriv ℝ n (P.envelope k) y‖ ≤ Benv n) →
    ∀ Q : Cover → ℝ, WaveActualLayer (m + 2) B ε q.S q.K Q →
    ∀ P₁ : Smooth, P₁ ∈ smallPeriodic →
      JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁ →
      (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z = waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v
        q.K (seedInwardCorrection P S labels r ε + Q) z) →
      q.IsWave m joinedConePrincipalConstant w P₁ := by
  have hΛ' : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  obtain ⟨δ₁, hδ₁, hwave⟩ := exists_isWave_of_incident hN hΛ'
  obtain ⟨δ₂, hδ₂, hfam⟩ := exists_incident_wave_family hΛ' hN
  obtain ⟨A, hA, htaper⟩ := exists_isWavePacketTaper_waveActual
  obtain ⟨C, hC, hest⟩ := exists_eventually_waveActualScaled labels (m + 1) M (by omega) hB
  obtain ⟨Cw, hCw, hword⟩ := exists_abs_word_le_of_waveActualJet (m + 1)
  let C' : ℝ := (288 + 144 * 20 ^ 256) * B
  have hC' : 0 ≤ C' := mul_nonneg (by positivity) hB
  obtain ⟨w, -, -, hw⟩ := hwave Benv hBenv hA (mul_nonneg hCw hC) (add_nonneg hC hC')
  refine ⟨w, fun ℓ hℓ => ?_⟩
  have hη : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hest ℓ hℓ, eventually_joinedActual_rounding hℓ,
    hη.eventually (Iio_mem_nhds (lt_min hδ₁ (lt_min hδ₂ (by norm_num : (0 : ℝ) < 1 / 2))))]
    with ε hε hest hround hεδ
  rintro p hodd hp q rfl rfl hα hΩ a aStar J D d ha hJ hD hd P S pr r hr hlead H henv Q hQ P₁ hper
    hsupp hP₁
  have hε : 0 < q.ε := hε
  have hεδ : q.ε ^ (1 / 8 : ℝ) < min δ₁ (min δ₂ (1 / 2)) := hεδ
  have hδ₁' : q.ε ^ (1 / 8 : ℝ) < δ₁ := hεδ.trans_le (min_le_left _ _)
  have hδ₂' : q.ε ^ (1 / 8 : ℝ) < δ₂ :=
    hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : q.ε ^ (1 / 8 : ℝ) ≤ 1 / 2 :=
    (hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hε₁ : q.ε ≤ 1 := q.eps_lt_one.le
  obtain ⟨hα₀, hα₁, hr₁, hr₂⟩ := hround p hodd hp
  rw [← hα] at hα₀ hα₁ hr₁ hr₂
  have hD₁ : 1 ≤ D := hD ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  have hRJ : q.S * q.ε = J := (waveActual_radius_mul q).trans hJ.symm
  have hJ₁ : 1 ≤ J := P.radius_ge_one
  have hS : 1 ≤ q.S := by
    have h₁ : q.S * q.ε ≤ q.S * 1 := mul_le_mul_of_nonneg_left hε₁ q.S_pos.le
    linarith only [h₁, hRJ, hJ₁]
  have ha₀ : 0 ≤ a := by linarith only [ha, hε₂]
  have hK := q.K_pos
  set U : Cover → ℝ := seedInwardCorrection P S labels r q.ε + Q with hU
  have hrange : ∀ w : InwardSpherePoint, ‖w.2.1‖ = q.S →
      1 - q.ε ^ (1 / 8 : ℝ) < waveActualKappa q.ε w → waveActualKappa q.ε w ≤ q.K → _ :=
    fun w hw h₁ h₂ => hest q.α hα₀ hα₁ hr₁ hr₂ q.v q.slope P S hr hD₁ hRJ ha H hQ hw
      (ha.trans_lt h₁) h₂
  have hjet {w : InwardSpherePoint} (hw : ‖w.2.1‖ = q.S) : WaveActualJet (m + 1)
      (waveActualScaled q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.S q.K U) w (C * q.ε) :=
    waveActualJet_waveActualScaled hε hK (mul_nonneg hC hε.le)
      (fun w hw h₁ h₂ => (hrange w hw h₁ h₂).1) hw
  have hdU : ∀ w : InwardSpherePoint, ‖w.2.1‖ = q.S →
      1 - q.ε ^ (1 / 8 : ℝ) < waveActualKappa q.ε w → waveActualKappa q.ε w ≤ q.K →
        DifferentiableAt ℝ (fun w => U (waveActualCover q.ε q.S w)) w := by
    intro w hw h₁ h₂
    have h₃ : ContDiffAt ℝ ∞ (S.physicalCorrection P labels r q.ε) (waveActualPhysical q.ε w) :=
      (S.contDiffOn_physicalCorrection P labels r q.ε H.rapid).contDiffAt
        (prod_mem_nhds (Ici_mem_nhds (ha.trans_lt h₁)) univ_mem)
    have h₄ := (h₃.comp w (contDiff_physical q.ε).contDiffAt).differentiableAt (by simp)
    have h₅ := (hQ.jets w hw h₁ h₂).contDiffAt.differentiableAt (by simp)
    refine (h₄.add h₅).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change seedInwardCorrection P S labels r q.ε (waveActualCover q.ε q.S u) + _ = _
    rw [seedInwardCorrection_waveActualCover P S labels r hRJ q.S_pos.ne']
    rfl
  have hscale {z : Outer} (hz : ‖z.2.2‖ = 1) : ‖(waveActualScale q.S z).2.1‖ = q.S := by
    change ‖q.S • z.2.2‖ = q.S
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg q.S_pos.le]
  have hval (z : Outer) (hz : ‖z.2.2‖ = 1) : (P₁ : Outer → ℝ) z =
      waveActualScaled q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.S q.K U (waveActualScale q.S z) :=
    (hP₁ z hz).trans (waveActualOuter_eq_scaled hε hK q.S_pos hdU hz)
  have hDε : D / q.ε = q.chartRadius := by rw [hD, waveActual_chartRadius]
  have hd₀ : 0 < q.chartRadius := hDε ▸ div_pos hD₀ hε
  have hdη : q.chartRadius⁻¹ ≤ q.ε ^ (7 / 8 : ℝ) := by
    rw [JoinedParams.chartRadius, ← Real.rpow_neg hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hlarge : JoinedLargeCoefficient m (Cw * C) q.ε q.S (q.outerMeasure none) P₁ := by
    refine ⟨hsupp, fun b i hbi => ?_⟩
    filter_upwards [q.ae_outerMeasure_mem none] with z hz
    refine (hword hS b i hbi P₁ hz.2 (hjet (hscale hz.2))
      (Eventually.of_forall fun u hu => hval u hu)).trans_eq ?_
    ring
  refine hw m q hδ₁' hε₂ hΩ P.centers P.envelope (fun _ => waveActualTaper q.ε q.K q.chartRadius)
    (fun i j hij => ?_) (fun k => ⟨P.envelope_smooth k, P.envelope_compact k, P.envelope_range k,
      fun n y => henv n k y⟩) (fun _ => htaper ⟨hε, hε₁⟩ q.one_le_K hd₀ hdη) P₁ hper hlarge
        fun x Θ y => ?_
  · have h₁ := P.geometry.outer_separated hij
    rwa [show D / J = q.chartRadius / q.S by rw [← hDε, div_div, mul_comm q.ε, hRJ]] at h₁
  · have hy : ‖((x, Θ, (y : Space)) : Outer).2.2‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    rw [← hDε]
    change |_ - q.ε * waveActualSlopeSum P q.ε q.K q.S x Θ y| ≤ _
    rw [joinedSmoothRadial_eq_of_waveActualScale hy ((hjet (hscale hy)).contDiffAt.differentiableAt
      (by simp)) (Eventually.of_forall fun u hu => hval u hu)]
    change |waveActualRadial (waveActualScaled q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.S q.K U)
      (waveActualScale q.S (x, Θ, y)) - _| ≤ _
    have h32 : 0 ≤ q.ε ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε.le _
    by_cases hκ : 1 - q.ε ^ (1 / 8 : ℝ) < 1 + q.ε * x ∧ 1 + q.ε * x ≤ q.K
    · obtain ⟨-, c, f, hc, h₁⟩ := hrange (waveActualScale q.S (x, Θ, y)) (hscale hy) hκ.1 hκ.2
      have h₂ := abs_leading_sub_waveActualSlopeSum_le (K := q.K) (R := q.S) (x := x) (δ := δ₂) P S
        hε hε₁ hB hD hD₀ hd hRJ
        ⟨H.rapid, fun k j hj l hl i hi z => H.fast k j hj l (by omega) i (by omega) z,
          fun j hj l v hlv t ht y => H.slow j hj l v (by omega) t ht y⟩ pr hlead
        (fun k i => hfam (P.envelope k) (P.envelope_smooth k) (P.envelope_range k) i) ha₀
        (ha.trans_lt hκ.1) (by linarith only [hκ.1, hδ₂']) Θ y hc
      have h₃ : q.ε * (C' * q.ε) ≤ C' * q.ε ^ (3 / 2 : ℝ) := by
        have h₄ : q.ε ^ (2 : ℝ) ≤ q.ε ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
        rw [Real.rpow_two] at h₄
        calc
          _ = C' * q.ε ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hC'
      set X := waveActualLeft q.ε (1 + q.ε * x) * (1 + q.ε * x) ^ 2 *
        (c (waveActualScale q.S (x, Θ, y)) * inwardRadialCutoff ((1 + q.ε * x) / q.K) *
          (2 * waveActualRadial (waveActualRadial (f 0)) (waveActualScale q.S (x, Θ, y))))
      set Z := waveActualRadial (waveActualScaled q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.S q.K U)
        (waveActualScale q.S (x, Θ, y))
      have h₅ : |Z - q.ε * X| ≤ C * q.ε ^ (3 / 2 : ℝ) := h₁
      have h₆ : |q.ε * (X - waveActualSlopeSum P q.ε q.K q.S x Θ y)| ≤ q.ε * (C' * q.ε) := by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left h₂ hε.le
      calc
        _ = |(Z - q.ε * X) + q.ε * (X - waveActualSlopeSum P q.ε q.K q.S x Θ y)| := by
          congr 1
          ring
        _ ≤ C * q.ε ^ (3 / 2 : ℝ) + C' * q.ε ^ (3 / 2 : ℝ) :=
          (abs_add_le _ _).trans (add_le_add h₅ (h₆.trans h₃))
        _ = _ := by ring
    · have hκ' : 1 + q.ε * x ≤ 1 - q.ε ^ (1 / 8 : ℝ) ∨ q.K < 1 + q.ε * x := by
        by_contra! h
        exact hκ h
      rw [waveActualRadial_waveActualScaled_eq_zero
        (w := waveActualScale q.S (x, Θ, (y : Space))) hε hK hκ', slopeSum_eq_zero hε hK P Θ y hκ',
        mul_zero, sub_zero, abs_zero]
      exact mul_nonneg (add_nonneg hC hC') h32

end NLW
