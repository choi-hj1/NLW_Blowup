module

public import NLW.Radial.JoinedLinearBallEnergy

import all NLW.Radial.BallTestNorm
import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.BasicBCloseConnectLoad
import all NLW.Radial.JoinedPhysicalComparisons
import all NLW.Radial.JoinedPhysicalIntegral
import all NLW.Radial.JoinedLinearBallEnergy
import NLW.Radial.JoinedPhysicalBudget
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted ball source against the ball multiplier

Section 5.2, (5.17) and Section 5.4, (5.40), the ball term. For the actual radial solution and all
small `ε`, the pairing of the ball multiplier of a center with a physical ball source is at most `ε
^ (-28)` times the `L²` norm of the source with the weight `ρ` of the same center and the square
root of `ε⁻¹` times the ball bulk. The source is arbitrary. The threshold for `ε` is uniform in the
localization exponent `N ≥ 5` and in the center, and the weight one is included.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- The Cauchy–Schwarz inequality for a pairing whose kernel is bounded by a density. -/
private theorem weighted_pairing_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ k s e : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hρm : AEMeasurable ρ μ) (hkm : AEMeasurable k μ)
    (hsm : AEMeasurable s μ) (hρ : ∀ᵐ x ∂μ, 0 < ρ x)
    (hk : ∀ᵐ x ∂μ, k x ^ 2 ≤ B ^ 2 * e x * ρ x) (he : Integrable e μ)
    (hs : Integrable (fun x => ρ x * s x ^ 2) μ) :
    Integrable (fun x => k x * s x) μ ∧
      |∫ x, k x * s x ∂μ| ≤ B * √(∫ x, e x ∂μ) * √(∫ x, ρ x * s x ^ 2 ∂μ) := by
  let t := fun x => k x / √(ρ x)
  let r := fun x => √(ρ x) * s x
  have htm : AEMeasurable t μ := hkm.div hρm.sqrt
  have htsq : ∀ᵐ x ∂μ, t x ^ 2 ≤ B ^ 2 * e x := by
    filter_upwards [hρ, hk] with x hx hkx
    change (k x / √(ρ x)) ^ 2 ≤ _
    rw [div_pow, Real.sq_sqrt hx.le]
    exact (div_le_iff₀ hx).2 hkx
  have hti : Integrable (fun x => t x ^ 2) μ := by
    refine (he.const_mul (B ^ 2)).mono' (htm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [htsq] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hrsq : (fun x => r x ^ 2) =ᵐ[μ] fun x => ρ x * s x ^ 2 := by
    filter_upwards [hρ] with x hx
    change (√(ρ x) * s x) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hx.le]
  have htL : MemLp t 2 μ := (memLp_two_iff_integrable_sq htm.aestronglyMeasurable).2 hti
  have hrL : MemLp r 2 μ :=
    (memLp_two_iff_integrable_sq (hρm.sqrt.mul hsm).aestronglyMeasurable).2 (hs.congr hrsq.symm)
  have hpair : (fun x => t x * r x) =ᵐ[μ] fun x => k x * s x := by
    filter_upwards [hρ] with x hx
    change k x / √(ρ x) * (√(ρ x) * s x) = _
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 hx).ne']
  refine ⟨(memLp_one_iff_integrable.mp (htL.fun_mul hrL)).congr hpair, ?_⟩
  have hnorm : √(∫ x, t x ^ 2 ∂μ) ≤ B * √(∫ x, e x ∂μ) := by
    have h := integral_mono_ae hti (he.const_mul (B ^ 2)) htsq
    rw [integral_const_mul] at h
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  have h := ball_integral_cauchy_schwarz htL hrL
  rw [integral_congr_ae hpair, integral_congr_ae hrsq] at h
  exact h.trans (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {Ω : ℝ × ℝ} {N : ℕ}
  {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}

/-- Section 5.2, (5.26): the upper density comparison for every center, after multiplication by the
Jacobian. -/
private theorem joinedLinear_density_upper (hε : 0 < ε) (hv : IsActualRadialSlope α v)
    (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : ∀ x, 0 ≤ ψ x) (i : Option UnitSphere)
    (r : ℝ) (hr : r ∈ Ioc 0 rc) (y : UnitSphere) :
    radialConjugationAmplitude α rc ξ r ^ 2 * radialA α (v (ξ r)) *
        (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i y).w r ≤
      Cρ * ε ^ (1 / 64 : ℝ) * ballPhysicalDensity (radialOuterRadius ε ℓ α)
        (joinedLinearBallRho ε N ψ ξ i r y) (ξ r) (radialA α (v (ξ r))) := by
  refine ballPhysicalDensity_mul_bound
    (div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε).ne'
    (Real.sinh_pos_iff.mpr (actualClock_pos H r hr)).ne' (H.coefficient (ξ r)).2.1.le ?_
  rw [joinedLinearBallRho_eq, joinedLinearBallWeights_eq hε.le hψ]
  exact actualClock_density_upper hε.le hv H hψ N (i.getD y) r hr y

/-- Section 5.2: the bound of the multiplier `a₁` by `t` for every center. -/
private theorem joinedLinear_cutoff_bounds {L c₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hlog : 0 < Real.log ε⁻¹) (hα : 0 < α) (hα₄ : α ≤ 1 / 4) (hc₀ : 0 < c₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsControlledBallCutoff ψ L)
    (hPc : c₀ * ε ^ 2 ≤
      (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
    (i : Option UnitSphere) (r : ℝ) (hr : r ∈ Ioc 0 rc) (y : UnitSphere) :
    let p := joinedLinearBallWeights ε ℓ α v ξ rc N ψ i y
    0 < p.w r ∧ |p.a r| ≤ ((2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)) * p.w r ∧
      (p.a r ≠ 0 → |Real.coth (ξ r) - radialConjugationB α| ≤ 5) := by
  intro p
  have hγ := contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) H.smooth
    (H.contDiff_jacobian hv)
  have h := joinedActual_ball_cutoff_bounds (ℓ := ℓ) (v := v) (N := N) (i.getD y) hε hε₁ hα.le hα₄
    hc₀ H.strictMono.monotone hψ.monotone hψ.nonneg (hψ.one _ H.two_le_seam) hγ.continuous
    H.rate_antitone (joinedClockRate_of_le (by rw [H.zero]; norm_num)) (sq_pos_of_pos hlog)
    (fun r hr h => le_trans (by norm_num) (H.strip r hr h).1) hPc r hr y
  dsimp only [p]
  rw [joinedLinearBallWeights_eq hε.le hψ.nonneg]
  exact h

/-- Section 5.2, (5.17): the pointwise bound of the kernel of the ball load by the weighted energy
density and the weighted volume density. -/
private theorem load_kernel_sq_le {L c₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hlog : 0 < Real.log ε⁻¹) (hα : 0 < α) (hα₄ : α ≤ 1 / 4) (hc₀ : 0 < c₀) (hCρ : 0 < Cρ)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsControlledBallCutoff ψ L)
    (hPc : c₀ * ε ^ 2 ≤
      (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
    (i : Option UnitSphere) (g : Z → BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3)))
    (z : ℝ × Z) (hz : z.1 ∈ Ioc 0 rc) :
    let A := radialA α (v (ξ z.1))
    let ρ := joinedLinearBallRho ε N ψ ξ i z.1 z.2.2
    let m := ballMultiplier (g z.2) (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2.2) z.1 0
    (radialConjugationAmplitude α rc ξ z.1 * A * m) ^ 2 ≤
      (Cρ * (√3 * ((2 * c₀)⁻¹ * ε⁻¹ ^ 3 * 9 + 1))) ^ 2 *
        (ρ * actualBallEnergyDensity ε ℓ α v ξ q rc g z) *
          ballPhysicalDensity (radialOuterRadius ε ℓ α) ρ (ξ z.1) A := by
  intro A ρ m
  let d := radialConjugationAmplitude α rc ξ z.1
  let W := (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2.2).w z.1
  let S := ballPhysicalDensity (radialOuterRadius ε ℓ α) ρ (ξ z.1) A
  let K := (2 * c₀)⁻¹ * ε⁻¹ ^ 3
  let D := 3 * (K * (1 + 3 + 5) + 1) ^ 2
  have hA₀ : 0 < A := (H.coefficient (ξ z.1)).2.1
  have hA₁ : A ≤ 1 := (H.coefficient (ξ z.1)).2.2
  have hρ : 0 < ρ := joinedLinearBallRho_pos hε.le hψ.nonneg i _ _
  have hS : 0 ≤ S := div_nonneg (mul_nonneg (mul_nonneg hρ.le (sq_nonneg _)) hA₀.le) (sq_nonneg _)
  have hK : 0 ≤ K := by positivity
  have hξp := actualClock_pos H z.1 hz
  have hv₁ : |v (ξ z.1)| ≤ 1 := by
    have h := hv.bounds _ hξp
    rw [abs_of_pos h.1]
    linarith only [h.2, hα]
  obtain ⟨hW, ha, hpot⟩ := joinedLinear_cutoff_bounds (N := N) hε hε₁ hlog hα hα₄ hc₀ hv H hψ hPc
    i z.1 hz z.2.2
  have hpow : ε ^ (-131 / 64 : ℝ) ≤ ε⁻¹ ^ 3 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have ha' : |(joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2.2).a z.1| ≤ K * W :=
    ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hW.le)
  obtain ⟨hU, hV, hF, -⟩ := energy_fields hv H g z.1 hz z.2
  have hm := ballMultiplier_sq_le (f := g z.2) (τ := 0) (by rwa [abs_of_pos hA₀]) hK
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 5) hW.le ha'
    (joinedComparison_ball_drift hα.le hα₄ hv₁) hpot hU hV hF
  have hup : d ^ 2 * A * W ≤ Cρ * S := by
    refine (joinedLinear_density_upper hε hv H hψ.nonneg i z.1 hz z.2.2).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hS
    exact mul_le_of_le_one_right hCρ.le (Real.rpow_le_one hε.le hε₁ (by norm_num))
  have hsq : (d ^ 2 * A * W) ^ 2 ≤ (Cρ * S) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sq_nonneg _) hA₀.le) hW.le) hup 2
  set X := ((g z.2).U z.1 0 / joinedRegularAmplitude rc ξ q z.1 -
    ((actualBallCoefficients α v ξ).s - (actualBallCoefficients α v ξ).s ^ 2 * v (ξ z.1)) *
      ((g z.2).V z.1 0 / joinedRegularAmplitude rc ξ q z.1) -
    (Real.coth (ξ z.1) - (actualBallCoefficients α v ξ).B) *
      ((g z.2).F z.1 0 / joinedRegularAmplitude rc ξ q z.1)) / A with hX
  set Q := X ^ 2 + ((g z.2).V z.1 0 / joinedRegularAmplitude rc ξ q z.1) ^ 2 +
    ((g z.2).F z.1 0 / joinedRegularAmplitude rc ξ q z.1) ^ 2 with hQ
  have hQ₀ : 0 ≤ Q := by positivity
  have hE : S * Q ≤ ρ * actualBallEnergyDensity ε ℓ α v ξ q rc g z := by
    have hS' : S = ρ * ballPhysicalDensity (radialOuterRadius ε ℓ α) 1 (ξ z.1) A := by
      dsimp only [S, ballPhysicalDensity]
      ring
    rw [hS', mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) ?_) hρ.le
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) hA₀.le) (sq_nonneg _)
  have hB : (Cρ * (√3 * (K * 9 + 1))) ^ 2 = Cρ ^ 2 * D := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    dsimp only [D]
    ring
  calc
    (d * A * m) ^ 2 = (d * A) ^ 2 * m ^ 2 := mul_pow _ _ _
    _ ≤ (d * A) ^ 2 * ((d * W) ^ 2 * D * Q) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = (d ^ 2 * A * W) ^ 2 * (D * Q) := by ring
    _ ≤ (Cρ * S) ^ 2 * (D * Q) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = Cρ ^ 2 * D * (S * Q) * S := by ring
    _ ≤ Cρ ^ 2 * D * (ρ * actualBallEnergyDensity ε ℓ α v ξ q rc g z) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hS
    _ = _ := by rw [← hB]

/-- The powers of `ε` in the ball load. -/
private theorem load_power_le {K C I : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (hsmall : C * (√3 * (K * 9 + 1)) * ε ^ 1 ≤ 1) :
    C * (√3 * (K * ε⁻¹ ^ 3 * 9 + 1)) * √(ε⁻¹ ^ 49 * I) ≤ ε⁻¹ ^ 28 * √(ε⁻¹ * I) := by
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hi₀ : 0 < ε⁻¹ := inv_pos.2 hε
  have h₁ : √(ε⁻¹ ^ 49 * I) = ε⁻¹ ^ 24 * √(ε⁻¹ * I) := by
    rw [show ε⁻¹ ^ 49 * I = (ε⁻¹ ^ 24) ^ 2 * (ε⁻¹ * I) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h₂ : K * ε⁻¹ ^ 3 * 9 + 1 ≤ (K * 9 + 1) * ε⁻¹ ^ 3 := by
    have := one_le_pow₀ hi (n := 3)
    linarith only [this]
  have h₃ : C * (√3 * (K * 9 + 1)) ≤ ε⁻¹ := by
    rw [pow_one] at hsmall
    rwa [← one_div, le_div_iff₀ hε]
  rw [h₁, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    _ ≤ C * (√3 * ((K * 9 + 1) * ε⁻¹ ^ 3)) * ε⁻¹ ^ 24 := by gcongr
    _ = C * (√3 * (K * 9 + 1)) * ε⁻¹ ^ 27 := by ring
    _ ≤ ε⁻¹ * ε⁻¹ ^ 27 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = ε⁻¹ ^ 28 := by ring

/-- Section 5.4, (5.40), the ball term. For the actual radial solution, all small `ε`, every
localization exponent `N ≥ 5` and every center of the weight, the weight one included, the pairing
of the ball multiplier `a₁ F_r + t (D_a F - F)` (`D_a` is the derivative in the slow time) with an
arbitrary physical source, multiplied by `d_b A_b`, is integrable and is at most `ε ^ (-28)` times
the `L²` norm of the source with the weight `ρ` times the square root of `ε⁻¹` times the ball bulk.
The source is only assumed measurable and square integrable for the weighted volume. -/
theorem eventually_joinedLinearBall_load_le {ℓ a₀ Cρ L : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀)
    (hCρ : 0 < Cρ) {ψ : ℝ → ℝ} (hψ : IsControlledBallCutoff ψ L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {rc : ℝ} {ξ q : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ N : ℕ, 5 ≤ N → ∀ (i : Option UnitSphere) (Ω : ℝ × ℝ)
        {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ}, IsSmoothBallField rc Ω Fb Ub Vb →
      let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
      let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
      let ν := (volume.restrict (Ioc 0 rc)).prod μ
      let p := joinedLinearBallWeights ε ℓ α v ξ rc N ψ i
      let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (g z) (p z.2) r 0 ∂μ
      let density := fun z : ℝ × Z => ballPhysicalDensity (radialOuterRadius ε ℓ α)
        (joinedLinearBallRho ε N ψ ξ i z.1 z.2.2) (ξ z.1) (radialA α (v (ξ z.1)))
      ∀ {source : ℝ × Z → ℝ}, AEMeasurable source ν →
        Integrable (fun z => density z * source z ^ 2) ν →
        Integrable (fun z => joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
            ballMultiplier (g z.2) (p z.2.2) z.1 0 * source z) ν ∧
        |∫ z, joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
            ballMultiplier (g z.2) (p z.2.2) z.1 0 * source z ∂ν| ≤
          ε⁻¹ ^ 28 * √(∫ z, density z * source z ^ 2 ∂ν) * √(ε⁻¹ * Ib) := by
  let c₀ := min 1 (ℓ / 16)
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_radialOuterCoefficients hℓ, eventually_joinedLinearBall_energy_le hℓ ha₀ hCρ hψ,
    eventually_mul_pow_le (A := Cρ * (√3 * ((2 * c₀)⁻¹ * 9 + 1))) (B := 1) one_pos 1 one_ne_zero]
    with ε hε hε₂ houter henergy hsmall
  intro α hα hαsmall hround v hv rc ξ q H N hN i Ω Fb Ub Vb hball g μ ν p Ib density source hs hsi
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hα₄ : α ≤ 1 / 4 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [hαsmall, h5]
  have hlog : 0 < Real.log ε⁻¹ :=
    Real.log_pos ((one_lt_inv₀ hε).2 (hε₂.2.trans (by norm_num)))
  have hPc : c₀ * ε ^ 2 ≤
      (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc := by
    obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, -⟩ :=
      houter α hα (by linarith only [hα₄]) hround (abs_log_rounded_radial_scale_sub_inv_le hα
        (by linarith only [hα₄]) (mul_pos (pow_pos hε _) hℓ) hround)
        v hv.smooth hv.equation hv.compare
    replace hK : 1 ≤ radialCut ε := hK
    refine (hcoeff _ ⟨?_, le_rfl⟩).2.2.2.1
    change -3 * radialCut ε / ε ≤ (radialCut ε - 1) / ε
    exact div_le_div_of_nonneg_right (by linarith only [hK]) hε.le
  obtain ⟨hIb, hE⟩ := henergy α hα hαsmall hround v hv H N hN i Ω hball
  have hmem : ∀ᵐ z ∂ν, z.1 ∈ Ioc 0 rc := joined_ae_radius _
  have hint := isJoinedLinearBallIntegrable (N := N) hε hlog ha₀ hv H hψ.toIsBallAngularCutoff i hball
  have hA : Continuous (fun r => radialA α (v (ξ r))) := (H.contDiff_jacobian hv).continuous
  have hdm : AEMeasurable density ν := (measurable_density (continuous_joinedLinearBallRho hε.le
    hψ.smooth.continuous hψ.nonneg H.smooth.continuous i) hA H.smooth.continuous
      (radialOuterRadius ε ℓ α)).aemeasurable
  have hkm : AEMeasurable (fun z : ℝ × Z => radialConjugationAmplitude α rc ξ z.1 *
      radialA α (v (ξ z.1)) * ballMultiplier (g z.2) (p z.2.2) z.1 0) ν :=
    ((aemeasurable_amplitude hv H _).mul (hA.measurable.comp measurable_fst).aemeasurable).mul
      (aemeasurable_multiplier (f := g) (p := fun z : Z => p z.2) hint.a_cont hint.w_cont
        hball.cont_F hball.cont_U hball.cont_V)
  have hdpos : ∀ᵐ z ∂ν, 0 < density z := by
    filter_upwards [hmem] with z hz
    exact div_pos (mul_pos (mul_pos (joinedLinearBallRho_pos hε.le hψ.nonneg i _ _)
      (pow_pos (Real.sinh_pos_iff.mpr (actualClock_pos H z.1 hz)) 2)) (H.coefficient (ξ z.1)).2.1)
        (pow_pos (div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε) 2)
  obtain ⟨h₁, h₂⟩ := weighted_pairing_le (by positivity) hdm hkm hs hdpos
    (hmem.mono fun z hz => load_kernel_sq_le (N := N) hε hε₁ hlog hα hα₄ hc₀ hCρ hv H hψ hPc i g z hz)
    (integrable_joinedLinearBall_energy (N := N) hε ha₀ hv H hψ.smooth.continuous hψ.nonneg i hball
      (joinedAngularArea (radialOuterRadius ε ℓ α))) hsi
  have hae : (fun z : ℝ × Z => joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
      ballMultiplier (g z.2) (p z.2.2) z.1 0 * source z) =ᵐ[ν] fun z =>
        radialConjugationAmplitude α rc ξ z.1 * radialA α (v (ξ z.1)) *
          ballMultiplier (g z.2) (p z.2.2) z.1 0 * source z := by
    filter_upwards [hmem] with z hz
    rw [actualClock_amplitude_eq hv H hz]
  refine ⟨h₁.congr hae.symm, (congrArg abs (integral_congr_ae hae)).trans_le (h₂.trans ?_)⟩
  rw [mul_right_comm (ε⁻¹ ^ 28)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    (load_power_le (I := Ib) hε hε₁ hCρ.le hsmall)
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hε 49), mul_comm]
  exact hE

end NLW
