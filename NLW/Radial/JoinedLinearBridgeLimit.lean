module

public import NLW.Radial.JoinedLinearBridgeWeights
import all NLW.Radial.BasicBCloseConnectPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # The ball integrals of the weight one as limits of the localized ones

Proposition 5.4 for the constant weight. At fixed `ε` in `(0, 1)` let the localization exponent `N`
tend to infinity. Near the center the localized multipliers do not depend on `N`, and away from it
the densities converge uniformly. Hence the ball pairing and the ball bulk of the localized weights
converge to those of the weight one.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere
local notation "Rot" => EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Dominated convergence on a strip for densities which are continuous in a parameter away from
the center and do not depend on the parameter near the center. -/
private theorem tendsto_strip {rc δ : ℝ} (hδ : 0 < δ) (hδc : δ ≤ rc) {G : ℝ × ℝ × Z → ℝ}
    (hG : ContinuousOn G (Ioc 0 rc ×ˢ univ))
    (h₀ : ∀ r ∈ Ioo 0 δ, ∀ (t : ℝ) (z : Z), G (r, t, z) = G (r, 0, z)) {μ : Measure Z}
    [IsFiniteMeasure μ]
    (hi : Integrable (fun q : ℝ × Z => G (q.1, 0, q.2)) ((volume.restrict (Ioc 0 rc)).prod μ))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (ht₁ : ∀ n, t n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∫ r in 0..rc, ∫ z, G (r, t n, z) ∂μ) atTop
      (𝓝 (∫ r in 0..rc, ∫ z, G (r, 0, z) ∂μ)) := by
  have : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hrc : 0 ≤ rc := hδ.le.trans hδc
  let ν := (volume.restrict (Ioc 0 rc)).prod μ
  have hsub : Icc δ rc ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set Z)) ⊆ Ioc 0 rc ×ˢ univ :=
    prod_mono (fun r hr => ⟨hδ.trans_le hr.1, hr.2⟩) (subset_univ _)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).exists_bound_of_continuousOn
    (hG.mono hsub)
  have hmem : ∀ᵐ q ∂ν, q.1 ∈ Ioc 0 rc :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hslice (s : ℝ) : AEStronglyMeasurable (fun q : ℝ × Z => G (q.1, s, q.2)) ν := by
    have h : ContinuousOn (fun q : ℝ × Z => G (q.1, s, q.2)) (Ioc 0 rc ×ˢ univ) :=
      hG.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, mem_univ _⟩
    have h₁ := h.aestronglyMeasurable (μ := (volume : Measure ℝ).prod μ)
      (measurableSet_Ioc.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h₁
  have hbound (n : ℕ) : ∀ᵐ q ∂ν, ‖G (q.1, t n, q.2)‖ ≤ ‖G (q.1, 0, q.2)‖ + |C| := by
    filter_upwards [hmem] with q hq
    rcases lt_or_ge q.1 δ with h | h
    · rw [h₀ q.1 ⟨hq.1, h⟩ (t n) q.2]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · exact ((hC (q.1, t n, q.2) ⟨⟨h, hq.2⟩, ht₁ n, mem_univ _⟩).trans (le_abs_self C)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  have hB : Integrable (fun q : ℝ × Z => ‖G (q.1, 0, q.2)‖ + |C|) ν := hi.norm.add (integrable_const _)
  have hlim : ∀ᵐ q ∂ν, Tendsto (fun n => G (q.1, t n, q.2)) atTop (𝓝 (G (q.1, 0, q.2))) := by
    filter_upwards [hmem] with q hq
    have h : ContinuousOn (fun s : ℝ => G (q.1, s, q.2)) univ :=
      hG.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun _ _ => ⟨hq, mem_univ _⟩
    exact ((continuousOn_univ.mp h).tendsto 0).comp ht
  have h := tendsto_integral_of_dominated_convergence _ (fun n => hslice (t n)) hB hbound hlim
  have hconv {F : ℝ × Z → ℝ} (hF : Integrable F ν) :
      ∫ q, F q ∂ν = ∫ r in 0..rc, ∫ z, F (r, z) ∂μ := by
    rw [integral_prod _ hF, intervalIntegral.integral_of_le hrc]
  rw [hconv hi] at h
  refine h.congr fun n => hconv (hB.mono' (hslice (t n)) (hbound n))

/-- The densities depend only on the germs of the multipliers at the radius. -/
private theorem densities_congr (b : BallCoefficients) (f : BallFields Rot) {p p' : BallWeights Rot}
    {r : ℝ} (hw : p.w =ᶠ[𝓝 r] p'.w) (ha : p.a =ᶠ[𝓝 r] p'.a) (hGw : p.Gw r = p'.Gw r)
    (hGa : p.Ga r = p'.Ga r) : b.multiplierPairing f p r 0 = b.multiplierPairing f p' r 0 ∧
      b.multiplierBulk f p r 0 = b.multiplierBulk f p' r 0 := by
  have h (k : ℝ → ℝ) : deriv (fun y => p.a y * k y) r = deriv (fun y => p'.a y * k y) r :=
    (ha.mul (EventuallyEq.refl _ k)).deriv_eq
  constructor
  · rw [BallCoefficients.multiplierPairing, BallCoefficients.multiplierPairing, hw.eq_of_nhds,
      ha.eq_of_nhds]
  · simp only [BallCoefficients.multiplierBulk, BallCoefficients.radialBulk,
      BallCoefficients.temporalBulk, hw.eq_of_nhds, ha.eq_of_nhds, hw.deriv_eq, ha.deriv_eq,
      hw.deriv.deriv_eq, h, hGw, hGa]

/-- Proposition 5.4: at fixed `ε` in `(0, 1)` the ball pairing and the ball bulk of a smooth ball
field with the localized weights of exponent `N` converge to those with the weight one as `N` tends
to infinity. -/
theorem tendsto_joinedLinearBall_integrals {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {Ω : ℝ × ℝ}
    {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (ha₀ : 0 < a₀)
    (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hψ : IsBallAngularCutoff ψ) (hball : IsSmoothBallField rc Ω Fb Ub Vb) (ystar : UnitSphere)
    (area : ℝ≥0) (n : ℕ) :
    let b := actualBallCoefficients α v ξ
    let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
    let p := fun (N : ℕ) (i : Option UnitSphere) (z : Z) =>
      joinedLinearBallWeights ε ℓ α v ξ rc N ψ i z.2
    let μ := area • outerTransverseMeasure
    Tendsto (fun N => ∫ r in 0..rc, ∫ z, b.multiplierPairing (g z) (p N (some ystar) z) r 0 ∂μ) atTop
        (𝓝 (∫ r in 0..rc, ∫ z, b.multiplierPairing (g z) (p n none z) r 0 ∂μ)) ∧
      Tendsto (fun N => ∫ r in 0..rc, ∫ z, b.multiplierBulk (g z) (p N (some ystar) z) r 0 ∂μ) atTop
        (𝓝 (∫ r in 0..rc, ∫ z, b.multiplierBulk (g z) (p n none z) r 0 ∂μ)) := by
  intro b g p μ
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).2 hε₁)
  let P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc
  let γ := joinedClockRate ε (radialConjugationB α) ξ fun s => radialA α (v (ξ s))
  let w := fun z : ℝ × Z => joinedLinearFamily ε P rc ψ ξ γ (ystar : Space) (z.1, z.2.2)
  have hγ : ContDiff ℝ ∞ γ := contDiff_joinedClockRate H.smooth (H.contDiff_jacobian hv)
  have hsome (N : ℕ) (z : Z) : p N (some ystar) z = w (ε ^ N, z) :=
    actualBallWeights_eq_family N ystar z.2
  have hnone (z : Z) : p n none z = w (0, z) := joinedLinearBallWeights_none_eq_family n ystar z.2
  obtain ⟨hpair, hbulk⟩ := continuousOn_joinedLinearFamily_densities (P := P) (ystar : Space) hv H hψ
    hγ hball
  obtain ⟨δ, hδ, -, hδc, hδstrip⟩ := exists_axis_scale (ε := ε) H.time_pos H.smooth.continuous
    H.zero fun r hr h => (H.strip r hr h).1
  have hI := isJoinedLinearBallIntegrable (ℓ := ℓ) hε hlog ha₀ hv H hψ n none hball
  have hcenter (r : ℝ) (hr : r ∈ Ioo 0 δ) (t : ℝ) (z : Z) :
      b.multiplierPairing (g z) (w (t, z)) r 0 = b.multiplierPairing (g z) (w (0, z)) r 0 ∧
        b.multiplierBulk (g z) (w (t, z)) r 0 = b.multiplierBulk (g z) (w (0, z)) r 0 := by
    have hW (s : ℝ) (hs : s ∈ Ioo 0 δ) (x : Space) :
        joinedLinearFamilyWeight ε rc ψ ξ γ ystar (t, s, x) =
          joinedLinearFamilyWeight ε rc ψ ξ γ ystar (0, s, x) := by
      simp only [joinedLinearFamilyWeight, hψ.zero (ξ s) (hδstrip s ⟨hs.1, hs.2.le⟩).1, zero_mul,
        mul_zero]
    have hA (s : ℝ) (hs : s ∈ Ioo 0 δ) (x : Space) :
        joinedLinearFamilyRadial ε P rc (ξ rc) ystar (t, s, x) =
          joinedLinearFamilyRadial ε P rc (ξ rc) ystar (0, s, x) := by
      simp only [joinedLinearFamilyRadial, ballRadialCutoff_eq_zero (sq_pos_of_pos hlog)
        (hδstrip s ⟨hs.1, hs.2.le⟩).2.le, mul_zero]
    have hnear : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 δ := isOpen_Ioo.mem_nhds hr
    refine densities_congr b (g z) (hnear.mono fun s hs => hW s hs _)
      (hnear.mono fun s hs => hA s hs _) ?_ ?_
    · exact congrArg (fun k : Space → ℝ => outerRotationGradient 1 k z.2) (funext (hW r hr))
    · exact congrArg (fun k : Space → ℝ => outerRotationGradient 1 k z.2) (funext (hA r hr))
  have ht : Tendsto (fun N : ℕ => ε ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hε.le hε₁
  have ht₁ (N : ℕ) : ε ^ N ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hε.le N, pow_le_one₀ hε.le hε₁.le⟩
  have hμ {F : ℝ × Z → ℝ} (hF : Integrable F ((volume.restrict (Ioc 0 rc)).prod
      outerTransverseMeasure)) : Integrable F ((volume.restrict (Ioc 0 rc)).prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_smul_right]
    exact hF.smul_measure_nnreal
  simp only [hsome, hnone]
  constructor
  · refine tendsto_strip hδ hδc hpair (fun r hr t z => (hcenter r hr t z).1) (hμ ?_) ht ht₁
    refine hI.pairing.congr (Eventually.of_forall fun q => ?_)
    exact congrArg (fun p => b.multiplierPairing (g q.2) p q.1 0) (hnone q.2)
  · refine tendsto_strip hδ hδc hbulk (fun r hr t z => (hcenter r hr t z).2) (hμ ?_) ht ht₁
    refine hI.bulk.congr (Eventually.of_forall fun q => ?_)
    exact congrArg (fun p => b.multiplierBulk (g q.2) p q.1 0) (hnone q.2)

end NLW
