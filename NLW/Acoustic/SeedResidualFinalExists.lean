module

public import NLW.Acoustic.SeedResidualFinalMain
public import NLW.Acoustic.SeedResidualFinalSmall
public import NLW.Acoustic.SeedChirpSourceBase
import NLW.Acoustic.SeedSourceActualSlope
import NLW.Acoustic.BaseFamilySeedEstSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence of the residual slots of the solver for all small `ε`

The contraction in the proof of Proposition 6.1, with the damping `δ`. For all small `ε` there is a
damping source, which depends only on the parameters, the profile `g` and the base, such that every
solver of the seed with this damping source, with the limits of the operators of smooth fields as
trial operators, with a trial ball of radius `r`, `2 r ≤ ε ^ c`, and with an undamped source of the
prescribed values has residual slots. The hypotheses on the readout and on the segments are
`SeedResidualFinalReadout` and `SeedResidualFinalSegments`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Cover" => Angles × ℝ × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

open JoinedParams (hyperbolicRadius SeedTheory)

section Profile

variable {q : JoinedParams} {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g)

include hg

/-- The radial background is spacelike with the margin `α`. -/
theorem SeedTrialOpProfile.seedResidual_gap (x : Space) :
    q.α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 := by
  have hα₁ : q.α < 1 := q.alpha_lt.trans (by norm_num)
  have h₀ : q.v 0 = 0 := by
    have h := q.slope.odd 0
    rw [neg_zero] at h
    linarith only [h]
  have hslope : ∀ t ≥ 0, q.α ≤ 1 - deriv g t ^ 2 := by
    rw [hg.slope]
    exact fun t ht => radial_slope_gap q.alpha_pos hα₁ h₀ (fun x hx => q.slope.bounds x hx) ht
  exact hyperboloidReferenceHeight_spacelike (hg.smooth.of_le (by simp)) hg.even hslope x

/-- The values of an undamped source which is zero on the ball for `κ ≥ K` and is `ε d_b` times the
source of the outer prescription for `low < κ < K`. The source of the physical prescription without
damping is zero off the axis, because the radial background is an exact solution. -/
theorem SeedTrialOpProfile.seedResidual_undamped_value {P : Cover → ℝ} {low : ℝ} {s : Ball × Smooth}
    (h₀ : ∀ y : Slow, q.K ≤ q.ballKappa y.2 → (s.1 : Slow → ℝ) y = 0)
    (h₁ : ∀ y : Slow, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
      ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
        (s.2 : Outer → ℝ) (q.readPoint y) = q.ε * q.amplitudeAt (hyperbolicRadius y.2) *
          seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P e y) :
    SeedResidualFinalSourceValue q low s (seedInputsBallSource q.α q.ε 0 g stdBasis)
      (seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P) where
  ball_eq y hy hκ := by
    have hα₁ : q.α < 1 := q.alpha_lt.trans (by norm_num)
    have hαL : q.α * q.L < 1 := by
      have h₂ := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
      rwa [mul_one] at h₂
    have hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField q.α x (deriv g x)) x := by
      rw [hg.slope]
      exact q.slope.seedSource_hasDerivAt q.alpha_pos hα₁
    rw [h₀ y hκ, seedInputsBallSource_zero_eq_zero q.alpha_pos hα₁ q.L_pos hαL hg.smooth
        hg.even hode
      hg.seedResidual_gap stdBasis hy]
  outer_eq y h₂ h₃ e he := by
    rw [h₁ y h₂ h₃ e he]
    ring

end Profile

/-- The outer representation of an inward correction vanishes on the unit sphere for
`K / 2 < κ < K`, because of the cutoff of the correction. -/
theorem SeedTrialOpRepresents.seedResidual_support {q : JoinedParams} {U : Cover → ℝ} {A : Smooth}
    (hU : SeedTrialOpRepresents q U A) (hK : 2 ≤ q.K) (w : Outer) (hw : ‖w.2.2‖ = 1)
    (h₁ : 1 / 2 * q.K < 1 + q.ε * w.1) (h₂ : 1 + q.ε * w.1 < q.K) : (A : Outer → ℝ) w = 0 := by
  have h₃ : 0 ≤ q.ε ^ (1 / 8 : ℝ) := Real.rpow_nonneg q.eps_pos.le _
  have h₄ : 1 / 2 ≤ (1 + q.ε * w.1) / q.K := (le_div_iff₀ q.K_pos).2 h₁.le
  rw [hU w hw (by linarith only [h₁, hK, h₃]) h₂, inwardRadialCutoff,
    Real.smoothTransition.zero_of_nonpos (by linarith only [h₄]), zero_mul]

/-- The contraction in the proof of Proposition 6.1, with the damping `δ`: the residual slots for
all small `ε`.

Let `10 ≤ m` and `2 ≤ a`. There is an exponent `c`, which depends on `m` and `a`, such that for all
small `ε`, all parameters `q` with a rounded odd exponent and a velocity of size at most `Ω₀`, every
radial profile `g`, and every base `A`, `P₁`, `U` with the conditions `SeedTrialOpCorrection`,
`SeedTrialOpWaveBase` and `SeedTrialOpRepresents`, with `P₁ = 0` for `κ > K / 2`, there is a smooth
joined source `s₁` with the following property. Let `P` be the approximation which `A` represents
above the height `low ≥ 1 - ε ^ (1/8) / 2`. For every solver `h` of the seed whose damping source is
`s₁`, whose undamped source is a smooth joined source which is zero on the ball for `κ ≥ K` and has
the values of the outer prescription for `low < κ < K`, whose trial operators are the limits of the
operators of smooth fields, and whose radius satisfies `2 r ≤ ε ^ c`, and for every readout with
`SeedResidualFinalReadout` and `SeedResidualFinalSegments`, the residual slots exist. -/
theorem exists_eventually_seedResidualSlots {m a : ℕ} (hm : 10 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (A P₁ : Smooth) (U : Cover → ℝ),
          SeedTrialOpCorrection (m + 3) a q A → SeedTrialOpWaveBase (m + 2) a q A P₁ →
          SeedTrialOpRepresents q U A →
          (∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) →
          ∃ s₁ : q.sourceSpace, ∀ (P : Cover → ℝ) (low : ℝ), SeedResidualFinalBase q P A low →
            1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low → ∀ (y₀ : UnitSphere) {mid c' : ℕ}
            {Ev Ed : q.FieldSlots m (some y₀) →
                q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
            {r cap t t' d b : ℝ} (s₀ : q.sourceSpace)
            (h : SeedTheory q P₁ m mid c' y₀ Ev Ed (q.seedSourceOf m y₀ s₀) (q.seedSourceOf m y₀ s₁)
              r cap t t' d b), 2 * r ≤ ε ^ c →
            SeedTrialOpIsLimit q m y₀ r (seedTrialOpTotal q g A P₁) Ev →
            SeedTrialOpIsLimit q m y₀ r (seedTrialOpTotalDamping q g A) Ed →
            (∀ y : Slow, q.K ≤ q.ballKappa y.2 → ((s₀ : Ball × Smooth).1 : Slow → ℝ) y = 0) →
            (∀ y : Slow, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
              ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
                ((s₀ : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) =
                  q.ε * q.amplitudeAt (hyperbolicRadius y.2) *
                      seedInputsOuterSource q.α q.L q.K q.ε 0
                    q.Ω (seedRadialPotential q.α q.L g) P e y) →
            ∀ rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ),
              SeedResidualFinalReadout h low rd →
              SeedResidualFinalSegments q g P low
                {f | ∃ v ∈ h.solver.ball, f = graphTrialSeedLift (rd (h.solver.mid v))} →
              Nonempty (SeedCoreResidualSlots h.solver (q.fieldJet m (some y₀)) rd q.α q.L
                  q.K q.ε low
                q.Ω g P (fun θ : Angles => seedResidualBox θ (Real.sinh (radialXi q.α q.L low)))
                (fun θ => seedResidualMeasure θ (Real.sinh (radialXi q.α q.L low)))) := by
  obtain ⟨c, hdata⟩ := exists_eventually_seedResidual_data hm ha
  refine ⟨c, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hdata ℓ Ω₀ hℓ, eventually_exists_seedChirpSource a Ω₀ hℓ,
    tendsto_radialCut_atTop.eventually_ge_atTop 2] with ε hdata hchirp hK₂
  intro p hp hpε q hε hqℓ hα hΩ g hg A P₁ U hA hP hU hP₁
  have hsupp := hU.seedResidual_support (by rw [JoinedParams.K, hε]; exact hK₂)
  obtain ⟨s, hs, hball, houter⟩ := hchirp p hp hpε q hε hqℓ hα hΩ U A (hA.of_le (by omega)) hU g hg
  refine ⟨⟨s, hs⟩, fun P low hbase hcut y₀ mid c' Ev Ed r cap t t' d b s₀ h hr hEv hEd h₀ h₁ rd hrd
    hseg => ⟨?_⟩⟩
  have hr₀ : 0 ≤ 2 * r := mul_nonneg two_pos.le h.radius_pos.le
  exact seedResidualSlots h hrd hEv hEd
    (fun z hz => hdata p hp hpε q hε hqℓ hα hΩ g hg A P₁ hA hP hsupp P low hbase hcut y₀ hr₀
        hr z hz)
    hP.periodic hP₁ hseg rfl rfl (hg.seedResidual_undamped_value h₀ h₁)
    ⟨fun y _ _ => hball y, fun y h₂ h₃ e he => houter P low hbase hcut y h₂ h₃ e he⟩

end NLW
