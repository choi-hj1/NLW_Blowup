module

public import NLW.Acoustic.SeedResidualFinalValue
public import NLW.Acoustic.SeedResidualFinalSolver
public import NLW.Acoustic.SeedResidualFinalRead
public import NLW.Acoustic.BaseFamilySeedCoreRealization
import NLW.Acoustic.SeedResidualFinalMatch
import NLW.Acoustic.SeedResidualFinalSegment
import NLW.Acoustic.SeedResidualFinalTrialLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual slots of the solver of the joined linear theory

The contraction in the proof of Proposition 6.1, with the damping `δ`. For the solver
`SeedTheory.solver` whose trial operators are the limits of the operators of smooth trial fields,
the value of the operator in the low source space is, on every chart, the combination of the two
prescriptions which `SeedCoreResidualSlots` asks for (`seedResidual_operator_ae`; the source is
treated in `SeedResidualFinalMain`, `seedResidual_readSource_source`). The physical prescription is
the operator (6.1) in the variables of the ball, and the outer one is the same construction for the
scaled equation (3.5). The weights are `θ` for the physical and `(1 - θ) 4 κ / ε` for the outer
prescription, where `θ = seedTrialOpBlend` is zero for `κ ≤ 0.91 K` and one for `κ ≥ 0.94 K`.

The readout `rd` of the intermediate slots is any linear map with three properties: its values on
smooth fields above the height `low`, two continuous derivatives, and the bound of the derivatives
of order at most two by the slots.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

open JoinedParams (hyperbolicRadius SeedTheory)

/-- The hypotheses on the readout `rd` of the solver `h`, above the height `low`: its values on the
smooth joined fields, its regularity, and the bound of its derivatives of order at most two. -/
structure SeedResidualFinalReadout {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
    {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
    {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
    (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) (low : ℝ)
    (rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)) : Prop where
  value : ∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
    graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
      (q.readBall (v : Ball × Smooth) : Slow → ℝ) z
  smooth : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u))
  bounded : ∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
    ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖

/-- The hypotheses on the segments of the trial fields `f` read from the trial ball: the segment of
the physical prescription is nondegenerate for `κ ≥ K`, and the one of the outer prescription for
`low < κ < 3 K / 2`. -/
structure SeedResidualFinalSegments (q : JoinedParams) (g : ℝ → ℝ) (P : Cover → ℝ) (low : ℝ)
    (F : Set (Slow → ℝ)) : Prop where
  ball : ∀ f ∈ F, ∀ z : Slow, q.K ≤ seedInputsHeight q.α q.L z.2 →
    (acousticInteriorCartesianFirst stdBasis (fun q : ST => hyperboloidReferenceHeight g q.2)
        (0, z.2),
      acousticInteriorCartesianFirst stdBasis (seedInputsOrbit q.ε q.Ω f z.1) (0, z.2)) ∈
        seedChirpSegmentDomain seedInputsDomain (q.α * q.ε / 2)
  outer : ∀ f ∈ F, ∀ z ∈ seedInputsRegion q.α q.L low, seedInputsHeight q.α q.L z.2 < 3 / 2 * q.K →
    ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize z.2 : Space) →
      let jet := fun G : Chart → ℝ => scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) G 0
        (seedInputsHeight q.α q.L z.2) (sphereNormalize z.2) e
      ((seedInputsHeight q.α q.L z.2, acousticOuterFirst
          (jet (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P z.1))),
        ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField q.α q.L q.ε q.Ω f z.1)))) ∈
          seedChirpSegmentDomain (outerSeedChirpDomain q.α q.L) (q.ε / 2)

/-- The values of a smooth joined source on both sides of the interface: `ball` on the ball off the
axis for `κ ≥ K`, and `d_b ε outer` in the outer variables for `low < κ < K`. -/
structure SeedResidualFinalSourceValue (q : JoinedParams) (low : ℝ) (s : Ball × Smooth)
    (ball : Slow → ℝ)
    (outer : OrthonormalBasis (Fin 3) ℝ Space → Slow → ℝ) : Prop where
  ball_eq : ∀ y : Slow, y.2 ≠ 0 → q.K ≤ q.ballKappa y.2 → (s.1 : Slow → ℝ) y = ball y
  outer_eq : ∀ y : Slow, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
    ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
      (s.2 : Outer → ℝ) (q.readPoint y) =
        q.amplitudeAt (hyperbolicRadius y.2) * q.ε * outer e y

section Slots

variable {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
  {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
  {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
  (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) {m' a M : ℕ} {g : ℝ → ℝ}
  {P : Cover → ℝ} {A : Smooth} {low : ℝ} {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}
  (hrd : SeedResidualFinalReadout h low rd)
  (hEv : SeedTrialOpIsLimit q m y₀ r (seedTrialOpTotal q g A P₁) Ev)
  (hEd : SeedTrialOpIsLimit q m y₀ r (seedTrialOpTotalDamping q g A) Ed)
  (hdata : ∀ z : q.fieldSpace, SeedTrialOpInBall q m y₀ (2 * r) z →
    SeedResidualFinalData m' a M q g P A P₁ low z)
  (hP : P₁ ∈ smallPeriodic)
  (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
  (hseg : SeedResidualFinalSegments q g P low
    {f | ∃ v ∈ h.solver.ball, f = graphTrialSeedLift (rd (h.solver.mid v))})

include hrd hEv hEd hdata hP hP' hseg

/-- The contraction in the proof of Proposition 6.1, with the damping `δ`: for every trial field `v`
in the trial ball and every smooth joined field `w`, the value of the operator of the solver, read
on a chart, is almost everywhere above the height `low` the combination of the two prescriptions.
The trial operators are assumed to be the limits of the operators of the smooth trial fields, which
have the data `SeedResidualFinalData`; the large coefficient `P₁` is periodic and vanishes for `κ >
K / 2`; and the readout `rd` and the segments satisfy `SeedResidualFinalReadout` and
`SeedResidualFinalSegments`. -/
theorem seedResidual_operator_ae (δ : ℝ) {v : q.FieldSlots m (some y₀)} (hv : v ∈ h.solver.ball)
    (w : q.fieldSpace) (θ : Angles) (R : ℝ) (frame : Slow → OrthonormalBasis (Fin 3) ℝ Space)
    (hframe : ∀ z, frame z 0 = (sphereNormalize z.2 : Space)) :
    ∀ᵐ x : seedResidualBox θ R ∂seedResidualMeasure θ R, (x : Slow) ∈ seedInputsRegion q.α q.L low →
      q.readChart y₀ θ R (h.solver.operator δ v (q.fieldJet m (some y₀) w)) x =
        seedTrialOpBlend q.K (q.ballKappa (x : Slow).2) *
            seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis
            (graphTrialSeedLift (rd (h.solver.mid v)))
            (graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) w)))) x +
          (1 - seedTrialOpBlend q.K (q.ballKappa (x : Slow).2)) *
              (4 * q.ballKappa (x : Slow).2 / q.ε) *
            seedInputsOuterTrial q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P (frame x)
              (graphTrialSeedLift (rd (h.solver.mid v)))
              (graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) w)))) x := by
  have hK := q.K_pos
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hαL : q.α * q.L < 1 := by
    have h₁ := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
    rwa [mul_one] at h₁
  obtain ⟨z, hz⟩ := exists_seedTrialOpApprox h.radius_pos (v := v) hv
  obtain ⟨C, hC⟩ := hrd.bounded
  let s (n : ℕ) : Ball × Smooth := q.smoothOperator P₁
    (seedTrialOpTotal q g A P₁ (z n) + δ • seedTrialOpTotalDamping q g A (z n)) 0 0 w
  have hs (n : ℕ) : s n ∈ q.sourceSpace := by
    obtain ⟨k, η, h₁⟩ := (hdata (z n) (hz.ball n)).small
    obtain ⟨k', η', h₂⟩ := (hdata (z n) (hz.ball n)).smallDamping
    exact JoinedParams.seedResidual_operator_mem hP hP' h₁ h₂ δ w
  have hlim := ((q.readChart y₀ θ R).continuous.tendsto _).comp
    (h.seedResidual_tendsto_operator hEv hEd δ hz w)
  refine seedInputs_ae_eq_of_tendsto (S :=
      {x : seedResidualBox θ R | (x : Slow) ∈ seedInputsRegion q.α q.L low}) hlim
    (F := fun n x => q.readSource (s n) x)
    (fun n => (q.readChart_smooth y₀ θ R (hs n)).mono fun x hx _ => hx) fun x hx => ?_
  -- the point
  set y : Slow := (x : Slow) with hy
  have hreg : y ∈ seedInputsRegion q.α q.L low := hx
  have hlow : low < q.ballKappa y.2 := lt_seedInputsHeight hα hL hreg.2
  have hnhds : seedInputsRegion q.α q.L low ∈ 𝓝 y :=
      (isOpen_seedInputsRegion q.α q.L low).mem_nhds hreg
  have hgerm (u : q.fieldSpace) : (q.readBall (u : Ball × Smooth) : Slow → ℝ) =ᶠ[𝓝 y]
      graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) u))) := by
    filter_upwards [hnhds] with y' hy'
    exact (hrd.value u y' hy'.2.le).symm
  set f := graphTrialSeedLift (rd (h.solver.mid v)) with hf
  have hfF : f ∈ {f | ∃ v ∈ h.solver.ball, f = graphTrialSeedLift (rd (h.solver.mid v))} :=
      ⟨v, hv, rfl⟩
  have hfs : ContDiffAt ℝ 2 f y := (hrd.smooth _).contDiffAt
  obtain ⟨d₁, d₂⟩ := seedInputs_readout_tendsto rd hrd.smooth hC
    ((h.solver.mid.continuous.tendsto v).comp hz.tendsto) y
  have hFs (n : ℕ) : ContDiffAt ℝ 2 (q.readBall (z n : Ball × Smooth) : Slow → ℝ) y :=
    ((joinedSmoothAlgebra_contDiff _).of_le (by simp)).contDiffAt
  have e₁ : Tendsto (fun n => fderiv ℝ (q.readBall (z n : Ball × Smooth) : Slow → ℝ) y) atTop
      (𝓝 (fderiv ℝ f y)) := d₁.congr fun n => (hgerm (z n)).fderiv_eq.symm
  have e₂ : Tendsto (fun n =>
      fderiv ℝ (fderiv ℝ (q.readBall (z n : Ball × Smooth) : Slow → ℝ)) y) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) y)) := d₂.congr fun n => (hgerm (z n)).fderiv.fderiv_eq.symm
  have hbase := (hdata (z 0) (hz.ball 0)).base
  have hprof := (hdata (z 0) (hz.ball 0)).profile
  have hPy (hκ : q.ballKappa y.2 < q.K) :
      ContDiffAt ℝ 2 P (y.1, seedInputsHeight q.α q.L y.2, (sphereNormalize y.2 : Space)) :=
    hbase.smooth y.1 _ ⟨hlow, hκ⟩ _
  -- the values along the sequence
  have hval : ∀ᶠ n in atTop, q.readSource (s n) y =
      seedTrialOpBlend q.K (q.ballKappa y.2) * seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis
          (q.readBall (z n : Ball × Smooth) : Slow → ℝ)
          (graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) w)))) y +
        (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) * (4 * q.ballKappa y.2 / q.ε) *
          seedInputsOuterTrial q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P (frame y)
            (q.readBall (z n : Ball × Smooth) : Slow → ℝ)
            (graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) w)))) y := by
    have hev : ∀ᶠ n in atTop, q.ballKappa y.2 < q.K → let κ := seedInputsHeight q.α q.L y.2
        let jet := fun G : Chart → ℝ =>
          scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) G 0 κ (sphereNormalize y.2)
              (frame y)
        ((κ, acousticOuterFirst
            (jet (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P y.1))),
          ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField q.α q.L q.ε q.Ω
            (q.readBall (z n : Ball × Smooth) : Slow → ℝ) y.1)))) ∈
              seedChirpSegmentDomain (outerSeedChirpDomain q.α q.L) (q.ε / 2) := by
      by_cases hκ : q.ballKappa y.2 < q.K
      · exact (seedResidual_eventually_outer_segment hα hL (frame y) hreg.1 hFs hfs e₁ e₂
          (hseg.outer f hfF y hreg (hκ.trans (by linarith only [hK])) _ (hframe y))).mono fun _
              hn _ => hn
      · exact Eventually.of_forall fun _ hκ' => absurd hκ' hκ
    filter_upwards [hev] with n hn
    rw [(hdata (z n) (hz.ball n)).readSource_eq δ w hlow (hframe y) hn,
      seedResidual_ballTrial_congr (Eventually.of_forall fun _ => rfl) (hgerm w),
      seedResidual_outerTrial_congr hα hL _ (frame y) hreg.1 (Eventually.of_forall fun _ =>
          rfl) (hgerm w)]
  refine Tendsto.congr' (hval.mono fun _ hn => hn.symm) (Tendsto.add ?_ ?_)
  · by_cases hκ : 9 / 10 * q.K < q.ballKappa y.2
    · have hball : (acousticInteriorCartesianFirst stdBasis
          (fun q : ST => hyperboloidReferenceHeight g q.2) (0, y.2),
            acousticInteriorCartesianFirst stdBasis (seedInputsOrbit q.ε q.Ω f y.1) (0, y.2)) ∈
              seedChirpSegmentDomain seedInputsDomain (q.α * q.ε / 2) := by
        rcases le_or_gt q.K (q.ballKappa y.2) with hκK | hκK
        · exact hseg.ball f hfF y hκK
        · exact seedResidual_ball_segment hα hL hαL hK hprof.smooth hprof.even (hrd.smooth _)
            stdBasis
            hreg.1 (show q.K / 2 < q.ballKappa y.2 by linarith only [hκ, hK]) (fun _ => hPy hκK)
              (hseg.outer f hfF y hreg (hκK.trans (by linarith only [hK])))
      exact (seedResidual_tendsto_ballTrial stdBasis hball hFs hfs e₁ _).const_mul _
    · rw [seedTrialOpBlend_eq_zero hK (by linarith only [not_lt.1 hκ, hK])]
      simp only [zero_mul]
      exact tendsto_const_nhds
  · by_cases hκ : q.ballKappa y.2 < q.K
    · exact (seedResidual_tendsto_outerTrial hα hL (frame y) hreg.1 hFs hfs e₁ e₂
        (hseg.outer f hfF y hreg (hκ.trans (by linarith only [hK])) _ (hframe y)) _).const_mul _
    · rw [seedTrialOpBlend_eq_one hK (by linarith only [not_lt.1 hκ, hK]), sub_self]
      simp only [zero_mul]
      exact tendsto_const_nhds

end Slots

end NLW
