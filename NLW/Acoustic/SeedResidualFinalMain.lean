module

public import NLW.Acoustic.SeedResidualFinalInstance
public import NLW.Acoustic.BaseFamilySeedCoreSlots
import NLW.Acoustic.SeedResidualFinalMatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The structure of the residual slots for the solver of the seed

The contraction in the proof of Proposition 6.1, with the damping `δ`. This file assembles
`SeedCoreResidualSlots` for the solver `SeedTheory.solver`. The charts are the sets of points with
angles at distance less than `1 / 2` from given angles and with `κ > low`. The hypotheses are: the
trial operators are the limits of the operators of smooth trial fields; the smooth fields of the
trial ball of twice the radius have the data `SeedResidualFinalData`; the large coefficient `P₁` is
periodic and vanishes for `κ > K / 2`; the readout has the properties `SeedResidualFinalReadout`;
the segments of the trial fields are nondegenerate (`SeedResidualFinalSegments`); and the two
sources of the solver are smooth joined sources with the values of the two prescriptions
(`SeedResidualFinalSourceValue`).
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
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

open JoinedParams (hyperbolicRadius SeedTheory)

section Source

variable {q : JoinedParams} {g : ℝ → ℝ}
    {P : Cover → ℝ} {A : Smooth} {low : ℝ} {s₀ s₁ : Ball × Smooth}

/-- The value of the source with the damping `δ`, read in the variables of the ball, at a point
above the height `low`. The smooth sources `s₀` and `s₁` are assumed to have the values of the
undamped source and of the damping part in the two prescriptions. The base is assumed nondegenerate
at the point in the null chart if `κ < K`. -/
theorem seedResidual_readSource_source (hg : SeedTrialOpProfile q g)
    (hbase : SeedResidualFinalBase q P A low)
    (h₀ : SeedResidualFinalSourceValue q low s₀ (seedInputsBallSource q.α q.ε 0 g stdBasis)
      (seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P))
    (h₁ : SeedResidualFinalSourceValue q low s₁ (seedEstBallChirp q.α q.ε g stdBasis)
      (seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P))
    (δ : ℝ) {y : Slow} (hy : y ∈ seedInputsRegion q.α q.L low)
        {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize y.2 : Space))
    (hnd : q.ballKappa y.2 < q.K → (seedInputsHeight q.α q.L y.2, acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
        (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P y.1) 0
          (seedInputsHeight q.α q.L y.2) (sphereNormalize y.2) e)) ∈ outerSeedChirpDomain q.α q.L) :
    q.readSource (s₀ + δ • s₁) y =
      seedTrialOpBlend q.K (q.ballKappa y.2) * seedInputsBallSource q.α q.ε δ g stdBasis y +
        (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) * (4 * q.ballKappa y.2 / q.ε) *
          seedInputsOuterSource q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P e y := by
  have hK := q.K_pos
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hαL : q.α * q.L < 1 := by
    have h₂ := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
    rwa [mul_one] at h₂
  have hlow : low < q.ballKappa y.2 := lt_seedInputsHeight hα hL hy.2
  rcases le_or_gt q.K (q.ballKappa y.2) with h | h
  · have hsum : ((s₀ + δ • s₁).1 : Slow → ℝ) y = (s₀.1 : Slow → ℝ) y + δ *
      (s₁.1 : Slow → ℝ) y := rfl
    rw [JoinedParams.readSource, ite_eq_left h, hsum, h₀.ball_eq y hy.1 h, h₁.ball_eq y hy.1 h,
      seedResidual_ballSource_split (δ := δ),
      seedTrialOpBlend_eq_one hK (by linarith only [h, hK])]
    ring
  · have hsum : ((s₀ + δ • s₁).2 : Outer → ℝ) (q.readPoint y) =
        (s₀.2 : Outer → ℝ) (q.readPoint y) + δ * (s₁.2 : Outer → ℝ) (q.readPoint y) := rfl
    have hκ := (q.ballKappa_pos y.2).ne'
    have hA := (q.amplitudeAt_pos (hyperbolicRadius y.2)).ne'
    have hε := q.eps_pos.ne'
    have hfac : (q.sourceFactorAt y.2)⁻¹ * (q.amplitudeAt (hyperbolicRadius y.2) * q.ε) =
        4 * q.ballKappa y.2 / q.ε := by
      rw [JoinedParams.sourceFactorAt]
      field_simp
    have hread : q.readSource (s₀ + δ • s₁) y = 4 * q.ballKappa y.2 / q.ε *
        seedInputsOuterSource q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P e y := by
      rw [JoinedParams.readSource, ite_eq_right (not_le.2 h), hsum, h₀.outer_eq y hlow h e he,
        h₁.outer_eq y hlow h e he, seedResidual_outerSource_split (δ := δ), ← hfac]
      ring
    have hmatch : seedTrialOpBlend q.K (q.ballKappa y.2) *
        seedInputsBallSource q.α q.ε δ g stdBasis y =
        seedTrialOpBlend q.K (q.ballKappa y.2) * (4 * q.ballKappa y.2 / q.ε *
          seedInputsOuterSource q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P e y) := by
      rcases le_or_gt (q.ballKappa y.2) (91 / 100 * q.K) with h₂ | h₂
      · rw [seedTrialOpBlend_eq_zero hK h₂, zero_mul, zero_mul]
      · rw [seedResidual_source_match hα hL hαL hK q.eps_pos hg.smooth hg.even stdBasis e hy.1 he
          (show q.K / 2 < q.ballKappa y.2 by linarith only [h₂, hK])
          (fun _ => hbase.smooth y.1 _ ⟨hlow, h⟩ _) (hnd h)]
        rfl
    rw [hread, hmatch]
    ring

end Source

section Slots

variable {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
  {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
  {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}

/-- The zero field belongs to the trial ball. -/
theorem seedResidual_zero_mem_ball (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) :
    (0 : q.FieldSlots m (some y₀)) ∈ h.solver.ball := by
  refine JoinedParams.mem_seedBall.2 ⟨zero_mem _, fun y => ?_⟩
  exact (q.slotNorm_zero (some y)).le.trans h.radius_pos.le

/-- The contraction in the proof of Proposition 6.1, with the damping `δ`: the residual slots of the
solver of the seed at fixed parameters, under the hypotheses which are listed at the beginning of
this file. -/
noncomputable def seedResidualSlots (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b)
    {m' a M : ℕ} {g : ℝ → ℝ} {P : Cover → ℝ} {A : Smooth} {low : ℝ}
    {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}
    (hrd : SeedResidualFinalReadout h low rd)
    (hEv : SeedTrialOpIsLimit q m y₀ r (seedTrialOpTotal q g A P₁) Ev)
    (hEd : SeedTrialOpIsLimit q m y₀ r (seedTrialOpTotalDamping q g A) Ed)
    (hdata : ∀ z : q.fieldSpace, SeedTrialOpInBall q m y₀ (2 * r) z →
      SeedResidualFinalData m' a M q g P A P₁ low z)
    (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (hseg : SeedResidualFinalSegments q g P low
      {f | ∃ v ∈ h.solver.ball, f = graphTrialSeedLift (rd (h.solver.mid v))})
    {s₀ s₁ : q.sourceSpace} (hs₀ : src = q.seedSourceOf m y₀ s₀)
    (hs₁ : chirp = q.seedSourceOf m y₀ s₁)
    (h₀ : SeedResidualFinalSourceValue q low s₀ (seedInputsBallSource q.α q.ε 0 g stdBasis)
      (seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P))
    (h₁ : SeedResidualFinalSourceValue q low s₁ (seedEstBallChirp q.α q.ε g stdBasis)
      (seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P)) :
    SeedCoreResidualSlots h.solver (q.fieldJet m (some y₀)) rd q.α q.L q.K q.ε low q.Ω g P
      (fun θ : Angles => seedResidualBox θ (Real.sinh (radialXi q.α q.L low)))
      (fun θ => seedResidualMeasure θ (Real.sinh (radialXi q.α q.L low))) where
  basis := stdBasis
  point _ x := x
  point_continuous _ := continuous_subtypeVal
  cover z hz := ⟨z.1, ⟨z, mem_ball_self (by norm_num), mem_ball_zero_iff.2 hz.2⟩, rfl⟩
  proj θ := q.readChart y₀ θ _
  ball _ x := seedTrialOpBlend q.K (q.ballKappa (x : Slow).2)
  outer _ x := (1 - seedTrialOpBlend q.K (q.ballKappa (x : Slow).2)) *
      (4 * q.ballKappa (x : Slow).2 / q.ε)
  ball_nonneg _ _ := Real.smoothTransition.nonneg _
  outer_nonneg _ x := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (div_nonneg (mul_nonneg four_pos.le (q.ballKappa_pos _).le) q.eps_pos.le)
  weight_pos _ x _ := by
    have hw : 0 < 4 * q.ballKappa (x : Slow).2 / q.ε :=
      div_pos (mul_pos four_pos (q.ballKappa_pos _)) q.eps_pos
    have h₂ : 0 ≤ seedTrialOpBlend q.K (q.ballKappa (x : Slow).2) := Real.smoothTransition.nonneg _
    have h₃ : seedTrialOpBlend q.K (q.ballKappa (x : Slow).2) ≤ 1 := Real.smoothTransition.le_one _
    rcases h₂.eq_or_lt with h₄ | h₄
    · rw [← h₄, sub_zero, one_mul, zero_add]
      exact hw
    · exact add_pos_of_pos_of_nonneg h₄ (mul_nonneg (sub_nonneg.2 h₃) hw.le)
  ball_support _ x _ h₂ := by
    have hK := q.K_pos
    change q.K / 2 < q.ballKappa (x : Slow).2
    by_contra hn
    exact h₂ (seedTrialOpBlend_eq_zero hK (by linarith only [not_lt.1 hn, hK]))
  outer_support _ x _ h₂ := by
    have hK := q.K_pos
    change q.ballKappa (x : Slow).2 < 3 / 2 * q.K
    by_contra hn
    refine h₂ ?_
    rw [seedTrialOpBlend_eq_one hK (by linarith only [not_lt.1 hn, hK]), sub_self, zero_mul]
  frame _ x := exists_seedCore_radial_frame.choose x
  frame_radial _ x _ := exists_seedCore_radial_frame.choose_spec x
  operator_core δ v hv w θ := seedResidual_operator_ae h hrd hEv hEd hdata hP hP' hseg δ hv w θ _ _
    exists_seedCore_radial_frame.choose_spec
  source_core δ θ := by
    have hz : SeedTrialOpInBall q m y₀ (2 * r) 0 := fun y => by
      rw [map_zero]
      exact (q.slotNorm_zero (some y)).le.trans (mul_nonneg two_pos.le h.radius_pos.le)
    have hsum : (s₀ : Ball × Smooth) + δ • (s₁ : Ball × Smooth) ∈ q.sourceSpace :=
      add_mem s₀.2 (Submodule.smul_mem _ δ s₁.2)
    rw [h.seedResidual_source hs₀ hs₁ δ]
    filter_upwards [q.readChart_smooth y₀ θ (Real.sinh (radialXi q.α q.L low)) hsum] with x hx hreg
    rw [hx]
    refine seedResidual_readSource_source (hdata 0 hz).profile (hdata 0 hz).base h₀ h₁ δ hreg
      (exists_seedCore_radial_frame.choose_spec x) fun hκ => ?_
    have hK := q.K_pos
    have h₂ := hseg.outer _ ⟨0, seedResidual_zero_mem_ball h, rfl⟩ x hreg
      (hκ.trans (by linarith only [hK])) _ (exists_seedCore_radial_frame.choose_spec x) 0
        ⟨le_rfl, zero_le_one⟩
    dsimp only at h₂
    rwa [zero_smul, add_zero] at h₂

end Slots

end NLW
