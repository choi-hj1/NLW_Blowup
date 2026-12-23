module

public import NLW.Acoustic.FinalAssemblyUndamped
public import NLW.Acoustic.SeedLinearizedLineData
public import NLW.Acoustic.ShiftedSolvesActualLocal
import NLW.Acoustic.GraphTrialInverseNormalization
import NLW.Acoustic.SeedLinearizedGraphGap
import NLW.Acoustic.SeedLinearizedLevel
import NLW.Acoustic.ShiftedCloseInterior
import NLW.Acoustic.TiltedTimeLevel
import Mathlib.Tactic.Linarith

/-! # The undamped solution at the seed

Section 6.1 and Section 6.5. Above the level at which the outer profile is the seed of its field on
the ball, the undamped member of the base family is the glued graph of this field. It solves the
undamped equation there and its denominators are positive. This is the hypothesis
`SeedLinearizedSolution` of the linearization on the time line.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The points of the ball of the radius of the level `k` have null height above `k`. -/
theorem finalAssembly_lt_tiltedNullHeight {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hlk : l * k < 1) {y : Space} (hy : ‖y‖ < levelRadius l k) : k < tiltedNullHeight l y := by
  have h₀ := (levelRadius_mem hl hk hlk).1
  have hn : ‖levelRadius l k • (sphereNormalize y : Space)‖ = levelRadius l k := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp (sphereNormalize y).2, mul_one,
      Real.norm_of_nonneg h₀.le]
  have h := tiltedNullHeight_lt hl (hy.trans_eq hn.symm)
  rwa [tiltedNullHeight, hn, nullHeight_levelRadius hl hk] at h

/-- Section 6.5, Theorem 3(ii), the properties of the seed which the linearization uses: let the
family `seedDampingBase` have a limit in `C⁴⁸` and satisfy the base inputs with one margin for all
small damping, and let its undamped outer profile be the seed of the field `fb 0` at the null
heights between `k` and `K`. Then the glued graph of `fb 0` solves the undamped equation for `|y|`
less than the radius of the null height `k`, and its denominators are positive for `κ > k`. -/
theorem finalAssembly_seedLinearizedSolution {q : JoinedParams} {p : ℕ}
    (hα : q.α = 2 / ((p : ℝ) - 1)) (hrate : (q.ε⁻¹ • q.Ω).1 ≠ 0)
    (hirr : Irrational ((q.ε⁻¹ • q.Ω).2 / (q.ε⁻¹ • q.Ω).1)) {g : ℝ → ℝ} {P : Cover → ℝ}
    {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ}
    (hlim : GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω)
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
      (seedDampingBase q.α q.L q.K q.ε g fb Gc))
    (hbase : ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ))
    (hp₁ : Periodic (seedDampingBase q.α q.L q.K q.ε g fb Gc 0) ((1, 0), 0))
    (hp₂ : Periodic (seedDampingBase q.α q.L q.K q.ε g fb Gc 0) ((0, 1), 0))
    {k : ℝ} (hk : 0 < k) (hkK : k < q.K)
    (hseed : ∀ θ : Angles, ∀ κ ∈ Ioo k q.K, ∀ y : UnitSphere, Gc 0 (θ, κ, (y : Space)) =
      dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g) P (fb 0) (θ, κ, (y : Space))) :
    SeedLinearizedSolution q k g P (fb 0) := by
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hK := q.K_pos
  have hlK : q.α * q.L * q.K < 1 := q.mul_L_mul_lt (by linarith only [hK])
  have hlk : q.α * q.L * k < 1 := (mul_lt_mul_of_pos_left hkK hl).trans hlK
  have hl₁ : q.α * q.L < 1 := (le_mul_of_one_le_right hl.le q.one_le_K).trans_lt hlK
  have hR := one_lt_fullConeSimilarityRadius q.alpha_pos q.L_pos hl₁
  have hr₁ := one_lt_conditionalBlowupRadius hR
  obtain ⟨η, hη, hbase'⟩ := hbase
  set B := seedDampingBase q.α q.L q.K q.ε g fb Gc with hB
  have heq {z : Slow} (hz : k < tiltedNullHeight (q.α * q.L) z.2) :
      seedTrialBase q.α q.L q.K q.ε g P (fb 0) z = B 0 z :=
    (seedDampingBase_eq_trialBase hl hK hseed hz).symm
  have hC : ContDiff ℝ 1 (B 0) := hlim.1.of_le (by norm_num)
  have hbounds (θ : Angles) {y : Space} (hy : y ∈ ball (0 : Space)
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))) :=
    finalAssembly_undamped_bounds hrate hirr hR hlim hbase' hp₁ hp₂ θ (mem_ball_zero_iff.1 hy).le
  -- the hyperboloidal graphs near a point above the level
  have hgerm (y : Slow) (hy : k < q.ballKappa y.2) :
      seedTrialOpBallFirst q.ε q.Ω stdBasis
          (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P (fb 0))) y =
        seedTrialOpBallFirst q.ε q.Ω stdBasis (hyperboloidBaseGraph (B 0)) y := by
    refine seedLinearized_ballFirst_congr ?_
    have hc : Continuous fun z : Slow ↦ q.ballKappa z.2 := q.continuous_ballKappa.comp continuous_snd
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    have hz' : k < tiltedNullHeight (q.α * q.L) (acousticHyperboloidToSimilarity z.2) := by
      rw [seedLinearized_nullHeight_similarity]
      exact hz
    simp only [hyperboloidBaseGraph, heq (z := (z.1, acousticHyperboloidToSimilarity z.2)) hz']
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun t y hy ↦ ?_⟩
  · rw [hgerm y hy]
    exact seedSpacelike_hyperboloidBaseGraph_pos stdBasis hC (rate := q.ε⁻¹ • q.Ω) hr₁ hη
      (fun θ x hx ↦ (hbounds θ hx).1) y.1 y.2
  · rw [hgerm y hy]
    exact seedSlope_hyperboloidBaseGraph_pos stdBasis hC (rate := q.ε⁻¹ • q.Ω) hr₁
      (fun θ x hx ↦ (hbounds θ hx).2) y.1 y.2
  · have hy₁ : ‖y‖ < conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L) :=
      hy.trans ((levelRadius_mem hl hk hlk).2.trans hr₁)
    have h := finalAssembly_undamped_equation hrate hirr hR hlim hbase' hp₁ hp₂ t hy₁
    rw [← hα] at h
    refine (graphTrialAcoustic_congr ?_).trans h
    have ho : IsOpen {s : Point | ‖s.1.2‖ < levelRadius (q.α * q.L) k} :=
      isOpen_lt continuous_fst.snd.norm continuous_const
    filter_upwards [ho.mem_nhds hy] with s hs
    exact heq (z := (s.1.1 • q.ε⁻¹ • q.Ω, s.1.2)) (finalAssembly_lt_tiltedNullHeight hl hk hlk hs)

end NLW
