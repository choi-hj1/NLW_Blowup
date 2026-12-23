module

public import NLW.Acoustic.FinalAssemblyFamily
public import NLW.Acoustic.FinalAssemblySolution
public import NLW.Acoustic.JoinedLinearLineInverse
import NLW.Acoustic.ShiftedCartesianAssembly
import NLW.Acoustic.TiltedTimeSpacelike
import NLW.Acoustic.TiltedTimeActual
import NLW.Acoustic.GraphFullConeMargin
import NLW.Acoustic.TorusTube
import all NLW.Acoustic.ShiftedSolvesActual
import all NLW.Acoustic.JoinedLinearLineArtificial
import all NLW.Acoustic.TimeLineTransference
import Mathlib.Tactic.Linarith

/-! # The right inverse for the base family: Input 3 of `GraphJoinFourInputs`

Section 4.1, (4.8), and Section 6.5, Theorem 3(ii). The tilted time function for the undamped
profile of the base family is the one of Input 1. The extension of the true linearization is needed
only at the seed of the undamped fixed point: the undamped member of the base family is this seed at
the null heights above the level `k`, and the interior sphere of the tilted foliation lies inside
the sphere of this level.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

/-- The data of the directional joined problem at a graph `φ` are data at every graph
which agrees with `φ` for `|y| < r'`, if `S < r'`. -/
theorem LineExtensionData.congr_of_eqOn {q : JoinedParams} {P₁ : Smooth} {e : ℝ × ℝ}
    {α S R η r' : ℝ} {φ φ' : ST → ℝ} (h : LineExtensionData q P₁ e α S R φ η) (hS : S < r')
    (heq : ∀ z : ST, ‖z.2‖ < r' → φ' z = φ z) : LineExtensionData q P₁ e α S R φ' η := by
  obtain ⟨c, A, r, Λ, m₀, hSr, hrR, hSc, hm₀, hA, htrue, hseed⟩ := h.exists_seed
  refine ⟨c, A, min r r', Λ, m₀, lt_min hSr hS, (min_le_left _ _).trans hrR, hSc, hm₀, hA,
    fun a t y hy ↦ ?_, hseed⟩
  have hev : φ' =ᶠ[𝓝 (t, y)] φ := by
    have ho : IsOpen {z : ST | ‖z.2‖ < r'} := isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [ho.mem_nhds (hy.trans_le (min_le_right _ _))] with z hz
    exact heq z hz
  have hcoeff (b : TubeJetIndex (Fin 4)) : graphTrialTimeLineCoefficient α 0 0 φ' b (t, y) =
      graphTrialTimeLineCoefficient α 0 0 φ b (t, y) := by
    unfold graphTrialTimeLineCoefficient
    rw [trialDegreeJet_congr_of_eventuallyEq _ _ _ _ hev]
  rw [htrue a t y (hy.trans_le (min_le_left _ _))]
  rcases a with _ | i | ⟨i, j⟩ <;> simp only [lineSymm, hcoeff]

/-- Section 4.1, (4.8), and Section 6.5, Theorem 3(ii): the right inverse on the time line for the
undamped member of the base family, at fixed parameters.

Assumed are: the limit in `C⁴⁸`, the base inputs and the properties `FinalAssemblyFamily` of
the base family; a clock with a nonzero first component and irrational slope; the
statement `hinv`, which is the conclusion of
`exists_timeLineRightInverse_of_directionalStatement` at these parameters, for data of
size `η`; and, for the field of every fixed point of the undamped contraction and every null
height `k ≥ low` above which the graph of its seed solves the undamped equation with positive
denominators (`SeedLinearizedSolution`), the data `LineExtensionData` of size `η` for this
graph, beyond every radius less than that of `k`. That the seed of the undamped member has
this property above some height is proved here. -/
theorem FinalAssemblyFamily.timeLineRightInverse {q : JoinedParams} {P₁ : Smooth} {p : ℕ}
    (hp : 1 < p) (hα : q.α = 2 / ((p : ℝ) - 1)) (hrate : (q.ε⁻¹ • q.Ω).1 ≠ 0)
    (hirr : Irrational ((q.ε⁻¹ • q.Ω).2 / (q.ε⁻¹ • q.Ω).1)) {low c₀ C₀ A cap η : ℝ} (hlow : 0 < low)
    {g : ℝ → ℝ} {P : Cover → ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ}
    {Trial Fixed : Set (Slow → ℝ)}
    (hfam : FinalAssemblyFamily q.ε q.α q.L q.K low c₀ C₀ A cap q.Ω g P fb Gc Trial Fixed)
    (hlim : GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω)
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
      (seedDampingBase q.α q.L q.K q.ε g fb Gc))
    (hbase : ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ))
    {e : ℝ × ℝ} (he : planarDet q.lineDirection e ≠ 0)
    (hinv : ∀ {R ε' : ℝ} {base : ℝ → Slow → ℝ}, 1 < R →
      GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω) (conditionalBlowupRadius R) base →
      (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
        GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R ε' (base δ)) →
      ∀ {e : ℝ × ℝ}, planarDet q.lineDirection e ≠ 0 →
      ∀ {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' μ₀ : ℝ}, TiltedRadii τ r₀ ρ₀ S' S σ a a' → 0 < μ₀ →
        TimeLineOutwardContSpacelike q.α a (conditionalBlowupRadius R) μ₀
          (fun z ↦ τ (z.1 • q.ε⁻¹ • q.Ω, z.2)) (fun _ z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) →
        LineExtensionData q P₁ e q.α S (conditionalBlowupRadius R)
          (fun z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) η →
        GraphCarrierTimeLineRightInverse q.α (conditionalBlowupRadius R)
          (fun _ z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)))
    (hdata : ∀ f ∈ Fixed, ∀ k, low ≤ k → k < q.K → SeedLinearizedSolution q k g P f →
      ∀ S, 0 < S → S < levelRadius (q.α * q.L) k →
      LineExtensionData q P₁ e q.α S (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
        (fun z ↦ seedTrialBase q.α q.L q.K q.ε g P f (z.1 • q.ε⁻¹ • q.Ω, z.2)) η) :
    GraphCarrierTimeLineRightInverse q.α
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
      (fun _ z ↦ seedDampingBase q.α q.L q.K q.ε g fb Gc 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) := by
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hK := q.K_pos
  have hlK : q.α * q.L * q.K < 1 := q.mul_L_mul_lt (by linarith)
  have hl₁ : q.α * q.L < 1 := (le_mul_of_one_le_right hl.le q.one_le_K).trans_lt hlK
  have hR := one_lt_fullConeSimilarityRadius q.alpha_pos q.L_pos hl₁
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hfam.cap_pos.le⟩
  obtain ⟨J, s₁, s₂, μ, k, height, hJ, h₁₂, h₂, hμ, H, hcut, hlk, hkK, hk₂, hseed⟩ := hfam.level
  obtain ⟨εb, -, hbase'⟩ := id hbase
  have hk : 0 < k := hlow.trans_le hlk
  have hlk' : q.α * q.L * k < 1 := (mul_lt_mul_of_pos_left hkK hl).trans hlK
  have hdata' := hfam.shiftedSolvesBaseData
  have hgr : TiltedTimeBaseGraph q.α q.L s₁ height (Gc 0)
      (seedDampingBase q.α q.L q.K q.ε g fb Gc 0) :=
    tiltedTimeBaseGraph_glued hl hK hcut hdata'.outer_regular
  have hper₁ : Periodic (seedDampingBase q.α q.L q.K q.ε g fb Gc 0) ((1, 0), 0) :=
    graphTrialGluedBase_periodic _ _ _ _ _ hdata'.ball_periodic₁ hdata'.outer_periodic₁
  have hper₂ : Periodic (seedDampingBase q.α q.L q.K q.ε g fb Gc 0) ((0, 1), 0) :=
    graphTrialGluedBase_periodic _ _ _ _ _ hdata'.ball_periodic₂ hdata'.outer_periodic₂
  have hsol : SeedLinearizedSolution q k g P (fb 0) :=
    finalAssembly_seedLinearizedSolution hα hrate hirr hlim hbase hper₁ hper₂ hk hkK (hseed 0 h0)
  obtain ⟨τ, r₀, ρ₀, S', S, σ, a, a', hS, hgeom, -, μ₀, hμ₀, hspace⟩ :=
    exists_tiltedTime_spacelike hp hα q.eps_pos q.L_pos hl₁ hJ rfl hrate hirr hR H hμ hgr hlim
      hbase' hper₁ hper₂
      (t₂ := s₂) ⟨h₁₂, h₂⟩ (levelRadius_mem hl hk hlk')
      (fun θ y ↦ (hcut θ y).trans_lt ((lt_div_iff₀ hl).2 (by rwa [mul_comm])))
      (fun θ y ↦ (nullHeight_levelRadius hl hk).trans_lt (hk₂ θ y))
  have hS₀ : 0 < S := by
    obtain ⟨h₀, h₁, h₂, h₃, -⟩ := hgeom.radii
    exact ((h₀.trans h₁).trans h₂).trans h₃
  refine hinv hR hlim hbase' he hgeom hμ₀ hspace
    ((hdata (fb 0) hfam.undamped k hlk hkK hsol S hS₀ hS).congr_of_eqOn hS
      fun z hz ↦ ?_)
  exact seedDampingBase_eq_trialBase hl hK (hseed 0 h0) (z := (z.1 • q.ε⁻¹ • q.Ω, z.2))
    (finalAssembly_lt_tiltedNullHeight hl hk hlk' hz)

end NLW
