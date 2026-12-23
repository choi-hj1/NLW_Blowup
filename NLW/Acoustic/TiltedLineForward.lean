module

public import NLW.Acoustic.TiltedLineEnergy
public import NLW.Acoustic.TiltedLineSolve
import all NLW.Acoustic.OutwardFoliationTimeLine
import all NLW.Acoustic.TimeLineOutwardContForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forward solve of the time line on tilted levels

The continuation in the proof of Theorem 3(ii); Section 6.2, (6.6). For a time function `τ` whose
levels are brought to spheres by a change of variables of the cylinder, the forward problem
`TimeLineOutwardForwardSolve` is solved for all graphs near a nondegenerate profile satisfying the
graph condition, with one constant. Inside `TimeLineOutwardForwardSolve` it is a premise, for each
graph, that the symbol of the operator on `dτ` is at most `-μ₀ < 0` where `a ≤ τ`; this is not
proved here. The change of variables is an assumption here; `TiltedLineMap` constructs it from the
geometry `TiltedRadii`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (SProd.sprod (Set.univ : Set ℝ) B)

/-- The solve on the ball gives the solve on an annulus, for sources vanishing
below the initial level of `τ`, when the ball of radius `ρ₀ > r₀` lies below
this level. -/
private theorem tiltedLine_solve_annulus {r₀ ρ₀ a R C : ℝ} {τ : ST → ℝ} (hr₀ : 0 ≤ r₀)
    (hr₀ρ : r₀ < ρ₀) (hρR : ρ₀ ≤ R) (hin : ∀ z : ST, ‖z.2‖ < ρ₀ → τ z < a) (hC : 0 ≤ C)
    {c : Q → ST → ℝ}
    (hsol : ∀ G : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R),
      (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i (G a) (G b)) →
      (∀ᵐ z ∂μ[Metric.ball (0 : Space) R], ‖z.2‖ < ρ₀ → G (AcousticMultiIndex.zero 40) z = 0) →
      (∀ᵐ z ∂μ[Metric.ball (0 : Space) R], τ z < a → G (AcousticMultiIndex.zero 40) z = 0) →
      ∃ V : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex 41) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i (V a) (V b)) ∧
        (∀ᵐ z ∂μ[Metric.ball (0 : Space) R],
          ∑ q, c q z * V (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
            G (AcousticMultiIndex.zero 40) z) ∧
        (∀ b, ∀ᵐ z ∂μ[Metric.ball (0 : Space) R], τ z < a → V b z = 0) ∧ ‖V‖ ≤ C * ‖G‖)
    (G : AcousticSegmentJet 40 univ (timeLineOutwardAnnulus r₀ R))
    (hG : ∀ (b c : AcousticMultiIndex 40) (i : Fin 4), b.IsSuccessor c i →
      AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (G b) (G c))
    (hG0 : ∀ b, ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R], τ z < a → G b z = 0) :
    ∃ V : AcousticSegmentJet 41 univ (timeLineOutwardAnnulus r₀ R),
      (∀ (b c : AcousticMultiIndex 41) (i : Fin 4), b.IsSuccessor c i →
        AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (V b) (V c)) ∧
      (∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R],
        ∑ q, c q z * V (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
          G (AcousticMultiIndex.zero 40) z) ∧
      (∀ b, ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R], τ z < a → V b z = 0) ∧
      ‖V‖ ≤ C * ‖G‖ := by
  have hAB := timeLineOutwardAnnulus_subset_ball r₀ R
  have hle : μ[timeLineOutwardAnnulus r₀ R] ≤ μ[Metric.ball (0 : Space) R] :=
    Measure.restrict_mono_set _ (prod_mono Subset.rfl hAB)
  have hA : MeasurableSet (timeLineOutwardAnnulus r₀ R) :=
    (isOpen_timeLineOutwardAnnulus r₀ R).measurableSet
  have hB (r : ℝ) : MeasurableSet (Ω[Metric.ball (0 : Space) r]) :=
    MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hz₀ (k : ℕ) (b : AcousticMultiIndex k) :
      ((0 : AcousticSegmentJet k univ (Metric.ball (0 : Space) ρ₀)) b : ST → ℝ)
        =ᵐ[μ[Metric.ball (0 : Space) ρ₀]] 0 := Lp.coeFn_zero ℝ 2 _
  obtain ⟨H, hH, hH0, hHG, hHn⟩ := exists_timeLineOutward_glued_jet hr₀ hr₀ρ hρR
    (0 : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) ρ₀)) G
    (fun b c i _ ↦ by simpa using acousticSegmentIBP_zero) hG fun b ↦ by
      have hsub : Ω[Metric.ball (0 : Space) ρ₀ ∩ timeLineOutwardAnnulus r₀ R] ⊆
          Ω[Metric.ball (0 : Space) ρ₀] := prod_mono Subset.rfl inter_subset_left
      have hsub' : Ω[Metric.ball (0 : Space) ρ₀ ∩ timeLineOutwardAnnulus r₀ R] ⊆
          Ω[timeLineOutwardAnnulus r₀ R] := prod_mono Subset.rfl inter_subset_right
      filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) (hz₀ 40 b),
        ae_mono (Measure.restrict_mono_set _ hsub') (hG0 b),
        ae_restrict_mem (MeasurableSet.univ.prod
          (Metric.isOpen_ball.measurableSet.inter hA))] with z hz hz' hmem
      rw [hz, hz' (hin z (mem_ball_zero_iff.mp hmem.2.1)), Pi.zero_apply]
  rw [norm_zero, zero_add] at hHn
  have h₁ : ∀ᵐ z ∂μ[Metric.ball (0 : Space) R],
      ‖z.2‖ < ρ₀ → H (AcousticMultiIndex.zero 40) z = 0 := by
    have h := (hH0 (AcousticMultiIndex.zero 40)).trans (hz₀ 40 _)
    rw [Filter.EventuallyEq, ae_restrict_iff' (hB _)] at h
    rw [ae_restrict_iff' (hB _)]
    filter_upwards [h] with z hz _ hzt
    exact hz ⟨mem_univ _, mem_ball_zero_iff.mpr hzt⟩
  have h₂ : ∀ᵐ z ∂μ[Metric.ball (0 : Space) R],
      τ z < a → H (AcousticMultiIndex.zero 40) z = 0 := by
    have h := (hHG (AcousticMultiIndex.zero 40)).and (hG0 (AcousticMultiIndex.zero 40))
    rw [ae_restrict_iff' (MeasurableSet.univ.prod hA)] at h
    filter_upwards [h₁, ae_restrict_of_ae h, ae_restrict_mem (hB R)] with z h₃ h₄ hz hza
    rcases lt_or_ge ‖z.2‖ ρ₀ with hlt | hge
    · exact h₃ hlt
    · obtain ⟨e₁, e₂⟩ := h₄ ⟨mem_univ _, mem_timeLineOutwardAnnulus.mpr
        ⟨hr₀ρ.trans_le hge, mem_ball_zero_iff.mp hz.2⟩⟩
      rw [e₁, e₂ hza]
  obtain ⟨V, hV, hVeq, hV0, hVn⟩ := hsol H hH h₁ h₂
  refine ⟨timeLineOutwardRestrictJet hAB V, fun b c i h ↦
    acousticSegmentIBP_timeLineOutwardRestrictJet hA hAB V (hV b c i h), ?_, fun b ↦ ?_, ?_⟩
  · filter_upwards [ae_mono hle hVeq, hHG (AcousticMultiIndex.zero 40),
      ae_all_iff.mpr fun q ↦ timeLineOutwardRestrictJet_apply_ae hAB V
        (acousticTubeJetMultiIndex (k := 41) (by decide) q)] with z h₁ h₂ h₃
    rw [← h₂, ← h₁]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [h₃ q]
  · filter_upwards [ae_mono hle (hV0 b), timeLineOutwardRestrictJet_apply_ae hAB V b]
      with z h₁ h₂ hz
    rw [h₂, h₁ hz]
  · exact (norm_timeLineOutwardRestrictJet_le hAB V).trans
      (hVn.trans (mul_le_mul_of_nonneg_left hHn hC))

private theorem tiltedLine_symbol_eq (α δ γ : ℝ) (ψ τ : ST → ℝ) (z : ST) :
    ∑ i, ∑ j, outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ) i j z *
      ∂ i τ z * ∂ j τ z = timeLineOutwardContSymbol α δ γ ψ τ z := by
  unfold timeLineOutwardContSymbol
  simp only [outwardFoliationSymmetrized, Fin.sum_univ_four]
  ring

private theorem tiltedLine_norm_direction (i : Fin 4) : ‖spacetimeBasisDirection i‖ = 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [spacetimeBasisDirection_zero]
  · rw [spacetimeBasisDirection_succ, Prod.norm_def, norm_zero]
    simp

/-- The continuation in the proof of Theorem 3(ii), and Section 6.2, (6.6): the forward Cauchy
problem on the levels of a time function `τ` for graphs near a nondegenerate profile satisfying the
graph condition. The levels are assumed to be brought to spheres by the change of variables `Φ`, the
ball of radius `ρ₀` lies below the initial level `a`, and `dτ` is bounded. Within
`TimeLineOutwardForwardSolve` the solve further requires, as a premise on each graph, the uniform
negative symbol bound: the symbol on `dτ` is at most `-μ₀` at all points of the cylinder with `a ≤
τ`. The source has order 40, the solution order 41, and the constant is uniform in small `δ` and `γ`
and in the graphs. -/
theorem timeLineOutwardForwardSolve_of_straightening
    {α r₀ ρ₀ a R μ₀ L P₁ P₂ m₁ m₂ s₀ e δ₀ : ℝ} {profile : ℝ → ST → ℝ} {τ : ST → ℝ}
    {Φ Ψ : ST → ST} (h : TiltedLineStraightening R Φ Ψ) (hl : TiltedLineLevels R a Φ τ)
    (hr₀ : 0 ≤ r₀) (hr₀ρ : r₀ < ρ₀) (hρR : ρ₀ < R) (hin : ∀ z : ST, ‖z.2‖ < ρ₀ → τ z < a)
    (hL : ∀ z ∈ Ω[Metric.ball (0 : Space) R], ‖fderiv ℝ τ z‖ ≤ L) (ha : 0 < a) (haR : a < R ^ 2)
    (hμ₀ : 0 < μ₀) (hδ₀ : 0 < δ₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hs₀ : 0 < s₀) (he : 0 < e)
    (hreg : ∀ δ ∈ Icc 0 δ₀, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[Metric.ball (0 : Space) R]))
    (hd₁ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R], ‖fderiv ℝ (profile δ) z‖ ≤ P₁)
    (hd₂ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      ‖iteratedFDeriv ℝ 2 (profile δ) z‖ ≤ P₂)
    (hslope : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hmass : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|)
    (hcone : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      OutwardFoliationCone (fderiv ℝ (profile δ) z) z.2 s₀ e)
    (hcoef : TimeLineOutwardContCoefficientBounds α R profile) :
    TimeLineOutwardForwardSolve α r₀ a R μ₀ τ profile := by
  have hρ₀ : 0 < ρ₀ := hr₀.trans_lt hr₀ρ
  have hR : 0 < R := hρ₀.trans hρR
  have hL' : ∀ z ∈ Ω[Metric.ball (0 : Space) R], ‖fderiv ℝ τ z‖ ≤ max L 0 :=
    fun z hz ↦ (hL z hz).trans (le_max_left _ _)
  obtain ⟨ε₀, hε₀, μ, hμ, hen⟩ := exists_tiltedLine_energy_of_profile (α := α) hR hμ₀ hm₁ hm₂ hs₀
    he hreg hd₁ hd₂ hslope hmass hcone (max L 0)
  obtain ⟨δ₁, hδ₁, γ₁, hγ₁, ε₁, hε₁, M, hM, hco⟩ := hcoef
  obtain ⟨C, hC, hsol⟩ := exists_tiltedLine_ball_solution h hl hρ₀ hρR ha haR hM hμ₀ hμ
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min 1 γ₁, lt_min one_pos hγ₁, min ε₀ ε₁, lt_min hε₀ hε₁,
    C, hC, ?_⟩
  intro δ hδ γ hγ ψ hψ hclose hsym
  have hco' := hco δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ γ (hγ.trans (min_le_right _ _)) ψ hψ
    fun j hj z hz ↦ (hclose j hj z hz).trans (min_le_right _ _)
  have hen' := hen δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ γ (hγ.trans (min_le_left _ _)) ψ hψ
    fun j hj z hz ↦ (hclose j hj z hz).trans (min_le_left _ _)
  refine tiltedLine_solve_annulus hr₀ hr₀ρ hρR.le hin hC
    (hsol (graphTrialTimeLineCoefficient α δ γ ψ)
      (fun q ↦ ⟨(hco' q).1.of_le (by norm_num), (hco' q).2⟩) fun z hz haz ↦ ?_)
  have hN := (tiltedLine_symbol_eq α δ γ ψ τ z).trans_le (hsym z hz haz)
  refine ⟨hN, hen' z hz (fun i ↦ ∂ i τ z) ?_ hN⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i ↦ ?_
  refine ((fderiv ℝ τ z).le_opNorm _).trans ?_
  rw [tiltedLine_norm_direction, mul_one]
  exact hL' z hz

end NLW
