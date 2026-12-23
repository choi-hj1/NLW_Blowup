module

public import NLW.Acoustic.TiltedTimeSign
public import NLW.Acoustic.OutwardFoliationRadial
import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.TimeLineClosePerturbed
import all NLW.Acoustic.TimeLineOutwardContForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The principal form as a function of the first differentials

Section 6.2, (6.6), and Theorem 3. The principal form of the linearized acoustic operator on a
covector `ξ` depends only on the point, on the first differential `p` of the graph and on `ξ`;
neither the second differential nor the damping nor the shift enters. It is a continuous function
where the graph has positive slope and timelike gradient. Hence negativity on a compact set is
uniform and is stable under small changes of the first differential of the graph.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Vec" => Fin 4 → ℝ

/-- The principal form on the covector `ξ` at the first differential `p`. -/
def tiltedCovectorForm (α : ℝ) (y : Space) (p ξ : Vec) : ℝ :=
  -(graphWaveTrace (fun v ↦ outwardFoliationPairing y p ξ v ^ 2) +
      2 * α * graphWaveTrace (fun v ↦
        outwardFoliationTime y p v * outwardFoliationPairing y p ξ v) ^ 2 /
          outwardFoliationMass y p) / ((1 + p 0) * outwardFoliationMass y p)

/-- The symbol of the shifted operator on the torus is the principal form at
the first differentials of the base and of `τ`. -/
theorem shiftedCloseGraphSymbol_eq_form {α δ : ℝ} {rate : Angles} {base τ : Slow → ℝ} {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (hbase : DifferentiableAt ℝ base z)
    (hτ : DifferentiableAt ℝ τ z) :
    shiftedCloseGraphSymbol α δ rate base τ z = tiltedCovectorForm α z.2
      (outwardFoliationGradient rate base z) (outwardFoliationGradient rate τ z) := by
  have hξ (i : Fin 4) : acousticFieldDeriv (trialChartDirection i)
      (graphTrialBallSlowSlice rate z.1 τ) (0, z.2) = outwardFoliationGradient rate τ z i :=
    fderiv_ballSlowSlice hτ i
  have hp : (trialDegreeJet δ (fun i : Fin 4 ↦ (spacetimeBasisDirection i).1)
      trialChartDirection 0 (graphTrialBallSlowSlice rate z.1 base) (0, z.2)).2.1 =
        outwardFoliationGradient rate base z := by
    funext i
    rw [trialDegreeJet_zero_fst_eq_fderiv, fderiv_ballSlowSlice hbase]
  unfold shiftedCloseGraphSymbol
  simp only [hξ]
  have h := fderiv_graphTrialAcousticJetMap_covector α δ (0, z.2)
    (trialDegreeJet δ (fun i : Fin 4 ↦ (spacetimeBasisDirection i).1)
      trialChartDirection 0 (graphTrialBallSlowSlice rate z.1 base) (0, z.2))
    (outwardFoliationGradient rate τ z) (by rw [hp]; exact hz.1.ne') (by rw [hp]; exact hz.2.ne')
  rw [hp] at h
  exact h

/-- The symbol of the operator on the time line is the principal form at the
first differentials of the graph and of `τ`. -/
theorem timeLineOutwardContSymbol_eq_form {α δ γ : ℝ} {ψ τ : ST → ℝ} {z : ST}
    (hs : 0 < 1 + fderiv ℝ ψ z (spacetimeBasisDirection 0))
    (hm : 0 < outwardFoliationMass z.2 fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i)) :
    timeLineOutwardContSymbol α δ γ ψ τ z = tiltedCovectorForm α z.2
      (fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i))
      (fun i ↦ fderiv ℝ τ z (spacetimeBasisDirection i)) := by
  have hp : (trialDegreeJet δ (fun i : Fin 4 ↦ (spacetimeBasisDirection i).1)
      trialChartDirection 0 ψ z).2.1 = fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i) :=
    funext fun i ↦ trialDegreeJet_zero_fst_eq_fderiv δ ψ z i
  rw [timeLineOutwardContSymbol_eq_fderiv]
  have h := fderiv_graphTrialAcousticJetMap_covector α δ z
    (trialDegreeJet δ (fun i : Fin 4 ↦ (spacetimeBasisDirection i).1) trialChartDirection 0 ψ z)
    (fun i ↦ fderiv ℝ τ z (spacetimeBasisDirection i)) (by rw [hp]; exact hs.ne')
      (by rw [hp]; exact hm.ne')
  rw [hp] at h
  exact h

private theorem continuousAt_trace {X : Type*} [TopologicalSpace X] {F : X → ST → ℝ} {x : X}
    (hF : ∀ v, ContinuousAt (fun x ↦ F x v) x) : ContinuousAt (fun x ↦ graphWaveTrace (F x)) x := by
  change ContinuousAt (fun x ↦ F x (1, 0) -
    ∑ i : Fin 3, F x (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) x
  exact (hF _).sub (tendsto_finsetSum _ fun i _ ↦ hF _)

private theorem continuousAt_time {q : Space × Vec × Vec} (hs : 1 + q.2.1 0 ≠ 0) (v : ST) :
    ContinuousAt (fun q : Space × Vec × Vec ↦ outwardFoliationTime q.1 q.2.1 v) q := by
  have hc : Continuous fun q : Space × Vec × Vec ↦
      v.1 - ∑ i, boxCoordinates (0, v.2 + v.1 • q.1) i * q.2.1 i := by fun_prop
  have hd : Continuous fun q : Space × Vec × Vec ↦ 1 + q.2.1 0 := by fun_prop
  exact hc.continuousAt.div hd.continuousAt hs

private theorem continuousAt_pairing {q : Space × Vec × Vec} (hs : 1 + q.2.1 0 ≠ 0) (v : ST) :
    ContinuousAt (fun q : Space × Vec × Vec ↦ outwardFoliationPairing q.1 q.2.1 q.2.2 v) q := by
  have h₁ : Continuous fun q : Space × Vec × Vec ↦ q.2.2 0 := by fun_prop
  have h₂ : Continuous fun q : Space × Vec × Vec ↦
      ∑ i : Fin 3, (v.2 + v.1 • q.1) i * q.2.2 i.succ := by fun_prop
  exact ((continuousAt_time hs v).mul h₁.continuousAt).add h₂.continuousAt

theorem continuousAt_outwardFoliationMass {q : Space × Vec × Vec} (hs : 1 + q.2.1 0 ≠ 0) :
    ContinuousAt (fun q : Space × Vec × Vec ↦ outwardFoliationMass q.1 q.2.1) q :=
  continuousAt_trace fun v ↦ (continuousAt_time hs v).pow 2

/-- The principal form is continuous where the graph is nondegenerate. -/
theorem continuousAt_tiltedCovectorForm (α : ℝ) {q : Space × Vec × Vec} (hs : 1 + q.2.1 0 ≠ 0)
    (hm : outwardFoliationMass q.1 q.2.1 ≠ 0) :
    ContinuousAt (fun q : Space × Vec × Vec ↦ tiltedCovectorForm α q.1 q.2.1 q.2.2) q := by
  have hM := continuousAt_outwardFoliationMass hs
  have hd : Continuous fun q : Space × Vec × Vec ↦ 1 + q.2.1 0 := by fun_prop
  have h₁ := continuousAt_trace fun v ↦ (continuousAt_pairing hs v).pow 2
  have h₂ := continuousAt_trace fun v ↦ (continuousAt_time hs v).mul (continuousAt_pairing hs v)
  exact ((h₁.add ((continuousAt_const.mul (h₂.pow 2)).div hM hm)).neg).div
    (hd.continuousAt.mul hM) (mul_ne_zero hs hm)

/-- Theorem 3(i): negativity of the principal form on a compact set holds with a uniform margin,
also for all graphs whose first differential is close. -/
theorem exists_tiltedCovectorForm_margin {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (α : ℝ) {y : X → Space} {p ξ : X → Vec} (hy : ContinuousOn y K)
    (hp : ContinuousOn p K) (hξ : ContinuousOn ξ K) (hs : ∀ x ∈ K, 0 < 1 + p x 0)
    (hm : ∀ x ∈ K, 0 < outwardFoliationMass (y x) (p x))
    (hneg : ∀ x ∈ K, tiltedCovectorForm α (y x) (p x) (ξ x) < 0) :
    ∃ d > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ x ∈ K, ∀ p' : Vec, ‖p' - p x‖ ≤ d →
      0 < 1 + p' 0 ∧ 0 < outwardFoliationMass (y x) p' ∧
        tiltedCovectorForm α (y x) p' (ξ x) ≤ -μ := by
  refine hK.induction_on (p := fun s ↦ ∃ d > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ x ∈ s, ∀ p' : Vec,
    ‖p' - p x‖ ≤ d → 0 < 1 + p' 0 ∧ 0 < outwardFoliationMass (y x) p' ∧
      tiltedCovectorForm α (y x) p' (ξ x) ≤ -μ)
    ⟨1, one_pos, 1, one_pos, fun x hx ↦ absurd hx (notMem_empty x)⟩ ?_ ?_ fun x hx ↦ ?_
  · rintro s t hst ⟨d, hd, μ, hμ, h⟩
    exact ⟨d, hd, μ, hμ, fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨d, hd, μ, hμ, h⟩ ⟨d', hd', μ', hμ', h'⟩
    refine ⟨min d d', lt_min hd hd', min μ μ', lt_min hμ hμ', fun x hx p' hp' ↦ ?_⟩
    rcases hx with hx | hx
    · obtain ⟨h₁, h₂, h₃⟩ := h x hx p' (hp'.trans (min_le_left _ _))
      exact ⟨h₁, h₂, h₃.trans (neg_le_neg (min_le_left _ _))⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h' x hx p' (hp'.trans (min_le_right _ _))
      exact ⟨h₁, h₂, h₃.trans (neg_le_neg (min_le_right _ _))⟩
  · set c := tiltedCovectorForm α (y x) (p x) (ξ x) with hc
    have hc0 : c < 0 := hneg x hx
    let q₀ : Space × Vec × Vec := (y x, p x, ξ x)
    have hs₀ : 0 < 1 + q₀.2.1 0 := hs x hx
    have hm₀ : 0 < outwardFoliationMass q₀.1 q₀.2.1 := hm x hx
    have hd : Continuous fun q : Space × Vec × Vec ↦ 1 + q.2.1 0 := by fun_prop
    have hU : ∀ᶠ q : Space × Vec × Vec in 𝓝 q₀, 0 < 1 + q.2.1 0 ∧
        0 < outwardFoliationMass q.1 q.2.1 ∧ tiltedCovectorForm α q.1 q.2.1 q.2.2 < c / 2 :=
      (hd.continuousAt.eventually (lt_mem_nhds hs₀)).and
        (((continuousAt_outwardFoliationMass hs₀.ne').eventually (lt_mem_nhds hm₀)).and
          ((continuousAt_tiltedCovectorForm α hs₀.ne' hm₀.ne').eventually
            (gt_mem_nhds (show c < c / 2 by linarith))))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hU
    have hyx := Metric.tendsto_nhds.1 (hy x hx) r hr
    have hpx := Metric.tendsto_nhds.1 (hp x hx) (r / 2) (half_pos hr)
    have hξx := Metric.tendsto_nhds.1 (hξ x hx) r hr
    refine ⟨{x' | dist (y x') (y x) < r ∧ dist (p x') (p x) < r / 2 ∧ dist (ξ x') (ξ x) < r},
      hyx.and (hpx.and hξx), r / 4, by linarith, -(c / 2), by linarith, ?_⟩
    rintro x' ⟨h₁, h₂, h₃⟩ p' hp'
    have h₄ : dist p' (p x) < r := by
      have := dist_triangle p' (p x') (p x)
      rw [dist_eq_norm p' (p x')] at this
      linarith
    obtain ⟨h₅, h₆, h₇⟩ := hball (y x', p', ξ x') (by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt h₁ (max_lt h₄ h₃))
    exact ⟨h₅, h₆, by rw [neg_neg]; exact h₇.le⟩

end NLW
