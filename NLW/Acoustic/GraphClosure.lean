module

public import NLW.Acoustic.PhysicalClosure

/-! # Conditional Cauchy blowup from profiles on a phase graph -/

public section

open Filter Function Metric Set
open scoped ContDiff

namespace NLW

/-- Inverse graph coordinates formed from the inverse phase and the rescaled position. -/
@[expose] noncomputable def physicalGraphCoordinates (phase : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ × Space :=
  (phase z, (-z.1)⁻¹ • z.2)

/-- A graph profile evaluated in Cartesian spacetime using inverse graph coordinates. -/
@[expose] noncomputable def physicalGraphPullback {F : Type*}
    (phase : ℝ × Space → ℝ) (profile : ℝ × Space → F) (t : ℝ) (x : Space) : F :=
  profile (physicalGraphCoordinates phase (t, x))

/-- A pullback is smooth on the physical cone if the inverse coordinates take values
in the smoothness domain of the profile. -/
theorem contDiffOn_physicalGraphPullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a₀ s₀ R : ℝ} {phase : ℝ × Space → ℝ} {profile : ℝ × Space → F}
    (hprofile : ContDiffOn ℝ ∞ profile (Ioi a₀ ×ˢ ball 0 R))
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail s₀ R)
      (Ioi a₀ ×ˢ ball 0 R)) :
    ContDiffOn ℝ ∞ (uncurry (physicalGraphPullback phase profile)) (physicalGraphTail s₀ R) :=
  contDiffOn_physicalGraph_pullback hprofile hphase (fun _ hz => (hmaps hz).1)

/-- Evaluation at a physical point with known inverse coordinates recovers the profile
at the corresponding graph point. -/
theorem physicalGraphPullback_eq_of_coordinates_eq {F : Type*}
    {phase : ℝ × Space → ℝ} (profile : ℝ × Space → F)
    {t : ℝ} {x : Space} {z : ℝ × Space} (hz : physicalGraphCoordinates phase (t, x) = z) :
    physicalGraphPullback phase profile t x = profile z :=
  congrArg profile hz

/-- Smooth phase-graph profiles satisfying the pulled-back conjugated correction equation
produce compactly supported smooth data and a nonextendible forward solution at the same
power, with unbounded spatial supremum arbitrarily near its finite endpoint. -/
theorem exists_forward_blowup_of_graph_correction
    {p : ℕ} (hp : 1 < p) {a₀ B R : ℝ} (hR : 1 < R)
    {ψ m σ V q : ℝ × Space → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hm : ContDiffOn ℝ ∞ m (Ioi a₀ ×ˢ ball 0 R))
    (hσ : ContDiffOn ℝ ∞ σ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hq : ContDiffOn ℝ ∞ q (Ioi a₀ ×ˢ ball 0 R))
    (hbound : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, |ψ z| ≤ B)
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0))
    {δ h c τ C : ℝ} {P : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0) (hC : 0 ≤ C)
    (hmLower : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, c ≤ Real.exp (-(z.1 + ψ z)) * m z)
    (hσLower : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, c ≤ σ z)
    (hVAxis : ∀ a > a₀, |V (a, 0) - P (1 / (δ * acousticScale h δ a))| ≤
      C * acousticScale h δ a ^ 2)
    (hqAxis : ∀ a > a₀, |q (a, 0)| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a))
    (heq : ∀ phase : ℝ × Space → ℝ,
      ContDiffOn ℝ ∞ phase (physicalGraphTail (a₀ + B) R) →
      (∀ z ∈ physicalGraphTail (a₀ + B) R,
        physicalGraphCoordinates phase z ∈ Ioi a₀ ×ˢ ball 0 R ∧
        physicalGraphMap ψ (physicalGraphCoordinates phase z) = z) →
      (∀ z ∈ Ioi a₀ ×ˢ ball 0 R, physicalGraphMap ψ z ∈ physicalGraphTail (a₀ + B) R →
        physicalGraphCoordinates phase (physicalGraphMap ψ z) = z) →
      let mₚ := physicalGraphPullback phase m
      let Hₚ := fun t x => acousticScale h δ (phase (t, x))
      let σₚ := physicalGraphPullback phase σ
      let Vₚ := physicalGraphPullback phase V
      let qₚ := physicalGraphPullback phase q
      let A := physicalAmplitude p mₚ Hₚ
      ∀ t x, (t, x) ∈ physicalGraphTail (a₀ + B) R →
        physicalConjugatedLinearized p (mₚ t x) A σₚ Vₚ qₚ t x =
          physicalTrialSource p (mₚ t x) (Hₚ t x) A σₚ Vₚ t x -
            physicalNonlinearRemainder p (Hₚ t x) (σₚ t x) (Vₚ t x) (qₚ t x)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M ε : ℝ, 0 < ε →
        ∃ t ∈ Ico 0 T, T - ε < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨phase, hphase, _, hright, hleft, hAxis⟩ :=
    exists_physical_graph_tail_inverse hψ hbound hslope
  have hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail (a₀ + B) R)
      (Ioi a₀ ×ˢ ball 0 R) := fun z hz => (hright z hz).1
  have hmPos : ∀ z ∈ physicalGraphTail (a₀ + B) R,
      0 < physicalGraphPullback phase m z.1 z.2 := by
    intro z hz
    have hpos := hc.trans_le (hmLower (physicalGraphCoordinates phase z) (hmaps hz))
    exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
  have hσPos : ∀ z ∈ physicalGraphTail (a₀ + B) R,
      0 < physicalGraphPullback phase σ z.1 z.2 :=
    fun z hz => hc.trans_le (hσLower (physicalGraphCoordinates phase z) (hmaps hz))
  have hRpos := zero_lt_one.trans hR
  have hzero : (0 : Space) ∈ ball 0 R := mem_ball_self hRpos
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbound (a₀ + 1, 0) ⟨lt_add_one a₀, hzero⟩)
  let t := fun a => -Real.exp (-(a + ψ (a, 0)))
  have hlate : ∀ᶠ a : ℝ in atTop,
      a₀ < a ∧ physicalGraphCoordinates phase (t a, 0) = (a, 0) := by
    filter_upwards [eventually_gt_atTop (a₀ + 2 * B)] with a ha
    refine ⟨?_, (hAxis a hRpos ha).2⟩
    exact (le_add_of_nonneg_right (mul_nonneg zero_le_two hB)).trans_lt ha
  refine exists_forward_blowup_of_physical_correction hp hR hphase
    (contDiffOn_physicalGraphPullback hm hphase hmaps)
    (contDiffOn_physicalGraphPullback hσ hphase hmaps)
    (contDiffOn_physicalGraphPullback hV hphase hmaps)
    (contDiffOn_physicalGraphPullback hq hphase hmaps)
    hmPos hσPos hδ hh hc hτ hperiod hP hC (fun _ _ => rfl)
    (heq phase hphase (fun z hz => ⟨(hright z hz).1, (hright z hz).2.2⟩) hleft)
    (B := B) (ψ := fun a => ψ (a, 0)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hlate.mono fun a ha => hbound (a, 0) ⟨ha.1, hzero⟩
  · exact hlate.mono fun _ ha => congrArg Prod.fst ha.2
  · filter_upwards [hlate] with a ha
    change c ≤ Real.exp (-(a + ψ (a, 0))) * physicalGraphPullback phase m (t a) 0
    rw [physicalGraphPullback_eq_of_coordinates_eq m ha.2]
    exact hmLower (a, 0) ⟨ha.1, hzero⟩
  · filter_upwards [hlate] with a ha
    change c ≤ physicalGraphPullback phase σ (t a) 0
    rw [physicalGraphPullback_eq_of_coordinates_eq σ ha.2]
    exact hσLower (a, 0) ⟨ha.1, hzero⟩
  · filter_upwards [hlate] with a ha
    change |physicalGraphPullback phase V (t a) 0 - P (1 / (δ * acousticScale h δ a))| ≤
      C * acousticScale h δ a ^ 2
    rw [physicalGraphPullback_eq_of_coordinates_eq V ha.2]
    exact hVAxis a ha.1
  · filter_upwards [hlate] with a ha
    change |physicalGraphPullback phase q (t a) 0| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a)
    rw [physicalGraphPullback_eq_of_coordinates_eq q ha.2]
    exact hqAxis a ha.1

end NLW

end
