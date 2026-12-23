module

public import NLW.Acoustic.ShiftedChartGluing

/-! # The interior chart of the shifted acoustic solve

No Dirichlet problem is solved here: the interior chart solution is supplied, and the
periodicity of `f` in the two angles is a separate hypothesis. The module only transfers
the supplied solution and glues it. The periodic open-ball solution of
`exists_shifted_cartesian_solution_of_matched_charts`
consumes an interior chart solution `f` written in the two angles and the
spatial hyperboloid coordinate `x = similarityToHyperboloid y`. This module
reduces the three interior inputs of that theorem (regularity at the read
points, the two periods, and the physical shifted equation on the inner
part of the ball) to statements native to the hyperboloid frame:

* smoothness of `f` on an open product `univ ×ˢ ball 0 ρ` whose radius
  exceeds the hyperboloid image of the gluing radius;
* the normalized Cartesian interior equation of Theorem 3(i) at each angle and each point of the
  inner ball.

The slice regularity required by the transfer is derived from the smoothness
of `f`, so it is not a separate hypothesis.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => Angles × ℝ × Space
local notation "ST" => ℝ × Space

/-- The hyperboloid image of the closed similarity ball of radius `r < 1`
lies in the closed ball of radius `r / √(1 - r²)`. -/
theorem norm_similarityToHyperboloid_le {r : ℝ} {y : Space} (hr : r < 1) (hy : ‖y‖ ≤ r) :
    ‖similarityToHyperboloid y‖ ≤ r / Real.sqrt (1 - r ^ 2) := by
  have h0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hr0 : 0 ≤ r := h0.trans hy
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr two_ne_zero
  have hyr : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hy 2
  have hsq : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - ‖y‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  unfold similarityToHyperboloid
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_eq_div]
  exact div_le_div₀ hr0 hy hpos hsq

/-- Smoothness of the interior chart on an open product supplies regularity
at every point read by the Cartesian pullback inside the gluing radius. -/
theorem contDiffAt_shiftedInterior_of_contDiffOn {m : ℕ∞ω} {f : Slow → ℝ} {r ρ : ℝ}
    (hr : r < 1) (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (hf : ContDiffOn ℝ m f (univ ×ˢ ball (0 : Space) ρ)) :
    ∀ z : Slow, ‖z.2‖ ≤ r → ContDiffAt ℝ m f (z.1, similarityToHyperboloid z.2) := by
  intro z hz
  apply hf.contDiffAt
  apply (isOpen_univ.prod isOpen_ball).mem_nhds
  exact ⟨mem_univ _, mem_ball_zero_iff.2
    ((norm_similarityToHyperboloid_le hr hz).trans_lt hρ)⟩

/-- Restriction along a slow orbit preserves regularity at the start of the orbit. -/
theorem contDiffAt_graphTrialBallSlowSlice {n : ℕ∞ω} {rate η : Angles} {f : Slow → ℝ}
    {x : Space} (hf : ContDiffAt ℝ n f (η, x)) :
    ContDiffAt ℝ n (graphTrialBallSlowSlice rate η f) ((0 : ℝ), x) := by
  have hT : ContDiffAt ℝ n (fun z : ST ↦ (z.1 • rate + η, z.2)) ((0 : ℝ), x) :=
    ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
  have hf' : ContDiffAt ℝ n f ((fun z : ST ↦ (z.1 • rate + η, z.2)) ((0 : ℝ), x)) := by
    change ContDiffAt ℝ n f ((0 : ℝ) • rate + η, x)
    rw [zero_smul, zero_add]
    exact hf
  exact hf'.comp ((0 : ℝ), x) hT

/-- **Interior chart equation** (Theorem 3(i)). The normalized Cartesian interior equation in the
hyperboloid frame, at every angle and every point of the inner ball, gives the physical shifted
equation for the interior pullback in exactly the form `hi` of
`exists_shifted_cartesian_solution_of_matched_charts`. -/
theorem shiftedInteriorCartesian_solves
    {α L δ γ ε r R : ℝ} (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1) (hε : ε ≠ 0)
    (hr : r < 1) (e : OrthonormalBasis (Fin 3) ℝ Space) (rate : Angles)
    {base b f : Slow → ℝ} (g : Angles → ST → ℝ)
    (hbase : ∀ η y, ‖y‖ ≤ r →
      graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
    (hg : ∀ η y, ‖y‖ ≤ r → ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
    (hf : ∀ η y, ‖y‖ ≤ r → ContDiffAt ℝ 2 f (η, similarityToHyperboloid y))
    (hw : ∀ η y, ‖y‖ ≤ r →
      0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
    (hW : ∀ η y, ‖y‖ ≤ r →
      0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
    (hzero : ∀ η y, ‖y‖ ≤ r →
      graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph (g η) q.1) ((0, y), 0) = 0)
    (heq : ∀ η y, ‖y‖ ≤ r →
      let x : ST := (0, similarityToHyperboloid y)
      let U := acousticInteriorCenteredVariation γ 0 (graphTrialBallSlowSlice rate η f)
      let c := α * ε / 2
      let p := acousticInteriorCartesianFirst e (g η) x
      acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U x)
        (acousticInteriorCartesianSecond e (g η) x)
        (c • acousticInteriorCartesianSecond e U x) / c =
          (seedSpacelike p / seedSlope p) * b (η, y)) :
    ∀ η y, y ∈ closedBall (0 : Space) R → ‖y‖ ≤ r →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedInteriorCartesian f)) (0, y) = b (η, y) := by
  intro η y _ hy
  exact shiftedInteriorCartesian_solves_at hα hL hLam hε e rate η (hy.trans_lt hr)
    (hbase η y hy) (hg η y hy) (contDiffAt_graphTrialBallSlowSlice (hf η y hy))
    (hw η y hy) (hW η y hy) (hzero η y hy) (heq η y hy)

/-- **Periodic assembly from a hyperboloid-frame interior solution** (Theorem 3(i)). The interior
inputs of `exists_shifted_cartesian_solution_of_matched_charts` are replaced by smoothness and
periodicity of the interior chart on an open product and the normalized interior equation in the
hyperboloid frame. The outer chart inputs are unchanged. -/
theorem exists_shifted_cartesian_solution_of_hyperboloid_interior
    {m : ℕ} {L₁ L₂ r₁ r r₂ R R' ρ α L δ γ ε : ℝ} (rate Ω : Angles)
    {H d : ℝ → ℝ} {base b f : Slow → ℝ} {F : Outer → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : Angles → ST → ℝ)
    (hm : 2 ≤ m) (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1) (hε : ε ≠ 0)
    (hRR' : R < R') (hr : 0 < r) (hrUnit : r < 1)
    (h₁ : r₁ < r) (h₂ : r < r₂) (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (hf : ContDiffOn ℝ m f (univ ×ˢ ball (0 : Space) ρ))
    (hF : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' →
      let q := shiftedCartesianNullChart α L z
      ContDiffAt ℝ m H q.2.1 ∧ ContDiffAt ℝ m d q.2.1 ∧ d q.2.1 ≠ 0 ∧
        ContDiffAt ℝ m F (q.1 + (H q.2.1 / ε) • Ω, q.2))
    (hf₁ : Periodic f ((L₁, 0), 0)) (hf₂ : Periodic f ((0, L₂), 0))
    (hF₁ : Periodic F ((L₁, 0), 0)) (hF₂ : Periodic F ((0, L₂), 0))
    (hmatch : ∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
      shiftedInteriorCartesian f z = shiftedOuterCartesian α L ε Ω H d F z)
    (hbase : ∀ η y, ‖y‖ ≤ r →
      graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
    (hg : ∀ η y, ‖y‖ ≤ r → ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
    (hw : ∀ η y, ‖y‖ ≤ r →
      0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
    (hW : ∀ η y, ‖y‖ ≤ r →
      0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
    (hzero : ∀ η y, ‖y‖ ≤ r →
      graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph (g η) q.1) ((0, y), 0) = 0)
    (heq : ∀ η y, ‖y‖ ≤ r →
      let x : ST := (0, similarityToHyperboloid y)
      let U := acousticInteriorCenteredVariation γ 0 (graphTrialBallSlowSlice rate η f)
      let c := α * ε / 2
      let p := acousticInteriorCartesianFirst e (g η) x
      acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U x)
        (acousticInteriorCartesianSecond e (g η) x)
        (c • acousticInteriorCartesianSecond e U x) / c =
          (seedSpacelike p / seedSlope p) * b (η, y))
    (ho : ∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F)) (0, y) = b (η, y)) :
    ∃ (u : Slow → ℝ) (S : ℝ), R < S ∧ ContDiffOn ℝ m u (univ ×ˢ ball (0 : Space) S) ∧
      Periodic u ((L₁, 0), 0) ∧ Periodic u ((0, L₂), 0) ∧
      ∀ η y, y ∈ closedBall (0 : Space) R →
        graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
          (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y) := by
  have hreg := contDiffAt_shiftedInterior_of_contDiffOn hrUnit hρ hf
  have hm2 : ((2 : ℕ) : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hf2 : ∀ η y, ‖y‖ ≤ r → ContDiffAt ℝ 2 f (η, similarityToHyperboloid y) :=
    fun η y hy ↦ (hreg (η, y) hy).of_le hm2
  exact exists_shifted_cartesian_solution_of_matched_charts rate Ω hRR' hr hrUnit h₁ h₂
    (mul_pos hα hL).ne' hreg hF hf₁ hf₂ hF₁ hF₂ hmatch
    (shiftedInteriorCartesian_solves hα hL hLam hε hrUnit e rate g hbase hg hf2 hw hW hzero heq)
    ho

end NLW
