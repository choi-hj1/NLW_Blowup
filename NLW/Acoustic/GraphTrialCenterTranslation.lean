module

public import NLW.Acoustic.GraphTrialFromBall
public import NLW.Acoustic.GraphTrialResidualDecay

/-! # Center translations of the graph trial

The graph and wave coefficient spaces retain independent slow angles. Centering
restricts the slow angles to an affine orbit while keeping the scale and the
fast angle independent. The same restrictions apply before and after smoothing.
-/

public section

namespace NLW

open ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "AP" => (ℝ × ST) × ℝ

section AffineJets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every argument of the coefficient jet is transformed by the linear part
of the affine restriction. -/
theorem iteratedFDeriv_graphTrial_affine {f : Y → ℝ} {m : ℕ} {x : X}
    (L : X →L[ℝ] Y) (c : Y) (hf : ContDiffAt ℝ m f (L x + c)) :
    iteratedFDeriv ℝ m (fun z ↦ f (L z + c)) x =
      (iteratedFDeriv ℝ m f (L x + c)).compContinuousLinearMap (fun _ ↦ L) := by
  let g := fun z : Y ↦ f (z + c)
  have hg : ContDiffAt ℝ m g (L x) :=
    hf.comp (L x) (contDiffAt_id.add contDiffAt_const)
  obtain ⟨U, ho, hx, hU⟩ := hg.contDiffOn' le_rfl (by simp)
  have hU' : ContDiffOn ℝ m g U := by simpa using hU
  have hp : IsOpen (L ⁻¹' U) := ho.preimage L.continuous
  have hd := L.iteratedFDerivWithin_comp_right hU' ho.uniqueDiffOn hp.uniqueDiffOn hx
    (le_rfl : (m : ℕ∞ω) ≤ m)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx,
    iteratedFDerivWithin_of_isOpen _ hp (show x ∈ L ⁻¹' U from hx)] at hd
  exact hd.trans (congrArg
    (fun D : Y [×m]→L[ℝ] ℝ ↦ D.compContinuousLinearMap (fun _ ↦ L))
    (iteratedFDeriv_comp_add_right (f := f) m c (L x)))

/-- Uniform ambient bounds become uniform centered bounds, with the
operator norm of the restriction raised to the derivative order. -/
theorem graphTrial_affine_coefficient_jets {f : Y → ℝ} {n : ℕ}
    (L : X →L[ℝ] Y) (hf : ContDiff ℝ n f)
    (hb : ∀ j ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ B) :
    (∀ c : Y, ContDiff ℝ n (fun z ↦ f (L z + c))) ∧
    (∀ j ≤ n, ∃ C : ℝ, ∀ (c : Y) (x : X),
      ‖iteratedFDeriv ℝ j (fun z ↦ f (L z + c)) x‖ ≤ C) := by
  refine ⟨fun c ↦ hf.comp (L.contDiff.add contDiff_const), ?_⟩
  intro j hj
  obtain ⟨B, hB⟩ := hb j hj
  refine ⟨B * ‖L‖ ^ j, fun c x ↦ ?_⟩
  rw [iteratedFDeriv_graphTrial_affine L c (hf.contDiffAt.of_le (Nat.cast_le.mpr hj))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) _)

end AffineJets

section Charts

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Restrict the lifted profile chart to the slow orbit, keeping its fast angle
as an independent real coordinate. -/
@[expose] noncomputable def graphTrialSlowProfileChart (rate : E)
    (Q : (E × ℝ) × ST →L[ℝ] W) : ℝ × ST →L[ℝ] W :=
  let S := snd ℝ ℝ ST
  Q.comp (((((fst ℝ E ST).comp (graphTrialSlowArgument rate)).comp S).prod
    (fst ℝ ℝ ST)).prod S)

/-- Translation in centered time adds the anchor to physical time and adds the
slow increment to the anchor angle. -/
theorem graphTrial_slow_graph_translate (rate η : E) (a : ℝ)
    (L : E × ST →L[ℝ] G) (z : ST) :
    (L.comp (graphTrialSlowArgument rate)) z + L (η, (a, 0)) =
      L (z.1 • rate + η, (z.1 + a, z.2)) := by
  rw [ContinuousLinearMap.comp_apply, ← map_add]
  change L (z.1 • rate + η, (z.1 + a, z.2 + 0)) = _
  rw [add_zero]

/-- The profile center translates the slow angle and time and fixes the fast
angle coordinate. -/
theorem graphTrial_slow_profile_translate (rate η : E) (a : ℝ)
    (Q : (E × ℝ) × ST →L[ℝ] W) (θ : ℝ) (z : ST) :
    graphTrialSlowProfileChart rate Q (θ, z) + Q ((η, 0), (a, 0)) =
      Q ((z.1 • rate + η, θ), (z.1 + a, z.2)) := by
  change Q ((z.1 • rate, θ), z) + Q ((η, 0), (a, 0)) = _
  rw [← map_add]
  change Q ((z.1 • rate + η, θ + 0), (z.1 + a, z.2 + 0)) = _
  rw [add_zero, add_zero]

/-- The leading oscillator in the ambient wave space restricts to the same
scalar oscillator at every slow center. -/
theorem graphTrial_lifted_oscillator_translate (rate η : E) (a : ℝ)
    (Q : (E × ℝ) × ST →L[ℝ] W) (Qθ : W →L[ℝ] ℝ)
    (hθ : ∀ q, Qθ (Q q) = q.1.2) (P : ℝ → ℝ) (θ : ℝ) (z : ST) :
    (P ∘ Qθ) (graphTrialSlowProfileChart rate Q (θ, z) + Q ((η, 0), (a, 0))) = P θ := by
  rw [graphTrial_slow_profile_translate, Function.comp_apply, hθ]

/-- The derivative of the profile in its centered angle is the ambient
coefficient derivative in the lifted unit-angle direction. -/
theorem hasDerivAt_graphTrial_centered_profile {f : W → ℝ}
    (rate η : E) (a : ℝ) (Q : (E × ℝ) × ST →L[ℝ] W) (θ : ℝ) (z : ST)
    (hf : DifferentiableAt ℝ f
      (graphTrialSlowProfileChart rate Q (θ, z) + Q ((η, 0), (a, 0)))) :
    HasDerivAt (fun t ↦ f (graphTrialSlowProfileChart rate Q (t, z) + Q ((η, 0), (a, 0))))
      (fderiv ℝ f (graphTrialSlowProfileChart rate Q (θ, z) + Q ((η, 0), (a, 0)))
        (Q ((0, 1), 0))) θ := by
  let V := graphTrialSlowProfileChart rate Q
  have hmap : HasDerivAt (fun t : ℝ ↦ (t, z)) (1, 0) θ :=
    (hasDerivAt_id' θ).prodMk (hasDerivAt_const θ z)
  have hV := (HasFDerivAt.comp_hasDerivAt θ (V.hasFDerivAt (x := (θ, z))) hmap).add_const
    (Q ((η, 0), (a, 0)))
  have hdir : V (1, 0) = Q ((0, 1), 0) := by
    change Q (((0 : ℝ) • rate, 1), 0) = _
    rw [zero_smul]
  rw [hdir] at hV
  exact HasFDerivAt.comp_hasDerivAt θ hf.hasFDerivAt hV

/-- The centered angle derivative is jointly regular with one fewer
derivative than the ambient coefficient. -/
theorem contDiff_graphTrial_centered_profile_deriv {n : ℕ} {f : W → ℝ}
    (rate η : E) (a : ℝ) (Q : (E × ℝ) × ST →L[ℝ] W)
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (fun q : ℝ × ST ↦
      deriv (fun t ↦ f (graphTrialSlowProfileChart rate Q (t, q.2) + Q ((η, 0), (a, 0)))) q.1) := by
  let L := graphTrialSlowProfileChart rate Q
  let c := Q ((η, 0), (a, 0))
  have hd : Differentiable ℝ f := hf.differentiable (by exact_mod_cast Nat.succ_ne_zero n)
  have heq : (fun q : ℝ × ST ↦ deriv (fun t ↦ f (L (t, q.2) + c)) q.1) =
      fun q ↦ fderiv ℝ f (L q + c) (Q ((0, 1), 0)) :=
    funext fun q ↦ (hasDerivAt_graphTrial_centered_profile rate η a Q q.1 q.2 (hd _)).deriv
  change ContDiff ℝ n (fun q : ℝ × ST ↦ deriv (fun t ↦ f (L (t, q.2) + c)) q.1)
  rw [heq]
  have hn : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (le_rfl : n + 1 ≤ n + 1)
  exact ((hf.fderiv_right hn).comp (L.contDiff.add contDiff_const)).clm_apply contDiff_const

/-- A centered slow derivative holds the fast angle fixed and differentiates
the ambient graph along the slow rate and the logarithmic scale field. -/
theorem graphTrial_centered_graph_clock_deriv (rate η : E) (a δ : ℝ)
    (L : E × ST →L[ℝ] G) {F : ℝ → G → ℝ} (q : Point)
    (hf : DifferentiableAt ℝ (fun r : ℝ × G ↦ F r.1 r.2)
      (q.2, L (q.1.1 • rate + η, (q.1.1 + a, q.1.2)))) :
    acousticFieldDeriv (trialClockField δ 1 (fun _ : ST ↦ (1, 0)))
      (trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0))) F) q =
      fderiv ℝ (fun r : ℝ × G ↦ F r.1 r.2)
        (q.2, L (q.1.1 • rate + η, (q.1.1 + a, q.1.2))) (-δ * q.2, L (rate, (1, 0))) := by
  let M : Point →L[ℝ] ℝ × G :=
    (snd ℝ ST ℝ).prod ((L.comp (graphTrialSlowArgument rate)).comp (fst ℝ ST ℝ))
  let c : ℝ × G := (0, L (η, (a, 0)))
  have hpoint : M q + c = (q.2, L (q.1.1 • rate + η, (q.1.1 + a, q.1.2))) := by
    change (q.2 + 0, (L.comp (graphTrialSlowArgument rate)) q.1 + L (η, (a, 0))) = _
    rw [add_zero, graphTrial_slow_graph_translate]
  have hF : HasFDerivAt (fun r : ℝ × G ↦ F r.1 r.2)
      (fderiv ℝ (fun r : ℝ × G ↦ F r.1 r.2)
        (q.2, L (q.1.1 • rate + η, (q.1.1 + a, q.1.2)))) (M q + c) := by
    rw [hpoint]
    exact hf.hasFDerivAt
  have hD := hF.comp q ((M.hasFDerivAt (x := q)).add_const c)
  have heq : (fun z ↦ F (M z + c).1 (M z + c).2) =
      trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0))) F := by
    funext z
    change F (z.2 + 0) ((L.comp (graphTrialSlowArgument rate)) z.1 + L (η, (a, 0))) = _
    rw [add_zero]
    rfl
  change fderiv ℝ _ q (trialClockField δ 1 (fun _ : ST ↦ (1, 0)) q) = _
  rw [← heq]
  change fderiv ℝ ((fun r : ℝ × G ↦ F r.1 r.2) ∘ fun z ↦ M z + c) q _ = _
  rw [hD.fderiv]
  change fderiv ℝ _ _ (-δ * 1 * q.2, L ((1 : ℝ) • rate, (1, 0))) = _
  rw [mul_one, one_smul]

end Charts


section BallCharts

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The graph chart used by the ball constructor forgets time before
converting from ball coordinates to convolution coordinates. -/
@[expose] def graphTrialBallGraphChart (e : G ≃L[ℝ] E × Space) : E × ST →L[ℝ] G :=
  (e.symm : E × Space →L[ℝ] G).comp
    ((fst ℝ E ST).prod ((snd ℝ ℝ Space).comp (snd ℝ E ST)))

/-- The wave chart used by the ball constructor keeps both angle variables
and the spatial point. -/
@[expose] def graphTrialBallWaveChart (e : W ≃L[ℝ] (E × ℝ) × Space) :
    (E × ℝ) × ST →L[ℝ] W :=
  (e.symm : (E × ℝ) × Space →L[ℝ] W).comp
    ((fst ℝ (E × ℝ) ST).prod ((snd ℝ ℝ Space).comp (snd ℝ (E × ℝ) ST)))

/-- In convolution coordinates the fast-angle projection is the angle of the
corresponding point of the ball domain. -/
@[expose] def graphTrialBallFastAngle (e : W ≃L[ℝ] (E × ℝ) × Space) : W →L[ℝ] ℝ :=
  (snd ℝ E ℝ).comp ((fst ℝ (E × ℝ) Space).comp (e : W →L[ℝ] (E × ℝ) × Space))

/-- The fast-angle projection inverts the fast-angle part of the wave chart. -/
theorem graphTrialBallFastAngle_waveChart (e : W ≃L[ℝ] (E × ℝ) × Space)
    (q : (E × ℝ) × ST) : graphTrialBallFastAngle e (graphTrialBallWaveChart e q) = q.1.2 :=
  congrArg (fun r : (E × ℝ) × Space ↦ r.1.2) (e.apply_symm_apply (q.1, q.2.2))

/-- The centered graph argument in the original ball coordinates. -/
theorem graphTrialBallGraphChart_translate (e : G ≃L[ℝ] E × Space)
    (rate η : E) (a : ℝ) (z : ST) :
    ((graphTrialBallGraphChart e).comp (graphTrialSlowArgument rate)) z +
      graphTrialBallGraphChart e (η, (a, 0)) =
      e.symm (z.1 • rate + η, z.2) :=
  graphTrial_slow_graph_translate rate η a (graphTrialBallGraphChart e) z

/-- The centered wave argument in the original ball coordinates. -/
theorem graphTrialBallWaveChart_translate (e : W ≃L[ℝ] (E × ℝ) × Space)
    (rate η : E) (a θ : ℝ) (z : ST) :
    graphTrialSlowProfileChart rate (graphTrialBallWaveChart e) (θ, z) +
      graphTrialBallWaveChart e ((η, 0), (a, 0)) =
      e.symm ((z.1 • rate + η, θ), z.2) :=
  graphTrial_slow_profile_translate rate η a (graphTrialBallWaveChart e) θ z

end BallCharts

section Reflection

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Reflection commutes locally with any affine restriction into the open
spatial ball. In centered coordinates the full derivative is obtained from
the original within-ball derivative by applying the chart to every argument. -/
theorem iteratedFDeriv_trialBallCoefficientExtension_affine
    (e : X ≃L[ℝ] A × Space) {k j : ℕ} {R : ℝ} (hR : 0 < R) (hj : j ≤ k)
    {f : A × Space → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ k f (trialBallDomain A R))
    (hb : ∀ l ≤ k, ∀ x ∈ trialBallDomain A R,
      ‖iteratedFDerivWithin ℝ l f (trialBallDomain A R) x‖ ≤ B)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Z →L[ℝ] A × Space) (c : A × Space) {z : Z}
    (hz : (L z + c).2 ∈ ball (0 : Space) R) :
    let F := trialBallCoefficientExtension e k R f
    (fun y ↦ F (e.symm (L y + c))) =ᶠ[𝓝 z] (fun y ↦ f (L y + c)) ∧
    iteratedFDeriv ℝ j (fun y ↦ F (e.symm (L y + c))) z =
      (iteratedFDerivWithin ℝ j f (trialBallDomain A R) (L z + c)).compContinuousLinearMap
        (fun _ ↦ L) := by
  let F := trialBallCoefficientExtension e k R f
  obtain ⟨hreg, _, heq, _, hjet, _⟩ :=
    trialBallCoefficientExtension_jets e hR hB hf hb
      (periods := ∅) (fun _ ha ↦ (Set.notMem_empty _ ha).elim)
  have hc : Continuous (fun y ↦ L y + c) := L.continuous.add continuous_const
  have hmem : L z + c ∈ trialBallDomain A R :=
    ⟨mem_univ _, ball_subset_closedBall hz⟩
  have hnear : (fun y ↦ F (e.symm (L y + c))) =ᶠ[𝓝 z] (fun y ↦ f (L y + c)) := by
    filter_upwards [hc.continuousAt.eventually
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ (L z + c).1, hz⟩)] with y hy
    exact heq ⟨mem_univ _, ball_subset_closedBall hy.2⟩
  refine ⟨hnear, ?_⟩
  have hpull : ContDiff ℝ j (F ∘ e.symm) :=
    (hreg.comp e.symm.contDiff).of_le (Nat.cast_le.mpr hj)
  change iteratedFDeriv ℝ j (fun y ↦ (F ∘ e.symm) (L y + c)) z = _

  rw [iteratedFDeriv_graphTrial_affine L c hpull.contDiffAt, hjet j hj _ hmem]

/-- All coefficients reflected at the orders in `GraphTrialFromBall` have
the 1101 globally bounded ambient derivatives used in the smoothing comparison. -/
theorem graphTrialBallExtension_residual_coefficient_jets
    {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (eG : G ≃L[ℝ] E × Space) (eW : W ≃L[ℝ] (E × ℝ) × Space)
    {R₁ : ℝ} (hR₁ : 0 < R₁)
    (base : E × Space → ℝ) (corr : ℕ → E × Space → ℝ)
    (wave : ℕ → (E × ℝ) × Space → ℝ)
    (hb : ContDiffOn ℝ (2060 : ℕ) base (trialBallDomain E R₁))
    (hbB : ∃ B ≥ 0, ∀ j ≤ 2060, ∀ x ∈ trialBallDomain E R₁,
      ‖iteratedFDerivWithin ℝ j base (trialBallDomain E R₁) x‖ ≤ B)
    (hf : ∀ i ∈ Finset.Icc 2 199,
      ContDiffOn ℝ (trialPhaseBallOrder i) (corr i) (trialBallDomain E R₁))
    (hfB : ∀ i ∈ Finset.Icc 2 199, ∃ B ≥ 0, ∀ j ≤ trialPhaseBallOrder i,
      ∀ x ∈ trialBallDomain E R₁,
        ‖iteratedFDerivWithin ℝ j (corr i) (trialBallDomain E R₁) x‖ ≤ B)
    (hV : ∀ i ∈ Finset.Icc 2 200,
      ContDiffOn ℝ (trialWaveBallOrder i) (wave i) (trialBallDomain (E × ℝ) R₁))
    (hVB : ∀ i ∈ Finset.Icc 2 200, ∃ B ≥ 0, ∀ j ≤ trialWaveBallOrder i,
      ∀ x ∈ trialBallDomain (E × ℝ) R₁,
        ‖iteratedFDerivWithin ℝ j (wave i) (trialBallDomain (E × ℝ) R₁) x‖ ≤ B) :
    let b := trialBallCoefficientExtension eG 2060 R₁ base
    let c i := trialBallCoefficientExtension eG (trialPhaseBallOrder i) R₁ (corr i)
    let V i := trialBallCoefficientExtension eW (trialWaveBallOrder i) R₁ (wave i)
    (ContDiff ℝ (1101 : ℕ) b ∧
      ∀ j ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) ∧
    (∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (c i) ∧
      ∀ j ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (c i) x‖ ≤ B) ∧
    (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (V i) ∧
      ∀ j ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (V i) x‖ ≤ B) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB, hjet⟩ := hbB
    obtain ⟨hr, hbnd, _⟩ := trialBallCoefficientExtension_jets eG hR₁ hB hb hjet
      (periods := ∅) (fun _ ha ↦ (Set.notMem_empty _ ha).elim)
    exact ⟨hr.of_le (by decide), fun j hj ↦ hbnd j (hj.trans (by decide))⟩
  · intro i hi
    obtain ⟨B, hB, hjet⟩ := hfB i hi
    obtain ⟨hr, hbnd, _⟩ := trialBallCoefficientExtension_jets eG hR₁ hB (hf i hi) hjet
      (periods := ∅) (fun _ ha ↦ (Set.notMem_empty _ ha).elim)
    have hk : 1101 ≤ trialPhaseBallOrder i := (by decide : 1101 ≤ 2000).trans
      (trial_ball_order_budget ((Finset.mem_Icc.mp hi).2.trans (by decide))).2.1
    exact ⟨hr.of_le (Nat.cast_le.mpr hk), fun j hj ↦ hbnd j (hj.trans hk)⟩
  · intro i hi
    obtain ⟨B, hB, hjet⟩ := hVB i hi
    obtain ⟨hr, hbnd, _⟩ := trialBallCoefficientExtension_jets eW hR₁ hB (hV i hi) hjet
      (periods := ∅) (fun _ ha ↦ (Set.notMem_empty _ ha).elim)
    have hk : 1101 ≤ trialWaveBallOrder i := (by decide : 1101 ≤ 2060).trans
      (trial_ball_order_budget (Finset.mem_Icc.mp hi).2).1
    exact ⟨hr.of_le (Nat.cast_le.mpr hk), fun j hj ↦ hbnd j (hj.trans hk)⟩

end Reflection


section PolynomialJets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem coefficient_self_comparison {I : Type*} (x : I → Y)
    {n : ℕ} {f : Y → ℝ} (hf : ContDiff ℝ n f)
    (hb : ∀ j ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ B) :
    TrialJetComparison x (fun _ ↦ 0) n (fun _ ↦ f) (fun _ ↦ f) := by
  choose B hB using hb
  let C := ∑ j : Fin (n + 1), B j (Nat.le_of_lt_succ j.isLt)
  have hnonneg (j : Fin (n + 1)) : 0 ≤ B j (Nat.le_of_lt_succ j.isLt) :=
    (norm_nonneg _).trans (hB _ _ 0)
  refine ⟨fun _ ↦ hf.contDiffAt, fun _ ↦ hf.contDiffAt,
    ⟨C, Finset.sum_nonneg (fun j _ ↦ hnonneg j), ?_⟩⟩
  intro i j hj
  let l : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hl : B j hj ≤ C := Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ l)
  exact ⟨(hB j hj _).trans hl, (hB j hj _).trans hl, by simp⟩

/-- The joint jets of a finite centered polynomial are bounded uniformly over
every center, every slow point, and the closed unit scale interval. The
degree-zero coefficient can be the lifted oscillator. -/
theorem exists_graphTrial_centered_polynomial_jet_bound {ι : Type*}
    (s : Finset ι) (d : ι → ℕ) (f : ι → Y → ℝ) (L : X →L[ℝ] Y) (n : ℕ)
    (hf : ∀ l ∈ s, ContDiff ℝ n (f l))
    (hb : ∀ l ∈ s, ∀ j ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (f l) y‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (c : Y) (z : X) (H : ℝ), H ∈ Icc 0 1 →
      let F := fun q : X × ℝ ↦ trialUnsmoothedSum s d f q.2 (L q.1 + c)
      ContDiffAt ℝ n F (z, H) ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j F (z, H)‖ ≤ C := by
  let I := Y × X × Icc (0 : ℝ) 1
  let x (i : I) : X × ℝ := (i.2.1, i.2.2)
  have hzero (i : I) : (0 : ℝ) ≤ 0 := le_rfl
  have hscale : TrialJetComparison (fun i ↦ (x i).2) (fun _ ↦ 0) n
      (fun _ ↦ id) (fun _ ↦ id) :=
    TrialJetComparison.coordinate hzero zero_le_one fun i ↦ by
      rw [Real.norm_of_nonneg i.2.2.property.1]
      exact i.2.2.property.2
  have hproj : TrialJetComparison x (fun _ ↦ 0) n (fun _ q ↦ q.2) (fun _ q ↦ q.2) := by
    simpa only [show (snd ℝ X ℝ : X × ℝ → ℝ) = Prod.snd from rfl, add_zero, id_eq]
      using hscale.comp_affine hzero (snd ℝ X ℝ) (fun _ ↦ 0) (z := x) (fun i ↦ by simp)
  let F (i : I) (q : X × ℝ) := trialUnsmoothedSum s d f q.2 (L q.1 + i.1)
  have hF : TrialJetComparison x (fun _ ↦ 0) n F F := by
    unfold F trialUnsmoothedSum
    apply TrialJetComparison.sum s hzero
    intro l hl
    have hc := coefficient_self_comparison (fun i ↦ L (x i).1 + i.1) (hf l hl) (hb l hl)
    exact (hproj.pow hzero (d l)).mul
      (hc.comp_affine hzero (L.comp (fst ℝ X ℝ)) (fun i ↦ i.1) (fun _ ↦ rfl)) hzero
  obtain ⟨C, hC, hCb⟩ := hF.bounds
  refine ⟨C, hC, fun c z H hH ↦ ?_⟩
  let i : I := (c, z, ⟨H, hH⟩)
  exact ⟨hF.smooth_left i, fun j hj ↦ (hCb i j hj).1⟩

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- Iterating the logarithmic scale derivative multiplies each monomial by
its degree at each step. -/

theorem trialLogDerivative_iterate_unsmoothed_sum {ι : Type*}
    (s : Finset ι) (d : ι → ℕ) (f : ι → Y → ℝ) (j : ℕ) (H : ℝ) (y : Y) :
    (trialLogDerivative^[j] (fun t ↦ trialUnsmoothedSum s d f t y)) H =
      ∑ l ∈ s, ((d l : ℝ) ^ j * H ^ d l) * f l y := by
  induction j generalizing H with
  | zero => simp [trialUnsmoothedSum]
  | succ j ih =>
    have hd := HasDerivAt.fun_sum (u := s) fun l _ ↦
      ((((hasDerivAt_id' H).pow (d l)).const_mul ((d l : ℝ) ^ j)).mul_const (f l y))
    have hd' := hd.deriv
    simp only [Pi.pow_apply, mul_one] at hd'
    rw [Function.iterate_succ_apply', trialLogDerivative, funext ih, hd', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    cases d l with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring

/-- The unsmoothed coefficient polynomial has bounded mixed argument and
logarithmic scale jets at every center. -/
theorem exists_trialUnsmoothedSum_log_jet_bound {ι : Type*}
    (s : Finset ι) (d : ι → ℕ) (f : ι → Y → ℝ) (n : ℕ)
    (hf : ∀ l ∈ s, ContDiff ℝ n (f l))
    (hb : ∀ l ∈ s, ∀ k ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (f l) y‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ j m, j + m ≤ n → ∀ H ∈ Icc (0 : ℝ) 1, ∀ y : Y,
      ‖iteratedFDeriv ℝ m (fun r ↦ (trialLogDerivative^[j]
        (fun t ↦ trialUnsmoothedSum s d f t r)) H) y‖ ≤ C := by
  let I := Icc (0 : ℝ) 1 × Fin (n + 1) × Y
  let α (l : ι) (i : I) := (d l : ℝ) ^ (i.2.1 : ℕ) * (i.1 : ℝ) ^ d l
  have hzero (i : I) : (0 : ℝ) ≤ 0 := le_rfl
  have hF : TrialJetComparison (fun i : I ↦ i.2.2) (fun _ ↦ 0) n
      (fun i r ↦ ∑ l ∈ s, α l i * f l r) (fun i r ↦ ∑ l ∈ s, α l i * f l r) := by
    apply TrialJetComparison.sum s hzero
    intro l hl
    have hα (i : I) : ‖α l i‖ ≤ (max 1 (d l : ℝ)) ^ n := by
      have hd : 0 ≤ (d l : ℝ) := Nat.cast_nonneg _
      have hH := i.1.property
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hd _) (pow_nonneg hH.1 _))]
      calc
        _ ≤ (d l : ℝ) ^ (i.2.1 : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hH.1 hH.2) (pow_nonneg hd _)
        _ ≤ (max 1 (d l : ℝ)) ^ (i.2.1 : ℕ) := by
          rw [mul_one]
          exact pow_le_pow_left₀ hd (le_max_right _ _) _
        _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ i.2.1.isLt)
    exact (TrialJetComparison.const hzero (α l)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hα).mul
      (coefficient_self_comparison (fun i : I ↦ i.2.2) (hf l hl) (hb l hl)) hzero
  obtain ⟨C, hC, hCb⟩ := hF.bounds
  refine ⟨C, hC, fun j m hjm H hH y ↦ ?_⟩
  simp_rw [trialLogDerivative_iterate_unsmoothed_sum]
  let i : I := (⟨H, hH⟩, ⟨j, Nat.lt_succ_of_le (by omega)⟩, y)
  exact (hCb i m (by omega)).1

end PolynomialJets


section Oscillator

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The lifted smooth periodic oscillator has bounded ambient jets at
every order, even when the slow coordinates range over the full chart. -/
theorem graphTrial_lifted_oscillator_jets (Qθ : W →L[ℝ] ℝ)
    {P : ℝ → ℝ} {τ : ℝ} (hτ : τ ≠ 0) (hper : Periodic P τ)
    (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (P ∘ Qθ) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ w, ‖iteratedFDeriv ℝ j (P ∘ Qθ) w‖ ≤ C := by
  refine ⟨hP.comp Qθ.contDiff, ?_⟩
  intro j
  have hp : Periodic (iteratedFDeriv ℝ j P) τ := by
    intro t
    rw [← iteratedFDeriv_comp_add_right (f := P) j τ t]
    exact congrArg (fun f ↦ iteratedFDeriv ℝ j f t) hper.funext
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (hp.isBounded_of_continuous hτ (hP.continuous_iteratedFDeriv (by simp)))
  refine ⟨B * ‖Qθ‖ ^ j, fun w ↦ ?_⟩
  rw [Qθ.iteratedFDeriv_comp_right hP w (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hB _ ⟨Qθ w, rfl⟩) (pow_nonneg (norm_nonneg _) _)

end Oscillator

section Identities

open MeasureTheory

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The two centered smoothed data are restrictions of the independent-clock
data at the same scale. In the wave restriction the lifted oscillator and
every wave correction use the same ambient coefficient argument. -/
theorem graphTrial_centered_smoothed_eq_independent (rate η : E) (a θ : ℝ)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W) (Qθ : W →L[ℝ] ℝ)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ) (q : Point) :
    trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0)))
        (trialSmoothedGraph base corr) q =
      graphTrialIndependentSmoothedGraph L base corr
        ((q.1.1 • rate + η, q.2), (q.1.1 + a, q.1.2)) ∧
    trialProfileCoefficientOrbit (graphTrialSlowProfileChart rate Q) (Q ((η, 0), (a, 0)))
        (trialSmoothedWave (P ∘ Qθ) wave) θ q =
      graphTrialSmoothedProfile Q (P ∘ Qθ) wave
        ((q.1.1 • rate + η, q.2, θ), (q.1.1 + a, q.1.2)) := by
  constructor
  · unfold trialGraphCoefficientOrbit graphTrialIndependentSmoothedGraph
    rw [graphTrial_slow_graph_translate]
  · unfold trialProfileCoefficientOrbit graphTrialSmoothedProfile
    rw [graphTrial_slow_profile_translate]

/-- At the physical anchor the centered smoothed graph and wave give exactly
the two evaluations in the ball constructor. -/
theorem graphTrialBall_centered_smoothed_at_clock
    (eG : G ≃L[ℝ] E × Space) (eW : W ≃L[ℝ] (E × ℝ) × Space)
    (rate : E) (h δ a : ℝ) (y : Space)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ) :
    let H := acousticScale h δ a
    let θ := 1 / (δ * H)
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let liftedP := P ∘ graphTrialBallFastAngle eW
    trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (a • rate, (a, 0)))
        (trialSmoothedGraph base corr) ((0, y), H) =
      trialSmoothedGraph base corr H (eG.symm (a • rate, y)) ∧
    trialProfileCoefficientOrbit (graphTrialSlowProfileChart rate Q) (Q ((a • rate, 0), (a, 0)))
        (trialSmoothedWave liftedP wave) θ ((0, y), H) =
      trialSmoothedWave liftedP wave H (eW.symm ((a • rate, θ), y)) := by
  dsimp only
  constructor
  · unfold trialGraphCoefficientOrbit
    rw [graphTrialBallGraphChart_translate]
    simp only [zero_smul, zero_add]
  · unfold trialProfileCoefficientOrbit
    rw [graphTrialBallWaveChart_translate]
    simp only [zero_smul, zero_add]

end Identities


section BallIdentities

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On the closed ball, the centered unsmoothed data are the original graph
and wave polynomials along the slow orbit. The three agreement hypotheses
are the coefficient identities furnished by `GraphTrialFromBall`. -/
theorem graphTrialBall_centered_unsmoothed_eq
    (eG : G ≃L[ℝ] E × Space) (eW : W ≃L[ℝ] (E × ℝ) × Space)
    (rate η : E) (a θ H R₁ : ℝ) {z : ST} (hz : z.2 ∈ closedBall (0 : Space) R₁)
    {base : E × Space → ℝ} {corr : ℕ → E × Space → ℝ} {wave : ℕ → (E × ℝ) × Space → ℝ}
    {b : G → ℝ} {c : ℕ → G → ℝ} {V : ℕ → W → ℝ} (P : ℝ → ℝ)
    (hb : EqOn (b ∘ eG.symm) base (trialBallDomain E R₁))
    (hc : ∀ i ∈ Finset.Icc 2 199, EqOn (c i ∘ eG.symm) (corr i) (trialBallDomain E R₁))
    (hV : ∀ i ∈ Finset.Icc 2 200,
      EqOn (V i ∘ eW.symm) (wave i) (trialBallDomain (E × ℝ) R₁)) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let ξ := z.1 • rate + η
    trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0)))
        (trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient b c)) (z, H) =
      trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr) H
        (ξ, z.2) ∧
    trialProfileCoefficientOrbit (graphTrialSlowProfileChart rate Q) (Q ((η, 0), (a, 0)))
        (fun H w ↦ (P ∘ graphTrialBallFastAngle eW) w +
          trialUnsmoothedSum (Finset.Icc 2 200) id V H w) θ (z, H) =
      P θ + trialUnsmoothedSum (Finset.Icc 2 200) id wave H ((ξ, θ), z.2) := by
  dsimp only
  let ξ := z.1 • rate + η
  have hg : (ξ, z.2) ∈ trialBallDomain E R₁ := ⟨mem_univ _, hz⟩
  have hv : ((ξ, θ), z.2) ∈ trialBallDomain (E × ℝ) R₁ := ⟨mem_univ _, hz⟩
  constructor
  · unfold trialGraphCoefficientOrbit
    rw [graphTrialBallGraphChart_translate]
    unfold trialUnsmoothedSum
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hb hg
    · have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right hn, Function.comp_apply] using hc i hi hg
  · unfold trialProfileCoefficientOrbit
    simp only [graphTrialBallWaveChart_translate, Function.comp_apply]
    have hfast : graphTrialBallFastAngle eW (eW.symm ((ξ, θ), z.2)) = θ :=
      congrArg (fun r : (E × ℝ) × Space ↦ r.1.2) (eW.apply_symm_apply ((ξ, θ), z.2))
    rw [hfast]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun v : ℝ ↦ H ^ id i * v) (hV i hi hv)

end BallIdentities

section ResidualJets

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem trialUnsmoothedSum_insert_zero {Y : Type*} (s : Finset ℕ) (hs : 0 ∉ s)
    (P : Y → ℝ) (wave : ℕ → Y → ℝ) (H : ℝ) (y : Y) :
    trialUnsmoothedSum (insert 0 s) id (trialGraphCoefficient P wave) H y =
      P y + trialUnsmoothedSum s id wave H y := by
  rw [trialUnsmoothedSum, Finset.sum_insert hs]
  simp only [id_eq, pow_zero, one_mul, trialGraphCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [ite_eq_right (show l ≠ 0 from fun h ↦ hs (h ▸ hl)), id_eq]

/-- The joint and logarithmic jet premises of the centered residual
estimate follow from the global finite coefficient bounds. The joint
bounds are uniform over arbitrary affine centers. -/
theorem graphTrial_centered_residual_jet_bounds
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hfC : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ k (corr l) y‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hPB : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hvC : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ k (wave l) y‖ ≤ B) :
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
    let Z := fun H r ↦ P r + trialUnsmoothedSum (Finset.Icc 2 200) id wave H r
    (∃ C ≥ (0 : ℝ), ∀ c z H, H ∈ Icc 0 1 →
      ContDiffAt ℝ 304 (trialGraphCoefficientOrbit Lg c Χ) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (trialGraphCoefficientOrbit Lg c Χ) (z, H)‖ ≤ C) ∧
    (∃ C ≥ (0 : ℝ), ∀ c θ z H, H ∈ Icc 0 1 →
      let F := fun q : AP ↦ trialProfileCoefficientOrbit Lv c Z q.1.1 (q.1.2, q.2)
      ContDiffAt ℝ 303 F ((θ, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k F ((θ, z), H)‖ ≤ C) ∧
    (∃ C ≥ (0 : ℝ), ∀ j m, j + m ≤ 103 → ∀ H ∈ Icc (0 : ℝ) 1, ∀ y,
      ‖iteratedFDeriv ℝ m (fun r ↦ trialLogDerivative^[j] (fun t ↦ Χ t r) H) y‖ ≤ C) ∧
    (∃ C ≥ (0 : ℝ), ∀ j m, j + m ≤ 102 → ∀ H ∈ Icc (0 : ℝ) 1, ∀ y,
      ‖iteratedFDeriv ℝ m (fun r ↦ trialLogDerivative^[j] (fun t ↦ Z t r) H) y‖ ≤ C) := by
  have hGC : ∀ l ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1101 : ℕ) (trialGraphCoefficient base corr l) := by
    intro l hl
    by_cases hz : l = 0
    · simpa only [trialGraphCoefficient, ite_eq_left hz] using hbC
    · simpa only [trialGraphCoefficient, ite_eq_right hz] using
        hfC l ((Finset.mem_insert.mp hl).resolve_left hz)
  have hGB : ∀ l ∈ insert 0 (Finset.Icc 2 199), ∀ k ≤ 1101,
      ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient base corr l) y‖ ≤ B := by
    intro l hl k hk
    by_cases hz : l = 0
    · simpa only [trialGraphCoefficient, ite_eq_left hz] using hbB k hk
    · simpa only [trialGraphCoefficient, ite_eq_right hz] using
        hfB l ((Finset.mem_insert.mp hl).resolve_left hz) k hk
  have hVC : ∀ l ∈ insert 0 (Finset.Icc 2 200),
      ContDiff ℝ (1101 : ℕ) (trialGraphCoefficient P wave l) := by
    intro l hl
    by_cases hz : l = 0
    · simpa only [trialGraphCoefficient, ite_eq_left hz] using
        (hPC.of_le (by simp) : ContDiff ℝ (1101 : ℕ) P)
    · simpa only [trialGraphCoefficient, ite_eq_right hz] using
        hvC l ((Finset.mem_insert.mp hl).resolve_left hz)
  have hVB : ∀ l ∈ insert 0 (Finset.Icc 2 200), ∀ k ≤ 1101,
      ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient P wave l) y‖ ≤ B := by
    intro l hl k hk
    by_cases hz : l = 0
    · simpa only [trialGraphCoefficient, ite_eq_left hz] using hPB k
    · simpa only [trialGraphCoefficient, ite_eq_right hz] using
        hvB l ((Finset.mem_insert.mp hl).resolve_left hz) k hk
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exists_graphTrial_centered_polynomial_jet_bound _ id _ Lg 304
      (fun l hl ↦ (hGC l hl).of_le (by decide))
      (fun l hl k hk ↦ hGB l hl k (hk.trans (by decide)))
  · obtain ⟨C, hC, hJ⟩ := exists_graphTrial_centered_polynomial_jet_bound _ id _ Lv 303
      (fun l hl ↦ (hVC l hl).of_le (by decide))
      (fun l hl k hk ↦ hVB l hl k (hk.trans (by decide)))
    refine ⟨C, hC, fun c θ z H hH ↦ ?_⟩
    have hpair : ∀ q : AP, (q.1.1, q.1.2) = q.1 := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    simpa only [trialProfileCoefficientOrbit, hpair, Nat.cast_ofNat,
      trialUnsmoothedSum_insert_zero _ (by decide : 0 ∉ Finset.Icc 2 200)]
      using hJ c (θ, z) H hH
  · exact exists_trialUnsmoothedSum_log_jet_bound _ id _ 103
      (fun l hl ↦ (hGC l hl).of_le (by decide))
      (fun l hl k hk ↦ hGB l hl k (hk.trans (by decide)))
  · simpa only [trialUnsmoothedSum_insert_zero _ (by decide : 0 ∉ Finset.Icc 2 200)]
      using exists_trialUnsmoothedSum_log_jet_bound _ id _ 102
        (fun l hl ↦ (hVC l hl).of_le (by decide))
        (fun l hl k hk ↦ hVB l hl k (hk.trans (by decide)))

end ResidualJets

end NLW
