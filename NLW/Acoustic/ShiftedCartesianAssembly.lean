module

public import NLW.Acoustic.GraphTrialBallRecursion

/-! # Globalizing the shifted phase solve on the closed ball

This module carries out the final, chart-independent part of the assembly in the proof of Theorem
3(i) (Section 6.5): once the shifted equation `ℬ'_{δ,γ}(ψ_δ) f = F` has been solved on a spatial
ball slightly larger than the trial ball, by a solution which is periodic in the two angles, the
solution is turned into a global coefficient with uniform jet bounds through the phase order
`trialPhaseBallOrder (n - 1) = trialWaveBallOrder n - 60`, still solving the equation on the closed
trial ball. The jet bounds come from compactness of one period cell and periodicity; the
globalization uses the finite radial reflection of the project, and the equation is transferred by
locality of the shifted phase linearization.

We also record the translation equivariance of the shifted equation in the
angles, which is the input for the periodicity of solutions by uniqueness.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The derivative budget of the shifted inverse: the phase order at degree
`n - 1` is the wave order at degree `n` minus sixty. -/
theorem trialPhaseBallOrder_pred_add_sixty {n : ℕ} (hn : 1 ≤ n) :
    trialPhaseBallOrder (n - 1) + 60 = trialWaveBallOrder n := by
  unfold trialPhaseBallOrder trialWaveBallOrder
  omega

/-- The degree field only depends on the germ of the coefficient. -/
theorem trialDegreeField_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ r : ℝ) (v : E → E) (m : ℕ) {u w : E → ℝ} {z : E} (h : u =ᶠ[𝓝 z] w) :
    trialDegreeField δ r v m u =ᶠ[𝓝 z] trialDegreeField δ r v m w := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [trialDegreeField, acousticFieldDeriv, hy.fderiv_eq, hy.self_of_nhds]

/-- The shifted two-jet only depends on the germ of the coefficient. -/
theorem trialDegreeJet_congr_of_eventuallyEq {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (δ : ℝ) (r : ι → ℝ) (v : ι → E → E) (m : ℕ) {u w : E → ℝ} {z : E}
    (h : u =ᶠ[𝓝 z] w) :
    trialDegreeJet δ r v m u z = trialDegreeJet δ r v m w z := by
  unfold trialDegreeJet
  refine Prod.ext h.self_of_nhds (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · exact (trialDegreeField_eventuallyEq δ (r i) (v i) m h).self_of_nhds
  · exact (trialDegreeField_eventuallyEq δ (r i) (v i) m
      (trialDegreeField_eventuallyEq δ (r j) (v j) m h)).self_of_nhds

/-- The shifted phase linearization is local in the variation. -/
theorem graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq (α δ γ : ℝ)
    (ψ₀ : ST → ℝ) {u w : ST → ℝ} {z : ST} (h : u =ᶠ[𝓝 z] w) :
    graphTrialShiftedPhaseLinearization α δ γ ψ₀ u z =
      graphTrialShiftedPhaseLinearization α δ γ ψ₀ w z := by
  unfold graphTrialShiftedPhaseLinearization
  rw [trialDegreeJet_congr_of_eventuallyEq _ _ _ _ h]

/-- Slices of coefficients agreeing on an open spatial ball have the same
germ at time zero above every point of that ball. -/
theorem graphTrialBallSlowSlice_eventuallyEq {rate η : Angles} {f g : Slow → ℝ} {r : ℝ}
    {y : Space} (hfg : EqOn f g (univ ×ˢ ball (0 : Space) r)) (hy : y ∈ ball (0 : Space) r) :
    graphTrialBallSlowSlice rate η f =ᶠ[𝓝 ((0 : ℝ), y)] graphTrialBallSlowSlice rate η g := by
  have hopen : IsOpen ((Prod.snd : ST → Space) ⁻¹' ball 0 r) :=
    isOpen_ball.preimage continuous_snd
  filter_upwards [hopen.mem_nhds (show ((0 : ℝ), y) ∈ _ from hy)] with q hq
  exact hfg ⟨mem_univ _, hq⟩

private theorem periodic_iteratedFDeriv_slow {f : Slow → ℝ} {p : Slow} (hp : Periodic f p)
    (j : ℕ) : Periodic (iteratedFDeriv ℝ j f) p := by
  intro x
  rw [← iteratedFDeriv_comp_add_right]
  exact congrFun (congrArg (iteratedFDeriv ℝ j) (funext hp)) x

/-- Uniform jet bounds for a doubly periodic coefficient which is `C^m` on
the angles times an open spatial set, over the angles times a compact subset:
the bound is taken on one compact period cell. -/
theorem exists_iteratedFDeriv_bound_of_periodic {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {m : ℕ} {V S : Set Space} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    {u : Slow → ℝ} (hu : ContDiffOn ℝ m u (univ ×ˢ V))
    (hp₁ : Periodic u ((L₁, 0), 0)) (hp₂ : Periodic u ((0, L₂), 0)) :
    ∃ B ≥ 0, ∀ j ≤ m, ∀ x ∈ (univ : Set Angles) ×ˢ S, ‖iteratedFDeriv ℝ j u x‖ ≤ B := by
  let U : Set Slow := univ ×ˢ V
  let K : Set Slow := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ S
  have hU : IsOpen U := isOpen_univ.prod hV
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod hS
  have hKU : K ⊆ U := fun _ hz ↦ ⟨mem_univ _, hSV hz.2⟩
  have hwj (j : Fin (m + 1)) : ∃ W ≥ 0, ∀ z ∈ K, ‖iteratedFDeriv ℝ j.val u z‖ ≤ W := by
    have hc : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ j.val u z‖) K := by
      intro z hz
      exact ((hu.contDiffAt (hU.mem_nhds (hKU hz))).continuousAt_iteratedFDeriv
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))).norm.continuousWithinAt
    obtain ⟨W, hW⟩ := (hK.image_of_continuousOn hc).bddAbove
    exact ⟨max W 0, le_max_right _ _, fun z hz ↦ (hW ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  choose W hW hb using hwj
  refine ⟨∑ j, W j, Finset.sum_nonneg fun j _ ↦ hW j, ?_⟩
  intro j hj z hz
  have reduce (L t : ℝ) (hL : 0 < L) : t - ⌊t / L⌋ * L ∈ Icc 0 L := by
    have ha := (le_div_iff₀ hL).mp (Int.floor_le (t / L))
    have hb' := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L))
    constructor <;> linarith only [ha, hb']
  let a := ⌊z.1.1 / L₁⌋
  let b := ⌊z.1.2 / L₂⌋
  let y : Slow := ((z.1.1 - a * L₁, z.1.2 - b * L₂), z.2)
  have hy : y ∈ K := ⟨⟨reduce L₁ z.1.1 h₁, reduce L₂ z.1.2 h₂⟩, hz.2⟩
  have he : y = z - a • ((L₁, 0), 0) - b • ((0, L₂), 0) := by
    rcases z with ⟨⟨s, t⟩, x⟩
    simp [y, Prod.sub_def, zsmul_eq_mul]
  rw [← (periodic_iteratedFDeriv_slow hp₁ j).sub_zsmul_eq (x := z) a,
    ← (periodic_iteratedFDeriv_slow hp₂ j).sub_zsmul_eq (x := z - a • ((L₁, 0), 0)) b, ← he]
  exact (hb ⟨j, by omega⟩ y hy).trans
    (Finset.single_le_sum (fun i _ ↦ hW i) (Finset.mem_univ _))

/-- **Globalization of the shifted solve** (Section 6.5, proof of Theorem 3(i)). A doubly periodic
solution of the shifted phase equation on the closed trial ball, of class `C^m` on the angles times
a strictly larger open ball, is replaced by a global coefficient with uniform jets through order
`m`, periodic in both angles, equal to it on the closed trial ball and solving the same equation
there. -/
theorem exists_trialSlowJets_shifted_solution_of_open_ball
    {L₁ L₂ R R' α δ γ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hR : 0 < R) (hRR : R < R')
    {m : ℕ} (rate : Angles) (ψ : Angles → ST → ℝ) (b u : Slow → ℝ)
    (hu : ContDiffOn ℝ m u (univ ×ˢ ball (0 : Space) R'))
    (hp₁ : Periodic u ((L₁, 0), 0)) (hp₂ : Periodic u ((0, L₂), 0))
    (heq : ∀ η y, y ∈ closedBall (0 : Space) R →
      graphTrialShiftedPhaseLinearization α δ γ (ψ η)
        (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) :
    ∃ (v : Slow → ℝ) (K : ℝ), 0 ≤ K ∧
      TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' {(L₁, 0), (0, L₂)}) m v K ∧
      EqOn v u (trialBallDomain Angles R) ∧
      ∀ η y, y ∈ closedBall (0 : Space) R →
        graphTrialShiftedPhaseLinearization α δ γ (ψ η)
          (graphTrialBallSlowSlice rate η v) (0, y) = b (η, y) := by
  obtain ⟨R₁, hR₁0, hRR₁, hR₁R'⟩ : ∃ R₁, 0 < R₁ ∧ R < R₁ ∧ R₁ < R' :=
    ⟨(R + R') / 2, by linarith, by linarith, by linarith⟩
  have hsub : trialBallDomain Angles R₁ ⊆ univ ×ˢ ball (0 : Space) R' :=
    fun x hx ↦ ⟨mem_univ _, closedBall_subset_ball hR₁R' hx.2⟩
  obtain ⟨B, hB, hbd⟩ := exists_iteratedFDeriv_bound_of_periodic h₁ h₂ (m := m) isOpen_ball
    (isCompact_closedBall (0 : Space) R₁) (closedBall_subset_ball hR₁R') hu hp₁ hp₂
  have hU : IsOpen ((univ : Set Angles) ×ˢ ball (0 : Space) R') :=
    isOpen_univ.prod isOpen_ball
  have huniq : UniqueDiffOn ℝ (trialBallDomain Angles (Y := Space) R₁) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Space) R₁)
      ((nonempty_ball.mpr hR₁0).mono ball_subset_interior_closedBall))
  have hjet : ∀ j ≤ m, ∀ x ∈ trialBallDomain Angles R₁,
      ‖iteratedFDerivWithin ℝ j u (trialBallDomain Angles R₁) x‖ ≤ B := by
    intro j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq
      ((hu.contDiffAt (hU.mem_nhds (hsub hx))).of_le (Nat.cast_le.mpr hj)) hx]
    exact hbd j hj x hx
  have hper : ∀ a ∈ ({(L₁, 0), (0, L₂)} : Set Angles), ∀ y ∈ closedBall (0 : Space) R₁,
      Periodic (fun c ↦ u (c, y)) a := by
    intro a ha y _ c
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · simpa only [Prod.mk_add_mk, add_zero] using hp₁ (c, y)
    · simpa only [Prod.mk_add_mk, add_zero] using hp₂ (c, y)
  obtain ⟨hEq, K, hK, hv⟩ :=
    exists_trialSlowJets_trialBallCoefficientExtension hR₁0 hB (hu.mono hsub) hjet hper
  refine ⟨_, K, hK, hv, fun x hx ↦ hEq ⟨mem_univ _, closedBall_subset_closedBall hRR₁.le hx.2⟩,
    fun η y hy ↦ ?_⟩
  rw [← heq η y hy]
  apply graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq
  exact graphTrialBallSlowSlice_eventuallyEq
    (fun x hx ↦ hEq ⟨mem_univ _, ball_subset_closedBall hx.2⟩)
    (closedBall_subset_ball hRR₁ hy)

/-- The shifted solves required by
`exists_forward_blowup_of_periodic_graph_base_realized`, in exactly its form,
follow from doubly periodic solves which are `C^{trialPhaseBallOrder (n-1)}`
on the angles times some open ball strictly containing the closed trial ball. -/
theorem graph_join_shifted_solves_of_open_ball
    {p : ℕ} {L₁ L₂ R δ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hR : 0 < R)
    (rate : Angles) (base : Slow → ℝ)
    (hloc : ∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
        (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (R' : ℝ), R < R' ∧
        ContDiffOn ℝ (trialPhaseBallOrder (n - 1)) u (univ ×ˢ ball (0 : Space) R') ∧
        Periodic u ((L₁, 0), 0) ∧ Periodic u ((0, L₂), 0) ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (graphTrialBallSlowSlice rate η base)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) :
    ∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
        (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧
        TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
          (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (graphTrialBallSlowSlice rate η base)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y) := by
  intro n hn hN b B hB hb
  obtain ⟨u, R', hRR, hu, hp₁, hp₂, heq⟩ := hloc n hn hN b B hB hb
  obtain ⟨v, K, hK, hv, -, hveq⟩ :=
    exists_trialSlowJets_shifted_solution_of_open_ball h₁ h₂ hR hRR rate
      (fun η ↦ graphTrialBallSlowSlice rate η base) b u hu hp₁ hp₂ heq
  exact ⟨v, K, hK, hv, hveq⟩

/-- Translating a coefficient by an angle translates its slices. -/
theorem graphTrialBallSlowSlice_add_period (rate η a : Angles) (f : Slow → ℝ) :
    graphTrialBallSlowSlice rate η (fun x ↦ f (x + (a, 0))) =
      graphTrialBallSlowSlice rate (η + a) f := by
  funext q
  simp only [graphTrialBallSlowSlice, Prod.mk_add_mk, add_zero, add_assoc]

/-- Translation equivariance of the shifted equation: for a base and a
source periodic under an angle translation, the translate of a solution is a
solution. Together with a uniqueness principle this gives the periodicity of
the solution. -/
theorem shifted_phase_solution_translate {α δ γ R : ℝ} (rate a : Angles)
    {base b u : Slow → ℝ} (hbase : Periodic base (a, 0)) (hb : Periodic b (a, 0))
    (heq : ∀ η y, y ∈ closedBall (0 : Space) R →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) :
    ∀ η y, y ∈ closedBall (0 : Space) R →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (fun x ↦ u (x + (a, 0)))) (0, y) = b (η, y) := by
  intro η y hy
  have hbase' : graphTrialBallSlowSlice rate η base =
      graphTrialBallSlowSlice rate (η + a) base := by
    rw [← graphTrialBallSlowSlice_add_period]
    exact congrArg _ (funext fun x ↦ (hbase x).symm)
  rw [graphTrialBallSlowSlice_add_period, hbase', heq (η + a) y hy]
  simpa only [Prod.mk_add_mk, add_zero] using hb (η, y)

end NLW
