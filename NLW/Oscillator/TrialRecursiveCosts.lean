module

public import NLW.Oscillator.TrialActualLowerJets
public import NLW.Oscillator.TrialBallProjection

/-! # Derivative costs for the physical trial recursion

The backward orders pay for the physical graph and profile jets in each
lower source. The initial projection vanishes for the prescribed leading
oscillator and the zero first profile.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Profile" => ST → ℝ → ℝ

/-- The physical source order pays for the graph jet and for the
polynomial matching at every recursion degree. -/
theorem trial_lower_source_order_budget {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 200) :
    n + 2 ≤ trialWaveBallOrder n + 3 ∧
    trialWaveBallOrder n + 3 ≤ 15923 ∧
    (∀ j < n - 1, trialWaveBallOrder n + 3 ≤ trialPhaseBallOrder j) ∧
    (∀ j < n, trialWaveBallOrder n + 2 ≤ trialWaveBallOrder j) ∧
    2000 + 60 ≤ trialWaveBallOrder n ∧
    (3 ≤ n → trialPhaseBallOrder (n - 1) + 60 = trialWaveBallOrder n) := by
  obtain ⟨hmin, _, hV, hf⟩ := trial_ball_order_budget hN
  refine ⟨by omega, ?_, hf, hV, hmin, fun _ => ?_⟩
  · unfold trialWaveBallOrder
    omega
  · rw [trialPhaseBallOrder, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega

/-- The first source uses the full base reserve. The last shifted phase
solve leaves two thousand derivatives of the phase coefficient. -/
theorem trial_lower_source_endpoint_orders :
    trialWaveBallOrder 2 + 3 = 15923 ∧ trialWaveBallOrder 200 = 2060 ∧
      trialPhaseBallOrder 199 = 2000 := by
  decide

private theorem trialGraphPolynomial_zero_sum (N : ℕ) (c : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 1), (0 : ℝ) ^ j * c j) = c 0 := by
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul]
  · intro j _ hj
    rw [zero_pow hj, zero_mul]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim

private theorem trialGraphPolynomial_zero_scale_branch (α δ : ℝ) {N : ℕ}
    {u : ℕ → ST → ℝ} {z : ST}
    (hu : ∀ j ≤ N, ContDiffAt ℝ 2 (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (fun q : Point => u 0 q.1) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (fun q : Point => u 0 q.1) (z, 0) ≠ 0) :
    let ψ := trialGraphPolynomial N u
    (∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (z, H) ≠ 0 ∧
        graphTrialMassSq δ ψ (z, H) ≠ 0) ∧
    graphTrialAcoustic α δ ψ (z, 0) =
      graphTrialAcoustic α δ (fun q : Point => u 0 q.1) (z, 0) := by
  let ψ₀ := u 0
  let f : ℕ → Profile := fun j x _ => u j x
  have hf (j : ℕ) (hj : j ≤ N) : ContDiffAt ℝ 2
      (graphTrialPhaseCoefficients ψ₀ f 0 j) z := by
    cases j <;> exact hu _ hj
  have hpoly : graphTrialPhasePolynomial ψ₀ f 0 N = trialGraphPolynomial N u := by
    funext q
    apply Finset.sum_congr rfl
    intro j _
    cases j <;> rfl
  have hzero : graphTrialPhasePolynomial ψ₀ f 0 0 = fun q : Point => u 0 q.1 := by
    funext q
    simp [graphTrialPhasePolynomial, graphTrialPhaseCoefficients, ψ₀]
  have h := graphTrialPhasePolynomial_branch_of_frozen (α := α) (δ := δ)
    (f := f) (g := f) (N := 0) (M := N) (θ := 0)
    (fun j hj => hf j (Nat.le_trans hj (Nat.zero_le N))) hf
    (by rwa [hzero]) (by rwa [hzero])
  rw [hzero, hpoly] at h
  exact ⟨h.1, h.2.symm⟩

private theorem trialGraphPolynomial_zero_scale_margins (δ : ℝ) {N : ℕ}
    {u : ℕ → ST → ℝ} {z : ST}
    (hu : ∀ j ≤ N, DifferentiableAt ℝ (u j) z) :
    let ψ := trialGraphPolynomial N u
    let g := fun q : Point => u 0 q.1
    1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (z, 0) =
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) g (z, 0) ∧
    graphTrialMassSq δ ψ (z, 0) = graphTrialMassSq δ g (z, 0) := by
  intro ψ g
  have hval : ψ (z, 0) = g (z, 0) := trialGraphPolynomial_zero_sum N _
  have hψ (v : ST) : fderiv ℝ ψ (z, 0) (v, 0) = fderiv ℝ (u 0) z v := by
    have h := acousticFieldDeriv_trialClockField_polynomial 0 0 (fun _ => v) N u (z, 0) hu
    rw [trialGraphPolynomial_zero_sum] at h
    change fderiv ℝ (fun w : Point => ∑ j ∈ Finset.range (N + 1), w.2 ^ j * u j w.1)
      (z, 0) (v, 0) = fderiv ℝ (u 0) z v
    simpa only [acousticFieldDeriv, trialClockField, mul_zero, zero_mul, sub_zero] using h
  have hg (v : ST) : fderiv ℝ g (z, 0) (v, 0) = fderiv ℝ (u 0) z v := by
    have h := (hu 0 (Nat.zero_le N)).hasFDerivAt.comp (z, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))
    exact DFunLike.congr_fun h.fderiv (v, 0)
  have hd (v : ST) : fderiv ℝ ψ (z, 0) (v, 0) = fderiv ℝ g (z, 0) (v, 0) :=
    (hψ v).trans (hg v).symm
  have hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (z, 0) =
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) g (z, 0) := by
    simp only [acousticFieldDeriv, trialClockField, mul_zero, hd]
  have hv (v : ST) : graphTrialVector δ ψ v (z, 0) = graphTrialVector δ g v (z, 0) := by
    unfold graphTrialVector
    dsimp only
    rw [hval, hd, hs]
  exact ⟨hs, by simp only [graphTrialMassSq, hv]⟩

private theorem trial_lower_graph_coeff_regularity {n m : ℕ} {base : ST → ℝ}
    {f : ℕ → ST → ℝ} {z : ST} (hf₁ : f 1 = 0)
    (hb : ContDiffAt ℝ m base z)
    (hf : ∀ j, 2 ≤ j → j < n - 1 → ContDiffAt ℝ m (f j) z) :
    ∀ j, ContDiffAt ℝ m (graphTrialActualLowerGraphCoeff n base f j) z := by
  intro j
  rcases j with _ | _ | j
  · exact hb
  · simp only [graphTrialActualLowerGraphCoeff, hf₁, ite_self, Pi.zero_def]
    exact contDiffAt_const
  · by_cases h : j + 1 + 1 < n - 1
    · simpa only [graphTrialActualLowerGraphCoeff, ite_eq_left h] using hf _ (by omega) h
    · simp only [graphTrialActualLowerGraphCoeff, ite_eq_right h, Pi.zero_def]
      exact contDiffAt_const

private theorem trial_lower_wave_coeff_regularity {n m : ℕ} {P : ℝ → ℝ}
    {V : ℕ → Profile} {w : Point}
    (hV₀ : V 0 = fun _ => P) (hV₁ : V 1 = 0)
    (hP : ContDiffAt ℝ m P w.2)
    (hV : ∀ j, 2 ≤ j → j < n → ContDiffAt ℝ m (uncurry (V j)) w) :
    ∀ j < n, ContDiffAt ℝ m (uncurry (V j)) w := by
  intro j hj
  rcases j with _ | _ | j
  · rw [hV₀]
    exact hP.comp w contDiffAt_snd
  · rw [hV₁]
    exact contDiffAt_const
  · exact hV _ (by omega) hj

/-- On any compact slow patch, the physical lower sources at degrees
two through two hundred have the backward source orders. The input
regularity is that of the base graph and of the already corrected
phase and wave levels. -/
theorem exists_graphTrialActual_lowerResidual_recursive_jets
    {p : ℕ} {δ T : ℝ} {P : ℝ → ℝ} (K : Set ST) (hK : IsCompact K)
    (base : ST → ℝ)
    (hP : ContDiff ℝ ∞ P)
    (hb : ∀ z ∈ K, ContDiffAt ℝ 15923 base z)
    (hs : ∀ z ∈ K, 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (fun q : Point => base q.1) (z, 0) ≠ 0)
    (hm : ∀ z ∈ K, graphTrialMassSq δ (fun q : Point => base q.1) (z, 0) ≠ 0)
    (hbase : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point => base q.1) (y, 0) = 0) :
    ∀ n, 2 ≤ n → n ≤ 200 → ∀ (f : ℕ → ST → ℝ) (V : ℕ → Profile),
      f 1 = 0 → V 0 = (fun _ => P) → V 1 = 0 →
      (∀ j, 2 ≤ j → j < n - 1 → ∀ z ∈ K,
        ContDiffAt ℝ (trialPhaseBallOrder j) (f j) z) →
      (∀ j, 2 ≤ j → j < n → ∀ z ∈ K, ∀ θ ∈ Icc 0 T,
        ContDiffAt ℝ (trialWaveBallOrder j) (uncurry (V j)) (z, θ)) →
      let S := uncurry ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
        (fun j => TrialFormalData.liftSlow (f j)) V n)
      (∀ z ∈ K, ∀ θ ∈ Icc 0 T, ContDiffAt ℝ (trialWaveBallOrder n) S (z, θ)) ∧
      ∃ B ≥ 0, ∀ z ∈ K, ∀ θ ∈ Icc 0 T, ∀ j ≤ trialWaveBallOrder n,
        ‖iteratedFDeriv ℝ j S (z, θ)‖ ≤ B := by
  intro n hn hN f V hf₁ hV₀ hV₁ hf hV S
  let m := trialWaveBallOrder n
  let α := 2 / ((p : ℝ) - 1)
  let u := graphTrialActualLowerGraphCoeff n base f
  let ψ := trialGraphPolynomial (n - 1) u
  let g : Point → ℝ := fun q => base q.1
  obtain ⟨hmatch, hbudget, hphase, hwave, _, _⟩ := trial_lower_source_order_budget hn hN
  have hPm : ContDiff ℝ (↑(m + 2) : ℕ∞ω) P := by
    exact hP.of_le (by simp)
  have hu (z : ST) (hz : z ∈ K) (j : ℕ) :
      ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) (u j) z :=
    trial_lower_graph_coeff_regularity hf₁
      ((hb z hz).of_le (Nat.cast_le.mpr hbudget))
      (fun l hl hln => (hf l hl hln z hz).of_le (Nat.cast_le.mpr (hphase l hln))) j
  have hVm (z : ST) (hz : z ∈ K) (θ : ℝ) (hθ : θ ∈ Icc 0 T) :
      ∀ j < n, ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (uncurry (V j)) (z, θ) :=
    trial_lower_wave_coeff_regularity hV₀ hV₁ hPm.contDiffAt
      fun j hj hjn => (hV j hj hjn z hz θ hθ).of_le (Nat.cast_le.mpr (hwave j hjn))
  have hmargin (z : ST) (hz : z ∈ K) :
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (z, 0) ≠ 0 ∧
        graphTrialMassSq δ ψ (z, 0) ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := trialGraphPolynomial_zero_scale_margins (N := n - 1) (u := u) δ
      (fun j _ => (hu z hz j).differentiableAt (by simp))
    exact ⟨h₁.symm ▸ hs z hz, h₂.symm ▸ hm z hz⟩
  have hBranch (z : ST) (hz : z ∈ K) :
      ∀ᶠ y in 𝓝 z,
        (∀ᶠ H : ℝ in 𝓝 0,
          1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (y, H) ≠ 0 ∧
          graphTrialMassSq δ ψ (y, H) ≠ 0) ∧ graphTrialAcoustic α δ ψ (y, 0) = 0 := by
    have huf : ∀ᶠ y in 𝓝 z, ∀ j : Fin n, ContDiffAt ℝ 2 (u j) y := by
      apply Filter.eventually_all.mpr
      intro j
      exact ((hu z hz j).of_le (Nat.cast_le.mpr (by omega : 2 ≤ m + 3))).eventually (by simp)
    have hg : ContDiffAt ℝ 2 g (z, 0) :=
      ((hb z hz).of_le (by decide : (2 : ℕ∞ω) ≤ 15923)).comp (z, 0) contDiffAt_fst
    let F := trialClockField δ 1 (fun _ : ST => (1, 0))
    have hF : Continuous F := continuous_const.prodMk (continuous_const.mul continuous_snd)
    have hgs : ContinuousAt (fun q => 1 + acousticFieldDeriv F g q) (z, 0) :=
      continuousAt_const.add ((hg.fderiv_right_succ (n := 1)).continuousAt.clm_apply hF.continuousAt)
    have hgm : ContinuousAt (graphTrialMassSq δ g) (z, 0) :=
      (contDiffAt_graphTrialMassSq_finite (n := 1)
        (contDiffAt_graphTrialVector_finite hg (hs z hz))).continuousAt
    have hc : ContinuousAt (fun y : ST => (y, (0 : ℝ))) z :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [huf, hc.eventually (hgs.eventually_ne (hs z hz)),
      hc.eventually (hgm.eventually_ne (hm z hz)), hbase z hz] with y hy hy₁ hy₂ hy₃
    obtain ⟨hnear, heq⟩ := trialGraphPolynomial_zero_scale_branch (N := n - 1) α δ
      (fun j hj => hy ⟨j, by omega⟩) hy₁ hy₂
    exact ⟨hnear, heq.trans hy₃⟩
  refine ⟨?_, exists_graphTrialActual_lowerResidual_bound hn hmatch hK base f V
    (fun z hz j _ => hu z hz j) hVm hmargin (fun z hz => (hBranch z hz).mono fun _ h => h.2)⟩
  intro z hz θ hθ
  have huf : ∀ᶠ y in 𝓝 z, ∀ j : Fin n, ContDiffAt ℝ (↑(n + 2) : ℕ∞ω) (u j) y := by
    apply Filter.eventually_all.mpr
    intro j
    have hfin : (↑(n + 2) : ℕ∞ω) ≠ ∞ :=
      fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)
    exact ((hu z hz j).of_le (Nat.cast_le.mpr hmatch)).eventually hfin
  have hVf : ∀ᶠ y in 𝓝 (z, θ), ∀ j : Fin n, ContDiffAt ℝ 2 (uncurry (V j)) y := by
    apply Filter.eventually_all.mpr
    intro j
    exact ((hVm z hz θ hθ j j.isLt).of_le (Nat.cast_le.mpr (by omega : 2 ≤ m + 2))).eventually
      (by simp)
  have heq : graphTrialPhysicalLowerTerms p n (n - 1) δ u V =ᶠ[𝓝 (z, θ)] S := by
    filter_upwards [continuous_fst.continuousAt.eventually huf, hVf,
      continuous_fst.continuousAt.eventually (hBranch z hz)] with y huY hVY hY
    exact graphTrialPhysicalLowerTerms_eq_actualLowerResidual hn δ base f V y.1 y.2
      (fun j hj => huY ⟨j, by omega⟩) (fun j hj => hVY ⟨j, hj⟩) hY.1 hY.2
  exact (contDiffAt_graphTrialPhysicalLowerTerms (fun j _ => hu z hz j)
    (hVm z hz θ hθ) (hmargin z hz).1 (hmargin z hz).2).congr_of_eventuallyEq heq.symm

/-- The degree-two physical forcing has zero neutral projection, so the
first phase correction can be chosen identically zero. -/
theorem graphTrialActual_lowerResidual_two_projection_eq_zero
    {p : ℕ} {δ T : ℝ} {P v : ℝ → ℝ} (base : ST → ℝ)
    (f : ℕ → ST → ℝ) (V : ℕ → Profile)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : Continuous v) (hPT : Periodic P T)
    (hV₀ : V 0 = fun _ => P) (hV₁ : V 1 = 0) (z : ST) :
    oscillatorTrialCoefficient v
      ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
        (fun j => TrialFormalData.liftSlow (f j)) V 2 z) T = 0 := by
  rw [show (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
      (fun j => TrialFormalData.liftSlow (f j)) V 2 z =
        fun θ => (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ
          (fun q : Point => base q.1)).zeroth (z, 0) * P θ from
    funext (graphTrialActualFormalData_lowerResidualCoeff_two p δ base f V P v hP hV₀ hV₁ z)]
  exact oscillator_trial_coefficient_mul_profile_eq_zero hP hv hPT _

section Ball

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [ProperSpace Y]

/-- A closed-ball forcing at a recursion degree gives globally regular
representatives of the projection and the normalized Hill corrector.
On the entire closed ball they are the canonical scalar projection and
canonical profile of the given fibers. The representatives retain the
source order and the two extra angle derivatives of the Hill inverse. -/
theorem exists_trialBall_recursive_correction
    {periods : Set A} {p n : ℕ} {T R : ℝ} {P v : ℝ → ℝ}
    (hR : 0 < R) (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Periodic P T) (hT : 0 < T) :
    ∃ C ≥ (0 : ℝ), ∀ {F : (A × ℝ) × Y → ℝ} {B : ℝ}, 0 ≤ B →
      ContDiffOn ℝ (trialWaveBallOrder n) F (trialBallDomain (A × ℝ) R) →
      (∀ j ≤ trialWaveBallOrder n, ∀ z ∈ trialBallDomain (A × ℝ) R,
        ‖iteratedFDerivWithin ℝ j F (trialBallDomain (A × ℝ) R) z‖ ≤ B) →
      (∀ a ∈ periods, ∀ y ∈ Metric.closedBall (0 : Y) R, ∀ t,
        Periodic (fun b => F ((b, t), y)) a) →
      (∀ a, ∀ y ∈ Metric.closedBall (0 : Y) R, Periodic (fun t => F ((a, t), y)) T) →
      let ps := (fun a : A => (a, (0 : Y))) '' periods
      let S := fun (x : A × Y) t => F ((x.1, t), x.2)
      ∃ (b : A × Y → ℝ) (W : (A × Y) → ℝ → ℝ),
        TrialSlowJets ps (trialWaveBallOrder n) b (C * B) ∧
        TrialCorrectorJets ps T v (trialWaveBallOrder n) W (C * B) ∧
        ∀ x ∈ trialBallDomain A R,
          b x = oscillatorTrialCoefficient v (S x) T ∧
          W x = oscillatorTrialProfile p P v (S x) T ∧
          ∀ t, deriv (deriv (W x)) t + (p : ℝ) * P t ^ (p - 1) * W x t +
            b x * v t + S x t = 0 := by
  let ps := (fun a : A => (a, (0 : Y))) '' periods
  obtain ⟨K, hK, hext⟩ := exists_trialBall_forcing_extension
    (Y := Y) (periods := periods) (T := T) (trialWaveBallOrder n) hR
  obtain ⟨D, hD, hsolve⟩ := exists_oscillator_trial_correction_jets
    (periods := ps) (trialWaveBallOrder n) hp hodd hP hv h₀ hPT hT
  refine ⟨D * K, mul_nonneg hD hK, ?_⟩
  intro F B hB hF hjet hslow hangle
  obtain ⟨S', hS', hagree⟩ := hext hB hF hjet hslow hangle
  obtain ⟨hb, hW, heq⟩ := hsolve (mul_nonneg hK hB) hS'.to_mixedJets
  rw [mul_assoc]
  refine ⟨_, _, hb, hW, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact congrArg (fun s => oscillatorTrialCoefficient v s T) (hagree x hx)
  · exact congrArg (fun s => oscillatorTrialProfile p P v s T) (hagree x hx)
  · intro t
    simpa only [hagree x hx] using heq x t

end Ball

end NLW
