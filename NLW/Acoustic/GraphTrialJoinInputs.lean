module

public import NLW.Acoustic.GraphTrialNormalizedRecursion
public import NLW.Acoustic.GraphTrialIndependentMargins
public import NLW.Acoustic.GraphTrialResidualGrowth

import NLW.Oscillator.Normalized
import NLW.Oscillator.Rescale
import NLW.Oscillator.Symmetry
import Mathlib.Tactic.FieldSimp

/-! # Common ball trial for graph joining

The reflected coefficient families and the normalized leading oscillator are
fixed before choosing the starting scale. The same ball charts give the
independent and clock-evaluated graph and profile.
-/

public section

namespace NLW

open Filter Function Metric Set MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- Positive zero-velocity initial data and the least positive period determine
both components of the power oscillator. -/
theorem oscillator_eq_of_isLeast_positive_period {p : ℕ} (hp : 1 < p)
    {P v Q w : ℝ → ℝ} {T : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hQ : ∀ t, HasDerivAt Q (w t) t) (hw : ∀ t, HasDerivAt w (-(Q t ^ p)) t)
    (hP₀ : 0 < P 0) (hQ₀ : 0 < Q 0) (hv₀ : v 0 = 0) (hw₀ : w 0 = 0)
    (hPT : IsLeast {r : ℝ | 0 < r ∧ Periodic P r} T)
    (hQT : IsLeast {r : ℝ | 0 < r ∧ Periodic Q r} T) :
    P = Q ∧ v = w := by
  let a : ℝ := ((p : ℝ) - 1) / 2
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have ha : 0 < a := half_pos (sub_pos.mpr hp')
  let c : ℝ := (Q 0 / P 0) ^ a
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hQ₀ hP₀) _
  have hpow : c ^ (2 / ((p : ℝ) - 1)) = Q 0 / P 0 := by
    rw [← Real.rpow_mul (div_pos hQ₀ hP₀).le]
    have he : a * (2 / ((p : ℝ) - 1)) = 1 := by
      dsimp only [a]
      field_simp [sub_ne_zero.mpr hp'.ne']
    rw [he, Real.rpow_one]
  obtain ⟨hPc, hvc⟩ := oscillator_rescale_system hp hc hP hv
  have hmatch := oscillator_unique hPc hvc hQ hw (t₀ := 0)
    (by rw [oscillatorRescale, mul_zero, hpow, div_mul_cancel₀ _ hP₀.ne'])
    (by simp only [oscillatorRescaleVelocity, mul_zero, hv₀, hw₀])
  have hleast := isLeast_positive_period_dilation
    (Real.rpow_pos_of_pos hc (2 / ((p : ℝ) - 1))).ne' hc hPT
  change IsLeast {r : ℝ | 0 < r ∧ Periodic (oscillatorRescale p c P) r} (T / c) at hleast
  rw [hmatch.1] at hleast
  have hTc : T / c = T := hleast.unique hQT
  have hc₁ : c = 1 := by
    have he := (div_eq_iff hc.ne').mp hTc
    apply mul_left_cancel₀ (ne_of_gt hPT.1.1)
    rw [mul_one, ← he]
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
  · simpa only [hc₁, oscillatorRescale, Real.one_rpow, one_mul] using congrFun hmatch.1 t
  · simpa only [hc₁, oscillatorRescaleVelocity, Real.one_rpow, one_mul] using congrFun hmatch.2 t

section CommonTrial

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

omit [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)] in
private theorem graph_coefficient_data
    {base : G → ℝ} {corr : ℕ → G → ℝ} {k l : ℕ} (hl : l ≤ k)
    (hb : ContDiff ℝ k base)
    (hbB : ∀ j ≤ k, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j base y‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ l (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ j ≤ l, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (corr i) y‖ ≤ B) :
    (∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ l (trialGraphCoefficient base corr i)) ∧
    (∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ j ≤ l, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (trialGraphCoefficient base corr i) y‖ ≤ B) := by
  have h (i : ℕ) (hi : i ∈ Finset.Icc 2 199) : i ≠ 0 := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [trialGraphCoefficient, ite_true] using hb.of_le (Nat.cast_le.mpr hl)
    · simpa only [trialGraphCoefficient, ite_eq_right (h i hi)] using hc i hi
  · intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [trialGraphCoefficient, ite_true] using hbB j (hj.trans hl)
    · simpa only [trialGraphCoefficient, ite_eq_right (h i hi)] using hcB i hi j hj

/-- On a fixed nonnegative tail, sufficiently small starting scales realize
the same smoothed coefficients and leading profile as regular graph trials. -/
theorem exists_uniform_regular_graph_trial_of_smoothed_coefficients
    (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    {δ t₀ R ε w M τ C : ℝ}
    (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (hR : 1 < R) (hε : 0 < ε) (hw : 0 < w)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ j ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j base y‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ j ≤ 300, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (corr i) y‖ ≤ B)
    (hbase : ∀ (η : E) z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R →
      (let v := gradient (fun y ↦ base (L (η, (z.1, y)))) z.2
       ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - z.1) • rate, q))) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - z.1) • rate, q))) z ≤ M)
    (hP : ContDiff ℝ ∞ P) (hangle : ∀ q, P (Q q) = P₀ q.1.2)
    (hτ : 0 < τ) (hperiod : Periodic P₀ τ) (hP₀ : 0 < P₀ 0)
    (hC : 0 ≤ C) (hPB : ∀ θ, |P₀ θ| ≤ C)
    (hV : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hVB : ∀ i ∈ Finset.Icc 2 200, ∀ j ≤ 200, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (wave i) y‖ ≤ B) :
    ∃ h₀ > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ graph : RegularGraphTrial h δ t₀,
      graph.r = R ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧ graph.wMax = max w M + 1 ∧
      graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((z.1 • rate, acousticScale h δ z.1), z)) ∧
      graph.V = graphTrialSmoothedProfile Q P wave ∘ graphTrialClock rate h δ ∧
      graph.P = P₀ ∧ graph.τ = τ := by
  obtain ⟨D, hD, hpert⟩ :=
    exists_graph_trial_evaluated_first_perturbation rate L δ hb hbB hc hcB
  let b := min 1 (min (1 / D) (min (w / (2 * D)) (ε / (2 * D * (1 + R)))))
  have hRp : 0 < R := zero_lt_one.trans hR
  have hb₀ : 0 < b := lt_min zero_lt_one
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hbD : D * b ≤ 1 := by
    have h : b ≤ 1 / D := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [mul_comm D b] using (le_div_iff₀ hD).mp h
  have hbw : D * b ≤ w / 2 := by
    have h : b ≤ w / (2 * D) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp h
    linarith only [hm, show b * (2 * D) = 2 * (D * b) by ring]
  have hbε : D * b * (1 + R) ≤ ε / 2 := by
    have h : b ≤ ε / (2 * D * (1 + R)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * D * (1 + R))).mp h
    linarith only [hm, show b * (2 * D * (1 + R)) = 2 * (D * b * (1 + R)) by ring]
  refine ⟨b, hb₀, fun h hh₀ ↦ ?_⟩
  have hh : 0 < h := hh₀.1
  have hHb (a : ℝ) (ha : t₀ < a) : sourceScheduleScale h δ a ≤ b := by
    have hn : -δ * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
      (ht₀.trans ha.le)
    change h * Real.exp (-δ * a) ≤ b
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr hn)).trans hh₀.2.le
  have hH (a : ℝ) (ha : t₀ < a) : sourceScheduleScale h δ a ≤ 1 := (hHb a ha).trans hb₁
  have hDH (a : ℝ) (ha : t₀ < a) : D * sourceScheduleScale h δ a ^ 2 ≤ D * b := by
    have hpos : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
    apply mul_le_mul_of_nonneg_left _ hD.le
    calc
      _ ≤ sourceScheduleScale h δ a := by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hH a ha) hpos.le
      _ ≤ b := hHb a ha
  let ψ := fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
    ((z.1 • rate, acousticScale h δ z.1), z)
  let V := graphTrialSmoothedProfile Q P wave ∘ graphTrialClock rate h δ
  let ref := fun z : ST ↦ base (L (z.1 • rate, z))
  have href₁ : ContDiff ℝ 1 ref :=
    (hb.of_le (by norm_num : (1 : ℕ∞ω) ≤ 1101)).comp
      (L.comp (graphTrialSlowArgument rate)).contDiff
  obtain ⟨hc', hcB'⟩ := graph_coefficient_data (by decide : 300 ≤ 1101) hb hbB hc hcB
  obtain ⟨hψ, hlo⟩ := graph_trial_evaluated_joint_bounds rate hh hH L 300 hc' hcB'
  obtain ⟨B, _, hB⟩ := hlo 0
  obtain ⟨_, he, _⟩ := graph_trial_evaluated_profile_jets rate hh hH Q hangle hC hPB hV hVB
    (R := R)
  obtain ⟨CV, _, hCV⟩ := exists_graph_trial_axis_error_of_quotient_jets hh hδ.ne' hRp
    (by decide : (0 : WithTop ℕ) ≤ 100) he
  have hVs : ContDiff ℝ ∞ V :=
    contDiff_graph_trial_evaluated_profile rate hh Q (wave := wave) hP
      (fun i hi ↦ (hV i hi).continuous)
  have hmargins (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) R) :
      (let u := gradient (fun y ↦ ψ (z.1, y)) z.2
       ‖u‖ + ε / 2 ≤ 1 - ⟪u, z.2⟫) ∧
      w / 2 ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ max w M + 1 := by
    have ha : t₀ < z.1 := hz.1
    have hzR : ‖z.2‖ ≤ R := (mem_ball_zero_iff.mp hz.2).le
    have hbasez := hbase (z.1 • rate) z ⟨ha, hz.2⟩
    have horbit : (fun q : ST ↦ base (L ((z.1 • rate) + (q.1 - z.1) • rate, q))) = ref := by
      funext q
      rw [← add_smul, show z.1 + (q.1 - z.1) = q.1 by ring]
    rw [horbit] at hbasez
    have hp := (hpert h hh z (hH z.1 ha)).2
    have hsmall := (mul_le_mul_of_nonneg_right (hDH z.1 ha) (by positivity : 0 ≤ 1 + R)).trans hbε
    obtain ⟨hg, hs⟩ := graph_signed_gap_and_slope_of_first_perturbation
      (hψ.differentiable (by simp) z) (href₁.differentiable (by simp) z)
      hzR hbasez.1 hp hsmall
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
    exact ⟨hg,
      by linarith only [hs₁, (hDH z.1 ha).trans hbw, hbasez.2.1],
      by linarith only [hs₂, (hDH z.1 ha).trans hbD, hbasez.2.2, le_max_right w M]⟩
  let graph : RegularGraphTrial h δ t₀ :=
    { r := R
      ψ := ψ
      V := V
      B := B
      ε := ε / 2
      wMin := w / 2
      wMax := max w M + 1
      τ := τ
      CV := CV
      P := P₀
      radius_gt_one := hR
      phase_smooth := hψ.contDiffOn
      trial_smooth := hVs.contDiffOn
      phase_bound := fun z hz ↦ by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.zero_sub, pow_zero, mul_one] using
          hB z.1 hz.1 z.2
      gap_pos := by positivity
      min_slope_pos := by positivity
      max_slope_pos := by linarith only [hw, le_max_left w M]
      spacelike_gap := fun z hz ↦ (hmargins z hz).1
      slope_bounds := fun z hz ↦ (hmargins z hz).2
      period_pos := hτ
      periodic := hperiod
      leading_pos := hP₀
      trial_error := hCV }
  exact ⟨graph, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CommonTrial

section BallTrial

variable {G W : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- Construct the ball coefficients once and realize them on a fixed tail
for every sufficiently small starting scale. The exact polynomial
cancellations and independent slope, mass and radicand bounds use those
same reflected coefficients. -/
theorem exists_common_graph_trial_join_inputs
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : W ≃L[ℝ] Wave)
    {L₁ L₂ δ a₀ r R ε w M : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hδ : 0 < δ)
    (hr : 1 < r) (hrR : r < R) (hε : 0 < ε) (hw : 0 < w)
    (base : Slow → ℝ)
    (hb : ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M) :
    let periods : Set Angles := {(L₁, 0), (0, L₂)}
    let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
    let baseAt := fun η ↦ graphTrialBallSlowSlice rate η base
    (∀ η ∈ periods, Periodic base (η, 0)) →
    (∀ η y, y ∈ closedBall (0 : Space) R →
      0 < graphTrialSlope δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      0 < graphTrialMassSq δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) = 0) →
    (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ps (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (baseAt η)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) →
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ θ, HasDerivAt P (v θ) θ) ∧ (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Function.Even P ∧ Antiperiodic P Real.pi ∧
      IsLeast {τ : ℝ | 0 < τ ∧ Periodic P τ} (2 * Real.pi) ∧
      ∃ (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ),
        corr 1 = 0 ∧ wave 0 = (fun x ↦ P x.1.2) ∧ wave 1 = 0 ∧
        let Bext := trialBallCoefficientExtension eG 2060 R base
        let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
        let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
        let L := graphTrialBallGraphChart eG
        let Q := graphTrialBallWaveChart eW
        let Pwave := P ∘ graphTrialBallFastAngle eW
        let Lg := L.comp (graphTrialSlowArgument rate)
        let Lv := graphTrialCenteredProfileArgument rate Q
        let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
        let profile := graphTrialSmoothedProfile Q Pwave Uext
        EqOn (Bext ∘ eG.symm) base (trialBallDomain Angles R) ∧
        (∀ i ∈ Finset.Icc 2 199, EqOn (Fext i ∘ eG.symm) (corr i) (trialBallDomain Angles R)) ∧
        (∀ i ∈ Finset.Icc 2 200, EqOn (Uext i ∘ eW.symm) (wave i) (trialBallDomain (Angles × ℝ) R)) ∧
        (∀ η ∈ periods, ∀ H > 0, Periodic (trialSmoothedGraph Bext Fext H) (eG.symm (η, 0))) ∧
        (∀ η ∈ insert (0, 2 * Real.pi) ((fun a : Angles ↦ (a, (0 : ℝ))) '' periods),
          ∀ H > 0, Periodic (trialSmoothedWave Pwave Uext H) (eW.symm (η, 0))) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199),
          ContDiff ℝ (1101 : ℕ) (trialGraphCoefficient Bext Fext i)) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ k ≤ 1101, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (trialGraphCoefficient Bext Fext i) y‖ ≤ C) ∧
        (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (Uext i)) ∧
        (∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (Uext i) y‖ ≤ C) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199),
          ContDiff ℝ (103 : ℕ) (trialGraphCoefficient Bext Fext i)) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ k ≤ 103, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (trialGraphCoefficient Bext Fext i) y‖ ≤ C) ∧
        (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (Uext i)) ∧
        (∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (Uext i) y‖ ≤ C) ∧
        ContDiff ℝ ∞ Pwave ∧
        (∀ k : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ k Pwave y‖ ≤ C) ∧
        (∀ q, Pwave (Q q) = P q.1.2) ∧
        (∀ q : (Angles × ℝ × ℝ) × ST, 0 < q.1.2.1 → ContDiffAt ℝ ∞ profile q) ∧
        ∃ t₀ h₀ b μ : ℝ, a₀ ≤ t₀ ∧ 0 ≤ t₀ ∧ 0 < h₀ ∧ 0 < b ∧ b ≤ 1 ∧ 0 < μ ∧
          let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) r
          let g η a := trialGraphCoefficientOrbit Lg (L (η, (a, 0)))
            (trialGraphOrbitPolynomial Bext Fext)
          let gs η a := trialGraphCoefficientOrbit Lg (L (η, (a, 0)))
            (trialSmoothedGraph Bext Fext)
          IsOpen s ∧ (∀ x ∈ ball (0 : Space) r, (0, x) ∈ s) ∧
          (∃ C ≥ (0 : ℝ), ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ C) ∧
          (∀ η a z, z ∈ s → ∀ H ∈ Icc 0 b,
            w / 2 ≤ graphTrialSlope δ (g η a) (z, H) ∧ μ ≤ graphTrialMassSq δ (g η a) (z, H)) ∧
          (∀ η a y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
            w / 2 ≤ graphTrialSlope δ (gs η a) ((0, y), H) ∧
            (∀ᶠ q in 𝓝 ((0, y), H),
              μ ≤ graphTrialMassSq δ (gs η a) q ∧ μ ≤ graphTrialMassSq δ (g η a) q)) ∧
          (∀ (η : Angles) (a θ : ℝ) x, x ∈ ball (0 : Space) r → ∀ H ∈ Ioc 0 b,
            let g := graphTrialAnchoredGraph rate δ Ψ ((η, H, θ), (a, x))
            (w / 2 ≤ phaseGraphSlope 1 g (a, x) ∧ phaseGraphSlope 1 g (a, x) ≤ M + 1) ∧
            (ε / 2) ^ 2 ≤ physicalGraphRadicand g (a, x)) ∧
          (∀ (η : Angles) (a θ : ℝ) z, z ∈ s →
            let cg := L (η, (a, 0))
            let cv := Q ((η, 0), (a, 0))
            let B := graphTrialCenteredBase Lg cg Bext
            let f := graphTrialCenteredGraphCoeffs Lg cg Fext
            let U := graphTrialCenteredWaveCoeffs Lv cv P Uext
            let T := graphTrialActualFormalData p δ B
            let v := trialProfileCoefficientOrbit Lv cv (fun H x ↦
              Pwave x + trialUnsmoothedSum (Finset.Icc 2 200) id Uext H x)
            graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ B q.1) (z, 0) = 0 ∧
            (∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ (g η a) v θ (z, H)) n = 0) ∧
            ∀ n, 2 ≤ n → n ≤ 200 →
              graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
                (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
                  T.lowerResidualCoeff p f U n)) = 0) ∧
          ∀ h ∈ Ioo (0 : ℝ) h₀,
            sourceScheduleScale h δ t₀ ≤ min 1 b ∧
            (∀ a > t₀, sourceScheduleScale h δ a ≤ 1) ∧
            ∃ graph : RegularGraphTrial h δ t₀,
              graph.r = r ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧ graph.wMax = max w M + 1 ∧
              graph.P = P ∧ ContDiff ℝ ∞ graph.P ∧ graph.τ = 2 * Real.pi ∧
              graph.ψ = (fun q : ST ↦ Ψ ((q.1 • rate, acousticScale h δ q.1), q)) ∧
              graph.V = profile ∘ graphTrialClock rate h δ ∧
              (∀ q, Pwave (Q q) = graph.P q.1.2) ∧
              (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
                ContDiffAt ℝ ∞ profile (graphTrialClock rate h δ z)) ∧
              ∀ a > t₀, ∀ H ∈ Ioc (0 : ℝ) b, ∀ (η : Angles) (θ : ℝ),
                ContDiffOn ℝ ∞ (fun y ↦ graphTrialIndependentResidual p rate h δ Ψ profile
                  ((η, H, θ), (a, y))) (ball 0 graph.r) := by
  intro periods ps baseAt hbper hbranch hinv
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast,
    corr, wave, hf₁, hu₀, hu₁, _, _, hfOn, hfB, hfPer, huOn, huB, huPer,
    ⟨hbeq, hfeq, hueq, hGper, hWper, _⟩, ρ, hrρ, _, _, _, _, hcancel⟩ :=
    exists_normalized_regular_graph_trial_with_cancellation hp ho rate eG eW
      (h := 1) (b := 1) h₁ h₂ zero_lt_one hδ hr hrR hε hw base hb hbase hbper hbranch hinv
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) r
  have hR : 0 < R := zero_lt_one.trans (hr.trans hrR)
  have hbC : ContDiff ℝ (2060 : ℕ) base := hb.of_le (Nat.cast_le.mpr (by
    unfold trialWaveBallOrder
    omega))
  obtain ⟨D, hD, hDjet⟩ := exists_torus_ball_jet_bound h₁ h₂ hR hbC
    (hbper (L₁, 0) (by simp [periods])) (hbper (0, L₂) (by simp [periods]))
  have hbPeriodic (η : Angles) (hη : η ∈ periods) (y : Space)
      (_ : y ∈ closedBall (0 : Space) R) : Periodic (fun a ↦ base (a, y)) η :=
    fun a ↦ by simpa only [Prod.mk_add_mk, add_zero] using hbper η hη (a, y)
  obtain ⟨hBc, hBj, _⟩ :=
    trialBallCoefficientExtension_jets eG hR hD hbC.contDiffOn hDjet hbPeriodic
  have hBext : ContDiff ℝ (1101 : ℕ) Bext := hBc.of_le (by decide)
  have hBjet (k : ℕ) (hk : k ≤ 1101) : ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ k Bext y‖ ≤ C :=
    hBj k (hk.trans (by decide))
  have hF (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ C := by
    obtain ⟨D, hD, hDjet⟩ := hfB i hi
    obtain ⟨hc, hjet, _⟩ := trialBallCoefficientExtension_jets eG hR hD
      (hfOn i hi) hDjet (hfPer i hi)
    have hi' : i ≤ 200 := (Finset.mem_Icc.mp hi).2.trans (by decide)
    have horder : 1101 ≤ trialPhaseBallOrder i :=
      (by decide : 1101 ≤ 2000).trans (trial_ball_order_budget hi').2.1
    exact ⟨hc.of_le (Nat.cast_le.mpr horder), fun k hk ↦ hjet k (hk.trans horder)⟩
  have hU (i : ℕ) (hi : i ∈ Finset.Icc 2 200) :
      ContDiff ℝ (1101 : ℕ) (Uext i) ∧ ∀ k ≤ 1101, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Uext i) x‖ ≤ C := by
    obtain ⟨D, hD, hDjet⟩ := huB i hi
    obtain ⟨hc, hjet, _⟩ := trialBallCoefficientExtension_jets eW hR hD
      (huOn i hi) hDjet (huPer i hi)
    have horder : 1101 ≤ trialWaveBallOrder i :=
      (by decide : 1101 ≤ 2060).trans (trial_ball_order_budget (Finset.mem_Icc.mp hi).2).1
    exact ⟨hc.of_le (Nat.cast_le.mpr horder), fun k hk ↦ hjet k (hk.trans horder)⟩
  obtain ⟨hGraphC, hGraphB⟩ := graph_coefficient_data (le_refl (1101 : ℕ))
    hBext hBjet (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2)
  have hAngle (q : (Angles × ℝ) × ST) : Pwave (Q q) = P q.1.2 :=
    congrArg P (graphTrialBallFastAngle_waveChart eW q)
  obtain ⟨hPwave, hPwaveBd⟩ :=
    graphTrial_lifted_oscillator_jets (graphTrialBallFastAngle eW)
      hleast.1.1.ne' hleast.1.2 hPC
  refine ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast,
    corr, wave, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hGraphC, hGraphB,
    fun i hi ↦ (hU i hi).1, fun i hi ↦ (hU i hi).2,
    fun i hi ↦ (hGraphC i hi).of_le (by decide),
    fun i hi k hk ↦ hGraphB i hi k (hk.trans (by decide)),
    fun i hi ↦ (hU i hi).1.of_le (by decide),
    fun i hi k hk ↦ (hU i hi).2 k (hk.trans (by decide)),
    hPwave, hPwaveBd, hAngle,
    fun q hq ↦ contDiffAt_graphTrialSmoothedProfile_of_pos Q hPwave
      (fun i hi ↦ (hU i hi).1.continuous) hq, ?_⟩
  have hball (x : Space) (hx : x ∈ ball (0 : Space) r) : (0, x) ∈ s :=
    ⟨⟨by norm_num, zero_lt_one⟩, hx⟩
  have hGeometry (η : Angles) (a : (univ : Set ℝ)) (z : ST) (hz : z ∈ s) :
      (let u := gradient
        (fun x ↦ Bext (L (η + z.1 • rate, ((a : ℝ) + z.1, x)))) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1
        (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) z ∧
      phaseGraphSlope 1
        (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) z ≤ M := by
    let aRef := a₀ + 1
    let zRef : ST := (aRef, z.2)
    have hRef := hbase (η + z.1 • rate) zRef ⟨lt_add_of_pos_right a₀ zero_lt_one, hz.2⟩
    have hg : (fun x ↦ Bext (L (η + z.1 • rate, ((a : ℝ) + z.1, x)))) =ᶠ[𝓝 z.2]
        (fun x ↦ base (η + z.1 • rate, x)) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.2) fun x hx ↦
        hbeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR.le hx)⟩
    have he : (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) =ᶠ[𝓝 z]
        (fun q : ST ↦ base (η + q.1 • rate, q.2)) :=
      eventuallyEq_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hz.2⟩)
        fun q hq ↦ hbeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR.le hq.2)⟩
    let shift : ST := (aRef - z.1, 0)
    have htranslate : (fun q : ST ↦ base (η + q.1 • rate, q.2)) =
        (fun q : ST ↦ base (η + z.1 • rate + (q.1 - aRef) • rate, q.2)) ∘
          (fun q : ST ↦ q + shift) := by
      funext q
      have htime : z.1 + (q.1 + (aRef - z.1) - aRef) = q.1 := by ring
      change base (η + q.1 • rate, q.2) =
        base (η + z.1 • rate + (q.1 + (aRef - z.1) - aRef) • rate, q.2 + 0)
      rw [add_zero, add_assoc, ← add_smul, htime]
    have hzRef : z + shift = zRef := by
      apply Prod.ext
      · change z.1 + (aRef - z.1) = aRef
        ring
      · exact add_zero z.2
    have hSlope : phaseGraphSlope 1
        (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) z =
        phaseGraphSlope 1
          (fun q : ST ↦ base (η + z.1 • rate + (q.1 - aRef) • rate, q.2)) zRef := by
      unfold phaseGraphSlope
      rw [he.fderiv_eq (𝕜 := ℝ), htranslate]
      change 1 + 1 * fderiv ℝ
        (fun q : ST ↦ (fun u : ST ↦ base (η + z.1 • rate + (u.1 - aRef) • rate, u.2))
          (q + shift)) z (1, 0) = _
      rw [fderiv_comp_add_right (𝕜 := ℝ)
        (f := fun u : ST ↦ base (η + z.1 • rate + (u.1 - aRef) • rate, u.2))
        (x := z) shift, hzRef]
    simpa only [gradient, hg.fderiv_eq (𝕜 := ℝ), hSlope] using hRef
  obtain ⟨b', μ, hb', hb'₁, hμ, hPoly, hSmooth, hAnchor⟩ :=
    exists_graphTrialIndependent_uniform_margins rate L
      (δ := δ) (J := univ) (s := s) (A := 1) (R := r)
      (hBext.of_le (by decide)) (fun k hk ↦ hBjet k (hk.trans (by decide)))
      (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2)
      (zero_lt_one.trans hr).le hε hw
      (fun z hz ↦ ⟨hz.1.1.le, (mem_ball_zero_iff.mp hz.2).le⟩) hball
      (fun η a z hz ↦ (hGeometry η a z hz).1)
      (fun η a z hz ↦ (hGeometry η a z hz).2.1)
      (fun η a z hz ↦ (hGeometry η a z hz).2.2)
  let t₀ := max a₀ 0
  have ht₀ : 0 ≤ t₀ := le_max_right _ _
  have htbase : a₀ ≤ t₀ := le_max_left _ _
  have hbaseChart (η : Angles) (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      (let u := gradient (fun y ↦ Bext (L (η, (z.1, y)))) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ Bext (L (η + (q.1 - z.1) • rate, q))) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ Bext (L (η + (q.1 - z.1) • rate, q))) z ≤ M := by
    have hvalue (a : Angles) {y : Space} (hy : y ∈ ball (0 : Space) r) :
        Bext (eG.symm (a, y)) = base (a, y) :=
      hbeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR.le hy)⟩
    have hg : (fun y ↦ Bext (L (η, (z.1, y)))) =ᶠ[𝓝 z.2] fun y ↦ base (η, y) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.2) fun y hy ↦ hvalue η hy
    have hs : (fun q : ST ↦ Bext (L (η + (q.1 - z.1) • rate, q))) =ᶠ[𝓝 z]
        fun q ↦ base (η + (q.1 - z.1) • rate, q.2) :=
      Filter.eventuallyEq_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ z.1, hz.2⟩)
        fun q hq ↦ hvalue (η + (q.1 - z.1) • rate) hq.2
    simpa only [gradient, phaseGraphSlope, hg.fderiv_eq (𝕜 := ℝ), hs.fderiv_eq (𝕜 := ℝ)] using
      hbase η z ⟨htbase.trans_lt hz.1, hz.2⟩
  have hPabs := oscillator_abs_le_initial ho hP hv hP₀.le hv₀
  obtain ⟨h₁', hh₁', htrial⟩ :=
    exists_uniform_regular_graph_trial_of_smoothed_coefficients rate L Q hδ ht₀ hr hε hw
      hBext hBjet (fun i hi ↦ (hF i hi).1.of_le (by decide))
      (fun i hi k hk ↦ (hF i hi).2 k (hk.trans (by decide))) hbaseChart hPwave hAngle
      hleast.1.1 hleast.1.2 hP₀ hP₀.le hPabs
      (fun i hi ↦ (hU i hi).1.of_le (by decide))
      (fun i hi k hk ↦ (hU i hi).2 k (hk.trans (by decide)))
  refine ⟨t₀, min h₁' b', b', μ, htbase, ht₀, lt_min hh₁' hb', hb', hb'₁, hμ,
    isOpen_Ioo.prod isOpen_ball, hball, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨max 1 r, zero_le_one.trans (le_max_left _ _), fun z hz H hH ↦ ?_⟩
    have ht : ‖z.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hz.1.1.le, hz.1.2.le⟩
    have hy := (mem_ball_zero_iff.mp hz.2).le
    have hHnorm : ‖H‖ ≤ 1 := by
      rw [Real.norm_of_nonneg hH.1]
      exact hH.2.trans hb'₁
    exact norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨ht.trans (le_max_left _ _), hy.trans (le_max_right _ _)⟩,
        hHnorm.trans (le_max_left _ _)⟩
  · intro η a
    exact hPoly η ⟨a, mem_univ _⟩
  · intro η a
    exact hSmooth η ⟨a, mem_univ _⟩
  · intro η a θ x hx H hH
    exact hAnchor η ⟨a, mem_univ _⟩ θ x hx H ⟨hH.1.le, hH.2⟩ _
      (Or.inr ⟨hH.1, rfl⟩)
  · intro η a θ z hz
    exact hcancel η a θ z ⟨hz.1, ball_subset_ball hrρ.le hz.2⟩
  · intro h hh
    have hscale (a : ℝ) (ha : 0 ≤ a) : sourceScheduleScale h δ a ≤ b' := by
      change h * Real.exp (-δ * a) ≤ b'
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha)
      exact (mul_le_of_le_one_right hh.1.le he).trans (hh.2.le.trans (min_le_right _ _))
    obtain ⟨graph, hrad, hgap, hmin, hmax, hψ, hV, hPmatch, hτ⟩ :=
      htrial h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    refine ⟨le_min ((hscale t₀ ht₀).trans hb'₁) (hscale t₀ ht₀),
      fun a ha ↦ (hscale a (ht₀.trans ha.le)).trans hb'₁,
      graph, hrad, hgap, hmin, hmax, hPmatch, hPmatch.symm ▸ hPC, hτ, hψ, hV,
      fun q ↦ hPmatch.symm ▸ hAngle q, ?_, ?_⟩
    · intro z _
      exact contDiffAt_graphTrialSmoothedProfile_of_pos Q hPwave
        (fun i hi ↦ (hU i hi).1.continuous) (mul_pos hh.1 (Real.exp_pos _))
    · rw [hrad]
      intro a _ H hH η θ x hx
      have hmargins := hAnchor η ⟨a, mem_univ _⟩ θ x hx H ⟨hH.1.le, hH.2⟩
        (trialSmoothedGraph Bext Fext) (Or.inr ⟨hH.1, rfl⟩)
      exact (contDiffAt_graphTrialIndependentSmoothedResidual_spatial
        (p := p) (δ := δ) rate hh.1 L Q hBext.continuous
        (fun i hi ↦ (hF i hi).1.continuous) hPwave (fun i hi ↦ (hU i hi).1.continuous)
        (a := a) (η := η) (θ := θ) (x := x) hH.1
        ((half_pos hw).trans_le hmargins.1.1) ((sq_pos_of_pos (half_pos hε)).trans_le hmargins.2)).contDiffWithinAt

end BallTrial

end NLW
