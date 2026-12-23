module

public import NLW.Acoustic.GraphTrialCenterTranslation
public import NLW.Acoustic.GraphTrialIndependentMargins

public import NLW.Acoustic.GraphTrialActualSource

import Mathlib.Tactic.Ring

/-! # Independent residual jets for the graph join

The frozen graph equation and the evaluated finite correction equations are used
on the same cylinder. Uniform graph margins allow the centered residual estimates
to be transferred to independent clocks before either clock is evaluated.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Clock" E => (E × ℝ × ℝ) × ST

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The exact frozen and evaluated equations of the reflected coefficient
recursion give the three independent residual estimates used by the common
join schedule. The threshold and constants are uniform in the slow angles,
fast phase, and nonnegative anchor time. -/
theorem exists_graph_trial_join_residual_jets
    {p : ℕ} (hp : 1 < p) (rate : E) (δ : ℝ)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    {P₀ v : ℝ → ℝ} (hP : ∀ q, P (Q q) = P₀ q.1.2)
    (hP₀ : ∀ t, HasDerivAt P₀ (v t) t) (hv : ∀ t, HasDerivAt v (-(P₀ t ^ p)) t)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hfC : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ k (corr l) y‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hPB : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hvC : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ k (wave l) y‖ ≤ B)
    {r ε w M : ℝ} (hr : 0 < r) (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (η : E) (a : ℝ) x, x ∈ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (L (η, (a, y)))) x
       ‖u‖ + ε ≤ 1 - ⟪u, x⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - a) • rate, q))) (a, x) ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - a) • rate, q))) (a, x) ≤ M) :
    let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) r
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialCenteredProfileArgument rate Q
    (∀ (η : E) (a θ : ℝ) z, z ∈ s →
      let cg := L (η, (a, 0))
      let cv := Q ((η, 0), (a, 0))
      let B := graphTrialCenteredBase Lg cg base
      let f := graphTrialCenteredGraphCoeffs Lg cg corr
      let U := graphTrialCenteredWaveCoeffs Lv cv P₀ wave
      let T := graphTrialActualFormalData p δ B
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 ∧
      ∀ n, 2 ≤ n → n ≤ 200 →
        graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
          (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
            T.lowerResidualCoeff p f U n)) = 0) →
    ∃ b, 0 < b ∧ b ≤ 1 ∧ ∀ h > 0,
      let Ψ := graphTrialIndependentSmoothedGraph L base corr
      let V := graphTrialSmoothedProfile Q P wave
      let F := graphTrialIndependentResidual p rate h δ Ψ V
      ∃ B J : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ (∀ j, 0 ≤ J j) ∧
        (∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
          ContDiffOn ℝ ∞ (fun y ↦ F ((η, H, θ), (a, y))) (ball 0 r)) ∧
        (∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
          ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) r,
          ‖iteratedFDeriv ℝ j (fun y ↦ F ((η, H, θ), (a, y))) x‖ ≤ B j * H ^ (201 : ℕ)) ∧
        (∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
          ∀ j : ℕ, ∀ x ∈ ball (0 : Space) r,
          ‖iteratedFDeriv ℝ j (fun y ↦ F ((η, H, θ), (a, y))) x‖ ≤ J j * H ^ (-(j : ℝ) / 2)) := by
  intro s Lg Lv hEq
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_ball
  have hball (x : Space) (hx : x ∈ ball 0 r) : (0, x) ∈ s :=
    ⟨⟨neg_lt_zero.mpr zero_lt_one, zero_lt_one⟩, hx⟩
  let Ψ := graphTrialIndependentSmoothedGraph L base corr
  let V := graphTrialSmoothedProfile Q P wave
  let Jₐ : Set ℝ := Set.univ
  have hslope (η : E) (a : Jₐ) (z : ST) (hz : z ∈ s) :=
    hbase (η + z.1 • rate) (a + z.1) z.2 hz.2
  have heq (η : E) (a t u : ℝ) :
      η + t • rate + ((a + u) - (a + t)) • rate = η + u • rate := by
    rw [add_assoc, ← add_smul, show t + (a + u - (a + t)) = u by ring]
  have hsl (η : E) (a : Jₐ) (z : ST) :
      phaseGraphSlope 1 (fun q : ST ↦ base (L (η + q.1 • rate, (a + q.1, q.2)))) z =
      phaseGraphSlope 1 (fun q : ST ↦
        base (L (η + z.1 • rate + (q.1 - (a + z.1)) • rate, q))) (a + z.1, z.2) := by
    unfold phaseGraphSlope
    have hshift : (fun q : ST ↦ base (L (η + q.1 • rate, (a + q.1, q.2)))) =
        (fun q : ST ↦ base (L (η + z.1 • rate + (q.1 - (a + z.1)) • rate, q))) ∘
          (fun q : ST ↦ ((a : ℝ), (0 : Space)) + q) := by
      funext q
      simp only [Function.comp_apply, Prod.fst_add, heq]
      rcases q with ⟨t, x⟩
      rw [Prod.mk_add_mk, zero_add]
    rw [hshift]
    change 1 + 1 * fderiv ℝ (fun q : ST ↦
      (fun u : ST ↦ base (L (η + z.1 • rate + (u.1 - (a + z.1)) • rate, u)))
        (((a : ℝ), (0 : Space)) + q)) z (1, 0) = _
    rw [fderiv_comp_add_left (𝕜 := ℝ)
      (f := fun u : ST ↦ base (L (η + z.1 • rate + (u.1 - (a + z.1)) • rate, u)))
      (x := z) ((a : ℝ), (0 : Space))]
    rw [show ((a : ℝ), (0 : Space)) + z = (a + z.1, z.2) from Prod.ext rfl (zero_add z.2)]
  obtain ⟨b, μ, hb, hb₁, hμ, hpoly, hsm, hanchors⟩ :=
    exists_graphTrialIndependent_uniform_margins rate L hbC hbB hfC hfB
      (s := s) (J := Jₐ) (A := 1) (δ := δ) hr.le hε hw
      (fun z hz ↦ ⟨hz.1.1.le, (mem_ball_zero_iff.mp hz.2).le⟩) hball
      (fun η a z hz ↦ (hslope η a z hz).1)
      (fun η a z hz ↦ by rw [hsl]; exact (hslope η a z hz).2.1)
      (fun η a z hz ↦ by rw [hsl]; exact (hslope η a z hz).2.2)
  let R := max 1 r
  have hnorm (z : ST) (hz : z ∈ s) (H : ℝ) (hH : H ∈ Icc 0 b) : ‖(z, H)‖ ≤ R := by
    apply norm_prod_le_iff.mpr
    refine ⟨norm_prod_le_iff.mpr ⟨?_, (mem_ball_zero_iff.mp hz.2).le.trans (le_max_right _ _)⟩, ?_⟩
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_max_left 1 r)).trans hz.1.1.le,
        hz.1.2.le.trans (le_max_left 1 r)⟩
    · rw [Real.norm_of_nonneg hH.1]
      exact hH.2.trans (hb₁.trans (le_max_left 1 r))
  have hw' : 0 < w / 2 := half_pos hw
  have hε' : 0 < (ε / 2) ^ 2 := pow_pos (half_pos hε) _
  let I := E × Jₐ × ℝ
  let θ (i : I) := i.2.2
  let cg (i : I) := L (i.1, (i.2.1, 0))
  let cv (i : I) := Q ((i.1, 0), (i.2.1, 0))
  have hPcentered (i : I) (t : ℝ) (z : ST) : P (Lv (t, z) + cv i) = P₀ t := by
    change P (Q ((z.1 • rate, t), z) + Q ((i.1, 0), (i.2.1, 0))) = P₀ t
    rw [← map_add]
    simpa only [Prod.fst_add, Prod.snd_add, add_zero] using
      hP (((z.1 • rate, t), z) + ((i.1, (0 : ℝ)), ((i.2.1 : ℝ), (0 : Space))))
  obtain ⟨⟨Bg, hBg, hg⟩, ⟨Bv, hBv, hvj⟩, ⟨Ag, hAg, hgl⟩, ⟨Av, hAv, hvl⟩⟩ :=
    graphTrial_centered_residual_jet_bounds Lg Lv hbC hbB hfC hfB hPC hPB hvC hvB
  have h01 (H : ℝ) (hH : H ∈ Icc 0 b) : H ∈ Icc 0 1 := ⟨hH.1, hH.2.trans hb₁⟩
  obtain ⟨B, hB, hBbd⟩ := exists_centered_graphTrialActualSmoothedResidual_spatial_decay
    p δ θ Lg Lv cg cv base corr P wave hPcentered hP₀ hv
    hbC hbB hfC hfB hPC hvC hvB hs hb hb₁ (zero_le_one.trans (le_max_left 1 r)) hw' hμ hnorm
    (fun i z hz ↦ (hEq i.1 i.2.1 (θ i) z hz).1)
    (fun i z hz ↦ (hEq i.1 i.2.1 (θ i) z hz).2)
    ⟨Bg, hBg, fun i z _ H hH ↦ hg (cg i) z H (h01 H hH)⟩
    ⟨Bv, hBv, fun i z _ H hH ↦ hvj (cv i) (θ i) z H (h01 H hH)⟩
    (fun i z hz H hH ↦ (hpoly i.1 i.2.1 z hz H hH).1)
    (fun i z hz H hH ↦ (hpoly i.1 i.2.1 z hz H hH).2)
    Ag Av hAg hAv
    (fun i y _ H hH j k hjk ↦ hgl j k hjk H (h01 H ⟨hH.1.le, hH.2⟩) (Lg (0, y) + cg i))
    (fun i y _ H hH j k hjk ↦ hvl j k hjk H (h01 H ⟨hH.1.le, hH.2⟩) (Lv (θ i, (0, y)) + cv i))
    (fun i y hy H hH ↦ (hsm i.1 i.2.1 y hy H hH).1)
    (fun i y hy H hH ↦ (hsm i.1 i.2.1 y hy H hH).2)
  have hanchor (q : Clock E) (hH : q.1.2.1 ∈ Ioc 0 b) (hx : q.2.2 ∈ ball (0 : Space) r) :
      w / 2 ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2 ∧
      (ε / 2) ^ 2 ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2 := by
    rcases q with ⟨⟨η, H, t⟩, a, x⟩
    have hh := hanchors η ⟨a, mem_univ a⟩ t x hx H ⟨hH.1.le, hH.2⟩
      (trialSmoothedGraph base corr) (Or.inr ⟨hH.1, rfl⟩)
    exact ⟨hh.1.1, hh.2⟩
  refine ⟨b, hb, hb₁, fun h hh ↦ ?_⟩
  let F := graphTrialIndependentResidual p rate h δ Ψ V
  obtain ⟨hSmooth, D, hD, hDbd⟩ :=
    exists_graphTrialIndependentSmoothedResidual_spatial_bounds hp rate hh
      (t₀ := -1) hr.le hb₁ hw' hε' L Q
      (hbC.of_le (by decide)) (fun k hk ↦ hbB k (hk.trans (by decide)))
      (fun i hi ↦ (hfC i hi).of_le (by decide))
      (fun i hi k hk ↦ hfB i hi k (hk.trans (by decide))) hPC hPB
      (fun i hi ↦ (hvC i hi).of_le (by decide))
      (fun i hi k hk ↦ hvB i hi k (hk.trans (by decide)))
      (fun q hq ↦ (hanchor q hq.2.1 hq.2.2).1)
      (fun q hq ↦ (hanchor q hq.2.1 hq.2.2).2)
  have ha' {a : ℝ} (ha : 0 ≤ a) : -1 < a := (neg_lt_zero.mpr zero_lt_one).trans_le ha
  refine ⟨fun _ ↦ B, D, fun _ ↦ hB, hD,
    fun a ha H hH η t ↦ hSmooth a (ha' ha) H hH η t, ?_,
    fun a ha H hH η t ↦ hDbd a (ha' ha) H hH η t⟩
  intro a ha H hH η t j hj x hx
  let i : I := (η, ⟨a, mem_univ a⟩, t)
  have he : (fun y ↦ F ((η, H, t), (a, y))) =ᶠ[𝓝 x] fun y ↦
      graphTrialResidual p δ
        (trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr))
        (trialProfileCoefficientOrbit Lv (cv i) (trialSmoothedWave P wave)) t ((0, y), H) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hm := hanchor ((η, H, t), (a, y)) hH hy
    exact graphTrialIndependentSmoothedResidual_eq_centered rate hh hH.1 ha η y L Q
      hbC.continuous (fun l hl ↦ (hfC l hl).continuous) hPC (fun l hl ↦ (hvC l hl).continuous)
      (hw'.trans_le hm.1) (hε'.trans_le hm.2)
      ((hsm η i.2.1 y (hball y hy) H hH).2.mono fun _ hs ↦ hμ.trans_le hs.1)
  change ‖iteratedFDeriv ℝ j (fun y ↦ F ((η, H, t), (a, y))) x‖ ≤ _
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hBbd i x (hball x hx) H hH j hj

/-- The independent estimates on the trial ball for the exact extensions and
charts of the normalized recursion. The cancellation cylinder may have any
radius containing the trial ball. The base margins transfer from the original
ball coefficients, and periodicity bounds the lifted oscillator jets. -/
theorem exists_graph_trial_ball_join_residual_jets
    {p : ℕ} (hp : 1 < p) (rate : E) (δ : ℝ)
    (eG : G ≃L[ℝ] E × Space) (eW : W ≃L[ℝ] (E × ℝ) × Space)
    (base : E × Space → ℝ) (corr : ℕ → E × Space → ℝ)
    (wave : ℕ → (E × ℝ) × Space → ℝ) {P v : ℝ → ℝ}
    (hPC : ContDiff ℝ ∞ P) (hper : Periodic P (2 * Real.pi))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    {a₀ r R ρ ε w M : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hrρ : r ≤ ρ)
    (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (η : E) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M) :
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialCenteredProfileArgument rate Q
    EqOn (Bext ∘ eG.symm) base (trialBallDomain E R) →
    ContDiff ℝ (1101 : ℕ) Bext →
    (∀ k ≤ 1101, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k Bext x‖ ≤ C) →
    (∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (Fext i) ∧
      ∀ k ≤ 1101, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ C) →
    (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (Uext i) ∧
      ∀ k ≤ 1101, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (Uext i) x‖ ≤ C) →
    (∀ η (a θ : ℝ) z, z ∈ Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) ρ →
      let B := graphTrialCenteredBase Lg (L (η, (a, 0))) Bext
      let f := graphTrialCenteredGraphCoeffs Lg (L (η, (a, 0))) Fext
      let U := graphTrialCenteredWaveCoeffs Lv (Q ((η, 0), (a, 0))) P Uext
      let T := graphTrialActualFormalData p δ B
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 ∧
      ∀ n, 2 ≤ n → n ≤ 200 →
        graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
          (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
            T.lowerResidualCoeff p f U n)) = 0) →
    ∃ b, 0 < b ∧ b ≤ 1 ∧ ∀ h > 0,
      let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
      let V := graphTrialSmoothedProfile Q (P ∘ graphTrialBallFastAngle eW) Uext
      let F := graphTrialIndependentResidual p rate h δ Ψ V
      ∃ B J : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ (∀ j, 0 ≤ J j) ∧
        (∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
          ContDiffOn ℝ ∞ (fun y ↦ F ((η, H, θ), (a, y))) (ball 0 r)) ∧
        (∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
          ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) r,
          ‖iteratedFDeriv ℝ j (fun y ↦ F ((η, H, θ), (a, y))) x‖ ≤ B j * H ^ (201 : ℕ)) ∧
        (∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
          ∀ j : ℕ, ∀ x ∈ ball (0 : Space) r,
          ‖iteratedFDeriv ℝ j (fun y ↦ F ((η, H, θ), (a, y))) x‖ ≤ J j * H ^ (-(j : ℝ) / 2)) := by
  intro Bext Fext Uext L Q Lg Lv hBeq hBC hBB hF hU hCancel
  obtain ⟨hLiftC, hLiftB⟩ := graphTrial_lifted_oscillator_jets (graphTrialBallFastAngle eW)
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne') hper hPC
  refine exists_graph_trial_join_residual_jets hp rate δ L Q Bext Fext
    (P ∘ graphTrialBallFastAngle eW) Uext
    (fun q ↦ congrArg P (graphTrialBallFastAngle_waveChart eW q)) hP hv hBC hBB
    (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2) hLiftC hLiftB
    (fun i hi ↦ (hU i hi).1) (fun i hi ↦ (hU i hi).2) (M := M) hr hε hw ?_ ?_
  · intro η a x hx
    let aRef := a₀ + 1
    have hRef := hbase η (aRef, x) ⟨lt_add_of_pos_right a₀ zero_lt_one, hx⟩
    have hg : (fun y ↦ Bext (L (η, (a, y)))) =ᶠ[𝓝 x] fun y ↦ base (η, y) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        hBeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR hy)⟩
    have he : (fun q : ST ↦ Bext (L (η + (q.1 - a) • rate, q))) =ᶠ[𝓝 (a, x)]
        fun q : ST ↦ base (η + (q.1 - a) • rate, q.2) :=
      eventuallyEq_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds
        (show (a, x) ∈ (univ : Set ℝ) ×ˢ ball (0 : Space) r from ⟨mem_univ a, hx⟩)) fun q hq ↦
        hBeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR hq.2)⟩
    let shift : ST := (aRef - a, 0)
    let f : ST → ℝ := fun q ↦ base (η + (q.1 - aRef) • rate, q.2)
    have ht : (fun q : ST ↦ base (η + (q.1 - a) • rate, q.2)) =
        fun q : ST ↦ f (q + shift) := by
      funext q
      have htime : q.1 + (aRef - a) - aRef = q.1 - a := by ring
      change _ = base (η + (q.1 + (aRef - a) - aRef) • rate, q.2 + 0)
      rw [htime, add_zero]
    have ha : (a, x) + shift = (aRef, x) := Prod.ext (by change a + (aRef - a) = aRef; ring)
      (add_zero x)
    have hs :
        phaseGraphSlope 1 (fun q : ST ↦ Bext (L (η + (q.1 - a) • rate, q))) (a, x) =
        phaseGraphSlope 1 f (aRef, x) := by
      unfold phaseGraphSlope
      rw [he.fderiv_eq (𝕜 := ℝ), ht, fderiv_comp_add_right (𝕜 := ℝ) (f := f) shift, ha]
    simpa only [gradient, hg.fderiv_eq (𝕜 := ℝ), hs, f] using hRef
  · exact fun η a θ z hz ↦ hCancel η a θ z ⟨hz.1, ball_subset_ball hrρ hz.2⟩

end NLW
