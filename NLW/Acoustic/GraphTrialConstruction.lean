module

public import NLW.Acoustic.GraphTrialEvaluatedJets
public import NLW.Oscillator.Normalized

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regular graph trials from the smoothed coefficient sums

The logarithmic scale is composed with the slow orbit before estimating the
graph's first jet. This retains its contribution to the time slope.
-/

public section

namespace NLW

open Function Metric Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

local notation "ST" => ℝ × Space

section Graph

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

omit [FiniteDimensional ℝ G] [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)] in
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

/-- The evaluated smoothed displacement differs from the evaluated base by
a quadratic error in value and full spacetime derivative wherever the scale
is at most one. The constant is independent of the starting scale. -/
theorem exists_graph_trial_evaluated_first_perturbation
    (rate : E) (L : E × ST →L[ℝ] G) (δ : ℝ)
    {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ j ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j base y‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ j ≤ 300, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (corr i) y‖ ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ z : ST, sourceScheduleScale h δ z.1 ≤ 1 →
      let ψ := fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)
      let ref := fun q : ST ↦ base (L (q.1 • rate, q))
      |ψ z - ref z| ≤ D * sourceScheduleScale h δ z.1 ^ 2 ∧
      ‖fderiv ℝ (ψ - ref) z‖ ≤ D * sourceScheduleScale h δ z.1 ^ 2 := by
  obtain ⟨C, hC, hmix⟩ := exists_trialSmoothedGraph_perturbation_bound_300 base corr hb hbB hc hcB
  let M : ST →L[ℝ] ℝ × G :=
    ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod (L.comp (graphTrialSlowArgument rate))
  let S := fun q : ℝ × G ↦ trialSmoothedGraph base corr q.1 q.2
  let F := fun q : ℝ × G ↦ S (Real.exp q.1, q.2) - base q.2
  have hS : ContDiffOn ℝ ∞ S (Ioi 0 ×ˢ univ) :=
    contDiffOn_trialSmoothedGraph base corr hb.continuous (fun i hi ↦ (hc i hi).continuous)
  have hF : ContDiff ℝ 1 F := by
    have hs : ContDiff ℝ ∞ (fun q : ℝ × G ↦ S (Real.exp q.1, q.2)) := by
      rw [contDiff_iff_contDiffAt]
      intro q
      exact (hS.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (Real.exp q.1, q.2) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨Real.exp_pos _, mem_univ _⟩))).comp
        (f := fun q : ℝ × G ↦ (Real.exp q.1, q.2)) q (contDiffAt_fst.exp.prodMk contDiffAt_snd)
    exact (hs.of_le (by simp)).sub ((hb.of_le (by norm_num : (1 : ℕ∞ω) ≤ 1101)).comp contDiff_snd)
  refine ⟨1 + C + 2 * C * ‖M‖, by positivity, fun h hh z hz ↦ ?_⟩
  dsimp only
  let b : ℝ × G := (Real.log h, 0)
  have he (q : ST) : Real.exp (b + M q).1 = sourceScheduleScale h δ q.1 := by
    change Real.exp (Real.log h + -δ * q.1) = h * Real.exp (-δ * q.1)
    rw [Real.exp_add, Real.exp_log hh]
  have heq : (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) - (fun q : ST ↦ base (L (q.1 • rate, q))) =
      fun q ↦ F (b + M q) := by
    funext q
    change trialSmoothedGraph base corr (sourceScheduleScale h δ q.1) (L (q.1 • rate, q)) -
      base (L (q.1 • rate, q)) =
      trialSmoothedGraph base corr (Real.exp (b + M q).1) (0 + L (q.1 • rate, q)) -
        base (0 + L (q.1 • rate, q))
    rw [he, zero_add]
  let H := sourceScheduleScale h δ z.1
  have hH : H ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hh (Real.exp_pos _), hz⟩
  have hvalue : ‖F (b + M z)‖ ≤ C * H ^ 2 := by
    simpa only [Function.iterate_zero, id_eq, norm_iteratedFDeriv_zero, F, S, he] using
      hmix 0 0 (by decide) (by decide) H hH (b + M z).2
  let t := (b + M z).1
  let x := (b + M z).2
  have ht : Real.exp t = H := he z
  let d := fderiv ℝ F (t, x)
  have hF' : HasFDerivAt F d (t, x) := (hF.differentiable (by simp) _).hasFDerivAt
  have hx' : fderiv ℝ (fun y ↦ S (H, y) - base y) x =
      d.comp (ContinuousLinearMap.inr ℝ ℝ G) := by
    have hf := (hF'.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
    change fderiv ℝ (fun y ↦ S (Real.exp t, y) - base y) x = _ at hf
    rwa [ht] at hf
  have hx : ‖d.comp (ContinuousLinearMap.inr ℝ ℝ G)‖ ≤ C * H ^ 2 := by
    rw [← hx']
    simpa only [Function.iterate_zero, id_eq, norm_iteratedFDeriv_one, S] using
      hmix 0 1 (by decide) (by decide) H hH x
  have htime : d (1, 0) = trialLogDerivative (fun s ↦ S (s, x) - base x) H := by
    let f := fun s ↦ S (s, x) - base x
    have hf : ContDiffAt ℝ ∞ f H := by
      have hs := hS.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (H, x) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hH.1, mem_univ _⟩))
      exact (hs.comp (f := fun s : ℝ ↦ (s, x)) H
        (contDiffAt_id.prodMk contDiffAt_const)).sub contDiffAt_const
    have hc := hF'.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))
    have hdt : HasDerivAt (fun s ↦ F (s, x)) (d (1, 0)) t := by
      change HasDerivAt (F ∘ (fun s : ℝ ↦ (s, x))) (d (1, 0)) t
      simpa using hc.hasDerivAt
    have hf' := (hf.differentiableAt (by simp)).hasDerivAt
    rw [← ht] at hf'
    change _ = H * deriv f H
    rw [← hdt.deriv]
    change deriv (f ∘ Real.exp) t = H * deriv f H
    rw [(hf'.comp t (Real.hasDerivAt_exp t)).deriv, ht, mul_comm]
  have htd : ‖d (1, 0)‖ ≤ C * H ^ 2 := by
    rw [htime]
    simpa only [Function.iterate_one, norm_iteratedFDeriv_zero, S] using
      hmix 1 0 (by decide) (by decide) H hH x
  have hd : ‖d‖ ≤ 2 * (C * H ^ 2) := by
    have hCH := mul_nonneg hC (sq_nonneg H)
    apply opNorm_le_bound _ (mul_nonneg (by norm_num) hCH)
    intro y
    have hy : y = y.1 • ((1, 0) : ℝ × G) + (0, y.2) := by
      ext <;> simp
    calc
      ‖d y‖ = ‖y.1 • d (1, 0) + d (0, y.2)‖ := by
        rw [← map_smul, ← map_add, ← hy]
      _ ≤ ‖y.1 • d (1, 0)‖ + ‖d (0, y.2)‖ := norm_add_le _ _
      _ ≤ ‖y‖ * (C * H ^ 2) + (C * H ^ 2) * ‖y‖ := by
        apply add_le_add
        · rw [norm_smul]
          exact mul_le_mul (norm_fst_le y) htd (norm_nonneg _) (norm_nonneg _)
        · exact (le_opNorm (d.comp (ContinuousLinearMap.inr ℝ ℝ G)) y.2).trans
            (mul_le_mul hx (norm_snd_le y) (norm_nonneg _) hCH)
      _ = _ := by ring
  have hcomp : fderiv ℝ (fun q ↦ F (b + M q)) z = d.comp M := by
    have hFd : HasFDerivAt F d (b + M z) := hF'
    have hcomp := hFd.comp z (M.hasFDerivAt.const_add b)
    exact hcomp.fderiv
  constructor
  · change |((fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q)) - (fun q : ST ↦ base (L (q.1 • rate, q)))) z| ≤ _
    rw [heq, ← Real.norm_eq_abs]
    have hM : 0 ≤ 2 * C * ‖M‖ := by positivity
    exact hvalue.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (sq_nonneg H))
  · rw [heq, hcomp]
    calc
      _ ≤ ‖d‖ * ‖M‖ := opNorm_comp_le _ _
      _ ≤ (2 * (C * H ^ 2)) * ‖M‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg M)
      _ = (2 * C * ‖M‖) * H ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC]) (sq_nonneg H)

end Graph

/-- A joint first-derivative bound controls both the signed spacelike gap
and the difference of the time slopes. -/
theorem graph_signed_gap_and_slope_of_first_perturbation {ψ ref : ST → ℝ} {z : ST}
    {ε R b : ℝ} (hψ : DifferentiableAt ℝ ψ z) (href : DifferentiableAt ℝ ref z)
    (hR : ‖z.2‖ ≤ R)
    (hgap : let v := gradient (fun y ↦ ref (z.1, y)) z.2
      ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫)
    (hb : ‖fderiv ℝ (ψ - ref) z‖ ≤ b) (hsmall : b * (1 + R) ≤ ε / 2) :
    (let u := gradient (fun y ↦ ψ (z.1, y)) z.2
     ‖u‖ + ε / 2 ≤ 1 - ⟪u, z.2⟫) ∧
    |phaseGraphSlope 1 ψ z - phaseGraphSlope 1 ref z| ≤ b := by
  have hd : fderiv ℝ (ψ - ref) z = fderiv ℝ ψ z - fderiv ℝ ref z :=
    fderiv_sub hψ href
  let v := gradient (fun x ↦ ref (z.1, x)) z.2
  let u := gradient (fun x ↦ ψ (z.1, x)) z.2
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hsp (f : ST → ℝ) (hf : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun x ↦ f (z.1, x)) z.2 = (fderiv ℝ f z).comp L :=
    (hf.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk
      (hasFDerivAt_id z.2))).fderiv
  have huv : ‖u - v‖ ≤ b := by
    rw [← (InnerProductSpace.toDual ℝ Space).norm_map, map_sub]
    change ‖(InnerProductSpace.toDual ℝ Space) (gradient (fun x ↦ ψ (z.1, x)) z.2) -
      (InnerProductSpace.toDual ℝ Space) (gradient (fun x ↦ ref (z.1, x)) z.2)‖ ≤ b
    rw [toDual_gradient, toDual_gradient, hsp ψ hψ, hsp ref href, ← sub_comp, ← hd]
    calc
      _ ≤ ‖fderiv ℝ (ψ - ref) z‖ * ‖L‖ := opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (ψ - ref) z‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (norm_inr_le_one (𝕜 := ℝ) (E := ℝ) (F := Space)) (norm_nonneg (fderiv ℝ (ψ - ref) z))
      _ ≤ b := hb
  have hnorm : ‖u‖ ≤ ‖v‖ + b := by
    calc
      ‖u‖ = ‖v + (u - v)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + b := add_le_add_right huv _
  have hinner : ⟪u, z.2⟫ - ⟪v, z.2⟫ ≤ b * R := by
    rw [← inner_sub_left]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul huv hR (norm_nonneg _) ((norm_nonneg _).trans hb)))
  constructor
  · change ‖u‖ + ε / 2 ≤ 1 - ⟪u, z.2⟫
    change ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫ at hgap
    linarith only [hgap, hnorm, hinner, hsmall, show b * (1 + R) = b + b * R by ring]
  · rw [phaseGraphSlope, phaseGraphSlope]
    simp only [one_mul, add_sub_add_left_eq_sub, ← Real.norm_eq_abs]
    have hn := le_opNorm (fderiv ℝ (ψ - ref) z) ((1, 0) : ST)
    rw [hd] at hn
    change ‖fderiv ℝ ψ z (1, 0) - fderiv ℝ ref z (1, 0)‖ ≤ _ at hn
    simp only [Prod.norm_def, norm_zero, norm_one, max_eq_left zero_le_one, mul_one] at hn
    exact hn.trans (hd ▸ hb)

section Profile

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]

/-- Evaluating the smooth profile on the positive-scale clock preserves
joint smoothness, including in the fast time variable. -/
theorem contDiff_graph_trial_evaluated_profile (rate : E) {h δ : ℝ} (hh : 0 < h)
    (Q : (E × ℝ) × ST →L[ℝ] W) {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hP : ContDiff ℝ ∞ P) (hw : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i)) :
    ContDiff ℝ ∞ (graphTrialSmoothedProfile Q P wave ∘ graphTrialClock rate h δ) := by
  have hθ : ContDiff ℝ ∞ (fun a ↦ acousticFastPhase h δ a) := by
    by_cases hd : δ = 0
    · simp only [acousticFastPhase, ite_eq_left hd]
      exact contDiff_id.div_const h
    · simp only [acousticFastPhase, ite_eq_right hd]
      exact (contDiff_const.mul contDiff_id).exp.div_const (δ * h)
  have hs : ContDiff ℝ ∞ (fun a ↦ acousticScale h δ a) := by
    change ContDiff ℝ ∞ (fun a : ℝ ↦ h * Real.exp (-δ * a))
    exact contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  have hc : ContDiff ℝ ∞ (graphTrialClock rate h δ) :=
    ((contDiff_fst.smul contDiff_const).prodMk
      ((hs.comp contDiff_fst).prodMk (hθ.comp contDiff_fst))).prodMk contDiff_id
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (contDiffAt_graphTrialSmoothedProfile_of_pos Q hP hw
    (q := graphTrialClock rate h δ z) (mul_pos hh (Real.exp_pos _))).comp z hc.contDiffAt

end Profile


section Construction

open Filter

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]

/-- The evaluated smoothed sums give a regular trial on a common late tail.
The signed margins are supplied on the unsmoothed base for every independent
slow angle. The wave amplitude and its axis error follow from the evaluated
profile and quotient jets. -/
private theorem exists_regular_graph_trial_of_smoothed_coefficients
    (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    {h δ a₀ R ε w M τ C : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hR : 1 < R) (hε : 0 < ε) (hw : 0 < w)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ j ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j base y‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ j ≤ 300, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (corr i) y‖ ≤ B)
    (hbase : ∀ (η : E) z, z ∈ Ioi a₀ ×ˢ ball (0 : Space) R →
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
    ∃ t₀ ≥ a₀, ∃ graph : RegularGraphTrial h δ t₀,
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
  have hlim : Tendsto (sourceScheduleScale h δ) atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0)
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hb₀))
  let t₀ := max a₀ T
  have ht₀ : a₀ ≤ t₀ := le_max_left _ _
  have hHb (a : ℝ) (ha : t₀ < a) : sourceScheduleScale h δ a ≤ b :=
    (hT a ((le_max_right a₀ T).trans ha.le)).le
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
    have hbasez := hbase (z.1 • rate) z ⟨ht₀.trans_lt ha, hz.2⟩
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
  exact ⟨t₀, ht₀, graph, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Choose the normalized odd-power oscillator before supplying the graph and
wave corrections. The leading value in the resulting trial is the same oscillator
used to form the actual smoothed wave. -/
theorem exists_normalized_regular_graph_trial_of_smoothed_coefficients
    {p : ℕ} (hp : Odd p) (hp₁ : 1 < p)
    (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (Qθ : W →L[ℝ] ℝ) (hangle : ∀ q, Qθ (Q q) = q.1.2)
    {base : G → ℝ} {h δ a₀ R ε w M : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hR : 1 < R) (hε : 0 < ε) (hw : 0 < w)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ j ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j base y‖ ≤ B)
    (hbase : ∀ (η : E) z, z ∈ Ioi a₀ ×ˢ ball (0 : Space) R →
      (let u := gradient (fun y ↦ base (L (η, (z.1, y)))) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - z.1) • rate, q))) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - z.1) • rate, q))) z ≤ M) :
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ θ, HasDerivAt P (v θ) θ) ∧ (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Function.Even P ∧ Function.Antiperiodic P Real.pi ∧
      IsLeast {τ : ℝ | 0 < τ ∧ Periodic P τ} (2 * Real.pi) ∧
      ∀ (corr : ℕ → G → ℝ) (wave : ℕ → W → ℝ),
        (∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i)) →
        (∀ i ∈ Finset.Icc 2 199, ∀ j ≤ 300, ∃ B : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ j (corr i) y‖ ≤ B) →
        (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i)) →
        (∀ i ∈ Finset.Icc 2 200, ∀ j ≤ 200, ∃ B : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ j (wave i) y‖ ≤ B) →
        ∃ t₀ ≥ a₀, ∃ graph : RegularGraphTrial h δ t₀,
          graph.r = R ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧ graph.wMax = max w M + 1 ∧
          graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
            ((z.1 • rate, acousticScale h δ z.1), z)) ∧
          graph.V = graphTrialSmoothedProfile Q (P ∘ Qθ) wave ∘ graphTrialClock rate h δ ∧
          graph.P = P ∧ graph.τ = 2 * Real.pi := by
  obtain ⟨P, v, hP, hv, hP₀, hv₀, hP', hv', heven, hanti, hleast, hPB⟩ :=
    exists_normalized_oscillator hp hp₁
  exact ⟨P, v, hP, hv, hP₀, hv₀, hP', hv', heven, hanti, hleast, fun corr wave hc hcB hV hVB ↦
    exists_regular_graph_trial_of_smoothed_coefficients rate L Q hh hδ hR hε hw
      (corr := corr) (wave := wave) hb hbB hc hcB hbase (hP.comp Qθ.contDiff)
      (fun q ↦ congrArg P (hangle q)) hleast.1.1 hleast.1.2 hP₀ hP₀.le hPB hV hVB⟩

end Construction

end NLW
