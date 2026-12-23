module

public import NLW.Acoustic.GraphTrialEvaluatedJets
public import NLW.Acoustic.GraphTrialAllMetricJets
public import NLW.Scalar.LevelGapRealizedPotential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Spatial jets of the realized graph trial potential

The wave quotient has a uniform spatial reserve even after evaluating the
fast angle, which is constant on each spatial slice. This does not give a
reserve for derivatives in actual graph time.
-/

public section

namespace NLW

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

local notation "ST" => ℝ × Space

private theorem norm_iteratedFDeriv_trial_affine_le
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℝ} (hf : ContDiff ℝ ∞ f) (L : Space →L[ℝ] Y) (b : Y) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (b + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (b + L x)‖ * ‖L‖ ^ n := by
  have h := L.iteratedFDeriv_comp_right
    (f := fun y ↦ f (b + y)) (hf.comp (contDiff_const.add contDiff_id)) x (by simp : (n : ℕ∞ω) ≤ ∞)
  rw [show (fun y ↦ f (b + L y)) = (fun y ↦ f (b + y)) ∘ L from rfl, h]
  change ‖(iteratedFDeriv ℝ n (fun y ↦ f (b + y)) (L x)).compContinuousLinearMap
    (fun _ ↦ L)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (b + L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

section Wave

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureTheory.MeasureSpace Y] [BorelSpace Y]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure Y)]

/-- Section 6.6, proof of Proposition 2.1: smoothing gives all spatial jets of the normalized wave
correction, with a reserve of 200, uniformly in the initial scale. -/
theorem exists_graph_trial_wave_quotient_spatial_growth
    (rate : E) (Q : (E × ℝ) × ST →L[ℝ] Y) (δ : ℝ)
    {Pwave : Y → ℝ} {P : ℝ → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Q q) = P q.1.2)
    (hw : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwb : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let e (h : ℝ) (z : ST) :=
      ((graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ) z -
        P (acousticFastPhase h δ z.1)) / sourceScheduleScale h δ z.1 ^ 2
    (∀ h > 0, ∀ a, ContDiff ℝ ∞ (fun y ↦ e h (a, y))) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ a x, sourceScheduleScale h δ a ≤ 1 →
      ‖iteratedFDeriv ℝ n (fun y ↦ e h (a, y)) x‖ ≤
        C * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - 200) := by
  intro e
  let H := fun h a ↦ sourceScheduleScale h δ a
  let L : Space →L[ℝ] Y := Q.comp ((ContinuousLinearMap.inr ℝ (E × ℝ) ST).comp
    (ContinuousLinearMap.inr ℝ ℝ Space))
  let b := fun h a ↦ Q ((a • rate, acousticFastPhase h δ a), (a, 0))
  have hpos (h : ℝ) (hh : 0 < h) (a : ℝ) : 0 < H h a := mul_pos hh (Real.exp_pos _)
  have herr (h : ℝ) (hh : 0 < h) (a : ℝ) : (fun x : Space ↦ e h (a, x)) =
      fun x ↦ trialSmoothedWaveQuotient wave (H h a) (b h a + L x) := by
    funext x
    let q : (E × ℝ) × ST := ((a • rate, acousticFastPhase h δ a), (a, x))
    change (trialSmoothedWave Pwave wave (H h a) (Q q) - P q.1.2) / H h a ^ 2 = _
    rw [← hangle q, trialSmoothedWave_sub_div Pwave wave (hpos h hh a)]
    congr 1
    change Q q = Q ((a • rate, acousticFastPhase h δ a), (a, 0)) + Q ((0, 0), (0, x))
    rw [← Q.map_add]
    simp [q]
  have hslice (h : ℝ) (hh : 0 < h) (a : ℝ) :
      ContDiff ℝ ∞ (trialSmoothedWaveQuotient wave (H h a)) := by
    have hs := contDiffOn_trialSmoothedSum (Finset.Icc 2 200) (fun i ↦ i - 2) wave
      (fun i hi ↦ (hw i hi).continuous)
    rw [← contDiffOn_univ]
    exact hs.comp (f := fun y : Y ↦ (H h a, y)) (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hy ↦ ⟨hpos h hh a, hy⟩)
  refine ⟨fun h hh a ↦ ?_, fun n ↦ ?_⟩
  · rw [herr h hh a]
    exact (hslice h hh a).comp (contDiff_const.add L.contDiff)
  · obtain ⟨B, hB, hb⟩ := exists_trialSmoothedWaveQuotient_bound_200 wave (n - 200) hw hwb
    refine ⟨B * ‖L‖ ^ n, mul_nonneg hB (pow_nonneg (norm_nonneg _) _), fun h hh a x hH ↦ ?_⟩
    have hj : 0 + min n 200 ≤ 200 := by omega
    have hb' := hb 0 (min n 200) hj (H h a) ⟨hpos h hh a, hH⟩ (b h a + L x)
    rw [show n - 200 + min n 200 = n by omega] at hb'
    simp only [Function.iterate_zero, id_eq] at hb'
    rw [herr h hh a]
    change _ ≤ B * ‖L‖ ^ n * (H h a ^ (-1 / 2 : ℝ)) ^ (n - 200)
    rw [← Real.rpow_mul_natCast (hpos h hh a).le,
      show (-1 / 2 : ℝ) * (↑(n - 200) : ℝ) = -(↑(n - 200) : ℝ) / 2 by ring,
      mul_right_comm]
    exact (norm_iteratedFDeriv_trial_affine_le (hslice h hh a) L (b h a) n x).trans
      (mul_le_mul_of_nonneg_right hb' (pow_nonneg (norm_nonneg _) _))

end Wave

private theorem trial_scale_ge_one {H : ℝ} (hp : 0 < H) (hH : H ≤ 1) :
    1 ≤ H ^ (-1 / 2 : ℝ) := by
  rw [← Real.rpow_zero H]
  exact Real.rpow_le_rpow_of_exponent_ge hp hH (by norm_num)

private def UniformTrialSliceGrowth {ι : Type*} (ρ : ι → ℝ) (k : ℕ)
    (f : ι → Space → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧
  ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i x, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * ρ i ^ (n - k)

private theorem uniformTrialSliceGrowth_const {ι : Type*} {ρ : ι → ℝ} {k : ℕ}
    (hρ : ∀ i, 1 ≤ ρ i) {v : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) :
    UniformTrialSliceGrowth ρ k (fun i _ ↦ v i) := by
  refine ⟨fun _ ↦ contDiff_const, fun n ↦ ⟨B, hB, fun i x ↦ ?_⟩⟩
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hv i
  | succ n =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
    exact mul_nonneg hB (pow_nonneg (zero_le_one.trans (hρ i)) _)

private theorem uniformTrialSliceGrowth_add {ι : Type*} {ρ : ι → ℝ} {k : ℕ}
    {f g : ι → Space → ℝ} (hf : UniformTrialSliceGrowth ρ k f)
    (hg : UniformTrialSliceGrowth ρ k g) :
    UniformTrialSliceGrowth ρ k (fun i x ↦ f i x + g i x) := by
  refine ⟨fun i ↦ (hf.1 i).add (hg.1 i), fun n ↦ ?_⟩
  obtain ⟨A, hA, ha⟩ := hf.2 n
  obtain ⟨B, hB, hb⟩ := hg.2 n
  refine ⟨A + B, add_nonneg hA hB, fun i x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ n (f i + g i) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.1 i).contDiffAt.of_le (by simp))
    ((hg.1 i).contDiffAt.of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha i x) (hb i x))

private theorem uniformTrialSliceGrowth_mul {ι : Type*} {ρ : ι → ℝ} {k : ℕ}
    (hρ : ∀ i, 1 ≤ ρ i) {f g : ι → Space → ℝ} (hf : UniformTrialSliceGrowth ρ k f)
    (hg : UniformTrialSliceGrowth ρ k g) :
    UniformTrialSliceGrowth ρ k (fun i x ↦ f i x * g i x) := by
  choose A hA ha using hf.2
  choose B hB hb using hg.2
  let D (n : ℕ) := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * A l * B (n - l)
  have hD n : 0 ≤ D n := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA l)) (hB (n - l))
  refine ⟨fun i ↦ (hf.1 i).mul (hg.1 i), fun n ↦ ⟨D n, hD n, fun i x ↦ ?_⟩⟩
  have h := norm_iteratedFDeriv_mul_le (hf.1 i) (hg.1 i) x
    (by simp : (n : ℕ∞ω) ≤ ∞)
  refine h.trans ?_
  simp only [D, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl' : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  calc
    _ ≤ (n.choose l : ℝ) * (A l * ρ i ^ (l - k)) * (B (n - l) * ρ i ^ (n - l - k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha l i x) (Nat.cast_nonneg _)) (hb _ i x)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hA _) (pow_nonneg (zero_le_one.trans (hρ i)) _)))
    _ = (n.choose l : ℝ) * A l * B (n - l) * ρ i ^ ((l - k) + (n - l - k)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ i) (by omega))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _)) (hB _))

private theorem uniformTrialSliceGrowth_power_difference {ι : Type*} {ρ H P : ι → ℝ}
    {k : ℕ} (hρ : ∀ i, 1 ≤ ρ i) (hH : ∀ i, H i ∈ Ioc 0 1)
    {M : ℝ} (hM : 0 ≤ M) (hP : ∀ i, ‖P i‖ ≤ M)
    {e : ι → Space → ℝ} (he : UniformTrialSliceGrowth ρ k e) (m : ℕ) :
    UniformTrialSliceGrowth ρ k (fun i x ↦
      ((P i + H i ^ 2 * e i x) ^ m - P i ^ m) / H i ^ 2) := by
  have hsq := uniformTrialSliceGrowth_const (ρ := ρ) (k := k) (v := fun i ↦ H i ^ 2) hρ zero_le_one
    (fun i ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hH i).1.le (hH i).2)
  have hv := uniformTrialSliceGrowth_add (uniformTrialSliceGrowth_const hρ hM hP)
    (uniformTrialSliceGrowth_mul hρ hsq he)
  induction m with
  | zero =>
    simp only [pow_zero, sub_self, zero_div]
    exact uniformTrialSliceGrowth_const hρ zero_le_one (fun _ ↦ by simp)
  | succ m ih =>
    have hpm := uniformTrialSliceGrowth_const (ρ := ρ) (k := k) (v := fun i ↦ P i ^ m)
      hρ (pow_nonneg hM _) (fun i ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hP i) _)
    have h := uniformTrialSliceGrowth_add (uniformTrialSliceGrowth_mul hρ hv ih)
      (uniformTrialSliceGrowth_mul hρ he hpm)
    refine (show _ = (fun i x ↦ ((P i + H i ^ 2 * e i x) ^ (m + 1) - P i ^ (m + 1)) / H i ^ 2) from ?_) ▸ h
    funext i x
    rw [pow_succ, show P i ^ (m + 1) = P i ^ m * P i from pow_succ _ _]
    field_simp [(hH i).1.ne']
    ring

/-- Proposition 2.1(iv): the unextended potential is jointly smooth on the coefficient cylinder.
Smoothness is local, so a cutoff which is one near any given spatial point suffices. -/
theorem contDiffOn_graph_trial_potential {t₀ R : ℝ}
    (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hH : ContDiffOn ℝ ∞ H (Ioi t₀)) (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hHne : ∀ a > t₀, H a ≠ 0)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    ContDiffOn ℝ ∞ (graphTrialPotential p ψ V H P) (Ioi t₀ ×ˢ ball (0 : Space) R) := by
  intro z hz
  obtain ⟨r, hr, hzr, hrR⟩ : ∃ r : ℝ, 0 < r ∧ z.2 ∈ ball (0 : Space) r ∧ r < R := by
    obtain ⟨r, hl, hu⟩ := exists_between (mem_ball_zero_iff.mp hz.2)
    exact ⟨r, (norm_nonneg _).trans_lt hl, mem_ball_zero_iff.mpr hl, hu⟩
  have hs := contDiffOn_graph_adjoint_extended_potential hr hrR p hψ hV hH hP hHne hw hd
  have he : graphAdjointExtendedPotential t₀ hr hrR p ψ V H P =ᶠ[nhds z]
      graphTrialPotential p ψ V H P := by
    filter_upwards [(isOpen_Ioi.prod isOpen_ball).mem_nhds
      (show z ∈ Ioi t₀ ×ˢ ball (0 : Space) r from ⟨hz.1, hzr⟩)] with y hy
    exact graph_adjoint_extend_eq hy.1 ((graph_source_cutoff_spec hr hrR).2.2.2.2 _
      (ball_subset_closedBall hy.2))
  exact ((hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show z ∈ Ioi t₀ ×ˢ (univ : Set Space) from ⟨hz.1, mem_univ _⟩))).congr_of_eventuallyEq
    he.symm).contDiffWithinAt

section WavePotential

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureTheory.MeasureSpace Y] [BorelSpace Y]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure Y)]

/-- Proposition 2.1(iv): the nonlinear part of the potential has uniform spatial jets (including
orders zero, one and two), with reserve 200. -/
theorem exists_graph_trial_power_difference_spatial_growth
    (rate : E) (Q : (E × ℝ) × ST →L[ℝ] Y) (δ : ℝ) (m : ℕ)
    {Pwave : Y → ℝ} {P : ℝ → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Q q) = P q.1.2) {M : ℝ} (hM : 0 ≤ M) (hP : ∀ t, ‖P t‖ ≤ M)
    (hw : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwb : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let H := fun h a ↦ sourceScheduleScale h δ a
    let V := fun h ↦ graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ a x, H h a ≤ 1 →
      ‖iteratedFDeriv ℝ n (fun y ↦ (V h (a, y) ^ m - P (acousticFastPhase h δ a) ^ m) /
        H h a ^ 2) x‖ ≤ C * (H h a ^ (-1 / 2 : ℝ)) ^ (n - 200) := by
  intro H V
  let I := {q : ℝ × ℝ // 0 < q.1 ∧ H q.1 q.2 ≤ 1}
  let S (i : I) := H i.val.1 i.val.2
  let L (i : I) := P (acousticFastPhase i.val.1 δ i.val.2)
  let ρ (i : I) := S i ^ (-1 / 2 : ℝ)
  let e (i : I) (y : Space) := (V i.val.1 (i.val.2, y) - L i) / S i ^ 2
  have hs (i : I) : S i ∈ Ioc 0 1 := ⟨mul_pos i.property.1 (Real.exp_pos _), i.property.2⟩
  obtain ⟨he, hb⟩ := exists_graph_trial_wave_quotient_spatial_growth rate Q δ hangle hw hwb
  have hE : UniformTrialSliceGrowth ρ 200 e := by
    refine ⟨fun i ↦ he i.val.1 i.property.1 i.val.2, fun n ↦ ?_⟩
    obtain ⟨C, hC, hcb⟩ := hb n
    exact ⟨C, hC, fun i x ↦ hcb i.val.1 i.property.1 i.val.2 x i.property.2⟩
  have hV (i : I) (x : Space) : L i + S i ^ 2 * e i x = V i.val.1 (i.val.2, x) := by
    dsimp only [e]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (hs i).1.ne'), add_sub_cancel]
  have h := uniformTrialSliceGrowth_power_difference (ρ := ρ) (H := S) (P := L)
    (fun i ↦ trial_scale_ge_one (hs i).1 (hs i).2) hs hM (fun i ↦ hP _) hE m
  intro n
  obtain ⟨C, hC, hc⟩ := h.2 n
  refine ⟨C, hC, fun h hh a x ha ↦ ?_⟩
  have hc' := hc (⟨(h, a), hh, ha⟩ : I) x
  simp only [hV] at hc'
  exact hc'

/-- Proposition 2.1(iv): the spatial reserve of the geometric term is the only quantitative input
still needed after evaluating the smoothed wave. -/
theorem exists_graph_trial_potential_spatial_growth_of_geometry
    (rate : E) (Q : (E × ℝ) × ST →L[ℝ] Y) (δ : ℝ) (p : ℕ)
    {Pwave : Y → ℝ} {P : ℝ → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Q q) = P q.1.2) {M : ℝ} (hM : 0 ≤ M) (hP : ∀ t, ‖P t‖ ≤ M)
    (hw : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwb : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B)
    {t₀ R h₀ : ℝ} {ψ : ℝ → ST → ℝ}
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ h ∈ Ioo (0 : ℝ) h₀, ContDiffOn ℝ ∞ (ψ h) (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hslope : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      0 < phaseGraphSlope 1 (ψ h) z)
    (hrad : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      0 < physicalGraphRadicand (ψ h) z) :
    let H := fun h a ↦ sourceScheduleScale h δ a
    let geo (h : ℝ) (z : ST) := graphTrialPotential 0 (ψ h) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) z
    (∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ geo h (a, y)) x‖ ≤ C * (H h a ^ (-1 / 2 : ℝ)) ^ (n - 2)) →
    let V := fun h ↦ graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential p (ψ h) (V h) (H h)
        (P ∘ acousticFastPhase h δ) (a, y)) x‖ ≤ C * (H h a ^ (-1 / 2 : ℝ)) ^ (n - 2) := by
  intro H geo hgeo V n
  obtain ⟨A, hA, ha⟩ := hgeo n
  obtain ⟨B, hB, hb⟩ := exists_graph_trial_power_difference_spatial_growth rate Q δ (p - 1)
    hangle hM hP hw hwb n
  obtain ⟨he, _⟩ := exists_graph_trial_wave_quotient_spatial_growth rate Q δ hangle hw hwb
  refine ⟨A + (p : ℝ) * B, add_nonneg hA (mul_nonneg (Nat.cast_nonneg _) hB), fun h hh a hat x hx ↦ ?_⟩
  let P₀ := P ∘ acousticFastPhase h δ
  let Q₀ : Space → ℝ := fun y ↦ (V h (a, y) ^ (p - 1) - P₀ a ^ (p - 1)) / H h a ^ 2
  have hpos : 0 < H h a := mul_pos hh.1 (Real.exp_pos _)
  have hsV : ContDiff ℝ ∞ (fun y ↦ V h (a, y)) := by
    have heq : (fun y ↦ V h (a, y)) = fun y ↦ H h a ^ 2 *
        ((V h (a, y) - P₀ a) / H h a ^ 2) + P₀ a := by
      funext y
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hpos.ne'), sub_add_cancel]
    rw [heq]
    exact (contDiff_const.mul (he h hh.1 a)).add contDiff_const
  have hQ : ContDiff ℝ ∞ Q₀ := ((hsV.pow _).sub contDiff_const).div_const _
  have hG : ContDiffAt ℝ ∞ (fun y ↦ geo h (a, y)) x := by
    have hs := contDiffOn_graph_trial_potential 0 (V := fun _ ↦ 0) (P := fun _ ↦ 0)
      (hf h hh) contDiff_const.contDiffOn
      (contDiff_const (c := (1 : ℝ))).contDiffOn contDiff_const.contDiffOn
      (fun _ _ ↦ one_ne_zero) (hslope h hh) (hrad h hh)
    have hs' := hs.comp (s := ball (0 : Space) R) (f := fun y : Space ↦ (a, y))
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy ↦ ⟨hat, hy⟩)
    exact hs'.contDiffAt (isOpen_ball.mem_nhds hx)
  have heq : (fun y ↦ graphTrialPotential p (ψ h) (V h) (H h) P₀ (a, y)) =
      (fun y ↦ geo h (a, y)) + (p : ℝ) • Q₀ := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Q₀, geo, graph_trial_potential_eq,
      ← graph_trial_power_difference_factor, Nat.cast_zero, zero_mul, add_zero]
  let ρ := H h a ^ (-1 / 2 : ℝ)
  have hbound : ‖iteratedFDeriv ℝ n Q₀ x‖ ≤ B * ρ ^ (n - 2) :=
    (hb h hh.1 a x (hscale h hh a hat)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (trial_scale_ge_one hpos (hscale h hh a hat)) (by omega : n - 200 ≤ n - 2)) hB)
  change ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential p (ψ h) (V h) (H h) P₀ (a, y)) x‖ ≤ _
  have hQ' : ContDiff ℝ ∞ ((p : ℝ) • Q₀) := contDiff_const.smul hQ
  rw [heq, iteratedFDeriv_add_apply (hG.of_le (by simp))
    (hQ'.contDiffAt.of_le (by simp)),
    show (p : ℝ) • Q₀ = (fun y ↦ (p : ℝ) • Q₀ y) from rfl,
    iteratedFDeriv_const_smul_apply' (hQ.contDiffAt.of_le (by simp)), add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add (ha h hh a hat x hx) ?_)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

end WavePotential

private theorem trial_scale_retract_le {h δ t₀ η : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) (hη : 0 < η) {a : ℝ} (ha : 0 ≤ a) :
    sourceScheduleScale h δ (graphCoefficientTime t₀ η a) ^ (-1 / 2 : ℝ) ≤
      Real.exp (δ * max 0 (t₀ + η) / 2) * sourceScheduleScale h δ a ^ (-1 / 2 : ℝ) := by
  have he (b : ℝ) : sourceScheduleScale h δ b ^ (-1 / 2 : ℝ) =
      h ^ (-1 / 2 : ℝ) * Real.exp (δ * b / 2) := by
    change (h * Real.exp (-δ * b)) ^ (-1 / 2 : ℝ) = _
    rw [Real.mul_rpow hh.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have hj : graphCoefficientTime t₀ η a ≤ a + max 0 (t₀ + η) := by
    unfold graphCoefficientTime
    by_cases hp : 0 ≤ a - t₀ - η
    · have hmul := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one
        ((a - t₀ - η) / η)) hp
      rw [mul_one] at hmul
      linarith only [hmul, le_max_left 0 (t₀ + η)]
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hη.le), mul_zero, add_zero]
      linarith only [ha, le_max_right 0 (t₀ + η)]
  rw [he, he, mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.rpow_nonneg hh.le _)
  linarith only [mul_le_mul_of_nonneg_left hj hδ]

/-- Section 9.1, extension of the coefficients: spatial localization and time retraction preserve
the spatial reserve. The time retraction is held fixed in the slice, so no quantitative time
derivative bounds are used. -/
theorem exists_graph_global_potential_spatial_growth
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} (p k : ℕ)
    {ψ V : ι → ST → ℝ} {H P : ι → ℝ → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ) (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (graphTrialPotential p (ψ i) (V i) (H i) (P i))
      (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential p (ψ i) (V i) (H i) (P i) (a, y)) x‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - k)) :
    (∀ i, ContDiff ℝ ∞ (graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (H i) (P i))) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, 0 ≤ a →
      ‖iteratedFDeriv ℝ n (fun y ↦ graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (H i) (P i) (a, y)) x‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - k) := by
  let χ := graphSourceCutoff hr hrR
  let f i := graphTrialPotential p (ψ i) (V i) (H i) (P i)
  let M := Real.exp (δ * max 0 (t₀ + η) / 2)
  let ρ i a := sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)
  obtain ⟨hχ, hχc, hχR, _, _⟩ := graph_source_cutoff_spec hr hrR
  obtain ⟨D, hD₀, hD⟩ := exists_graph_source_cutoff_derivative_bounds hχ hχc
  choose C hC hCb using hb
  let A (n : ℕ) := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * D l * C (n - l)
  have hA (n : ℕ) : 0 ≤ A n := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ l)) (hC (n - l))
  refine ⟨fun i ↦ contDiff_graph_coefficient_time_extend hη
    (contDiffOn_graphAdjointExtend 0 hχ hχR (hf i)), fun n ↦ ?_⟩
  refine ⟨A n * M ^ (n - k), mul_nonneg (hA n) (pow_nonneg (Real.exp_pos _).le _),
    fun i a x ha ↦ ?_⟩
  let b := graphCoefficientTime t₀ η a
  have hb₀ : t₀ < b := lt_graph_coefficient_time hη _
  have hρ : 1 ≤ ρ i b := trial_scale_ge_one (mul_pos (hh i) (Real.exp_pos _)) (hscale i b hb₀)
  have hB (j : ℕ) (hj : j ≤ n) (y : Space) (hy : y ∈ ball (0 : Space) R) :
      ‖iteratedFDeriv ℝ j (fun y ↦ f i (b, y)) y‖ ≤ C j * ρ i b ^ (n - k) :=
    (hCb j i b y hb₀ hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hρ (Nat.sub_le_sub_right hj k)) (hC j))
  have hcut := norm_iteratedFDeriv_graphSourceExtend_le n hχ hχR (hf i) hb₀ hD
    (B := fun j ↦ C j * ρ i b ^ (n - k))
    (fun j _ ↦ mul_nonneg (hC j) (pow_nonneg (zero_le_one.trans hρ) _)) hB x
  have he : (fun y ↦ graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (H i) (P i) (a, y)) =
      graphSourceExtend t₀ χ (f i) b := by
    funext y
    simp only [graphGlobalPotential, graphCoefficientTimeExtend, graphAdjointExtendedPotential,
      graphAdjointExtend, zero_add, sub_zero, b, χ, f]
  rw [he]
  have hcut' : ‖iteratedFDeriv ℝ n (graphSourceExtend t₀ χ (f i) b) x‖ ≤ A n * ρ i b ^ (n - k) := by
    simpa only [A, Finset.sum_mul, mul_assoc] using hcut
  refine hcut'.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hρ)
    (trial_scale_retract_le (hh i) hδ hη ha) _) (hA n)

section Phase

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

private theorem trial_directional_jet_le {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : ST) (n : ℕ) (z : ST) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f y v) z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f z‖ := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have hd := hf.fderiv_right (m := ∞) (by simp)
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) z‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv]
  exact (L.norm_iteratedFDeriv_comp_left hd.contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_right (L.opNorm_le_bound (norm_nonneg _) fun A ↦ by
      change ‖A v‖ ≤ ‖v‖ * ‖A‖
      rw [mul_comm]
      exact A.le_opNorm v) (norm_nonneg _))

/-- The third graph jet in three fixed directions retains reserve two when the smoothed phase has
reserve five. Unlike the wave correction, this is an actual joint estimate. -/
theorem exists_graph_trial_third_jet_joint_growth
    (rate : E) (δ : ℝ) (L : E × ST →L[ℝ] G) (u v w : ST) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (5 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 5, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ B) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    let J := fun h z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun q ↦ fderiv ℝ (ψ h) q u) y v) z w
    (∀ h > 0, ContDiff ℝ ∞ (J h)) ∧ ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ a x,
      sourceScheduleScale h δ a ≤ 1 →
      ‖iteratedFDeriv ℝ n (J h) (a, x)‖ ≤
        C * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) := by
  intro ψ J
  obtain ⟨hs, hg⟩ := exists_graph_trial_uniform_joint_growth rate δ L 5 hf hbd
  have hd {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (d : ST) :
      ContDiff ℝ ∞ (fun z ↦ fderiv ℝ f z d) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨fun h hh ↦ hd (hd (hd (hs h hh) u) v) w, fun n ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := hg (n + 3)
  refine ⟨‖w‖ * (‖v‖ * (‖u‖ * C)), by positivity, fun h hh a x ha ↦ ?_⟩
  have h1 := trial_directional_jet_le (hd (hd (hs h hh) u) v) w n (a, x)
  have h2 := trial_directional_jet_le (hd (hs h hh) u) v (n + 1) (a, x)
  have h3 := trial_directional_jet_le (hs h hh) u (n + 1 + 1) (a, x)
  have h4 := hc h hh a x ha
  rw [show n + 3 - 5 = n - 2 by omega] at h4
  exact (h1.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
      (norm_nonneg _))) (norm_nonneg _))).trans_eq (by simp only [mul_assoc])

end Phase

/-- Section 9.2: a spatial-only alternative to the joint-growth input for the level-gap potential
moments. In particular it requires no uniform actual-time derivative bound on the potential. -/
theorem exists_graph_global_potential_moment_budgets_of_spatial_growth
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} (p : ℕ) {ψ V : ι → ST → ℝ}
    {H P : ι → ℝ → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ) (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (graphTrialPotential p (ψ i) (V i) (H i) (P i))
      (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential p (ψ i) (V i) (H i) (P i) (a, y)) x‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 2))
    {Lc : ℝ} (hLc : 0 ≤ Lc) :
    ∃ L₁ : ℝ, ∃ D₁ : ℕ → ℝ, 0 ≤ L₁ ∧ (∀ n, 0 ≤ D₁ n) ∧
      ∀ i a, 0 ≤ a → sourceScheduleScale (h i) δ a ≤ 1 →
      ∀ (m : SchwartzMap Space ℂ) (c : ℂ),
      (∀ y, m y = (graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (H i) (P i) (a, y) : ℂ)) →
      ‖c‖ ≤ Lc →
      let m₀ (z : Space) := if z = 0 then c else (𝓕 m : SchwartzMap Space ℂ) z
      let μ := (MeasureTheory.volume + MeasureTheory.Measure.dirac (0 : Space))
      (∫ z, ‖m₀ z‖ ∂μ) ≤ L₁ ∧
      ∀ N : ℕ, let n := 4 * (N + 3) + 8
        (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂μ) ≤
          D₁ N * sourceScheduleScale (h i) δ a ^ (-((n : ℝ) + 4) / 2) := by
  obtain ⟨hs, hg⟩ := exists_graph_global_potential_spatial_growth p 2 hη hr hrR hδ hh hscale hf hb
  choose C hC hc using hg
  let B := max (C 0) (C 2)
  obtain ⟨L₁, D₁, hL, hD, hmom⟩ := exists_uniform_graph_global_potential_moment_budgets
    (t₀ := t₀) (η := η) hr hrR p (L := B) ((hC 0).trans (le_max_left _ _)) hLc hC
  refine ⟨L₁, D₁, hL, hD, fun i a ha hH m c hmc hcb ↦ ?_⟩
  refine hmom (ψ i) (V i) (H i) (P i) a (mul_pos (hh i) (Real.exp_pos _)) hH
    ((hs i).comp (contDiff_const.prodMk contDiff_id)) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun n x ↦ ?_) m c hmc hcb
  · have h0 := hc 0 i a x ha
    simp only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] at h0
    exact h0.trans (le_max_left _ _)
  · have h2 := hc 2 i a x ha
    simp only [Nat.sub_self, pow_zero, mul_one] at h2
    exact h2.trans (le_max_right _ _)
  · exact (hc n i a x ha).trans (mul_le_mul_of_nonneg_left
      (scale_pow_sub_two_le (mul_pos (hh i) (Real.exp_pos _)) hH n) (hC n))

/-- Even a smooth bounded periodic dependence on the fast angle can have
unbounded actual-time first derivatives at a fixed time as the scale varies. -/
theorem not_exists_uniform_fast_angle_sine_deriv_bound :
    ¬ ∃ C : ℝ, ∀ h ∈ Ioc (0 : ℝ) 1,
      ‖deriv (fun a ↦ Real.sin (Real.exp a / h)) 0‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1 / (2 * Real.pi))
  let d := (n : ℝ) * (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hd : max C 1 < d := (div_lt_iff₀ hp).mp hn
  have hd₁ : 1 < d := (le_max_right _ _).trans_lt hd
  have hd₀ : 0 < d := zero_lt_one.trans hd₁
  let h := d⁻¹
  have hh : h ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hd₀, inv_le_one_of_one_le₀ hd₁.le⟩
  have hder := ((Real.hasDerivAt_exp 0).div_const h).sin
  have hvalue : deriv (fun a ↦ Real.sin (Real.exp a / h)) 0 = d := by
    rw [hder.deriv, Real.exp_zero, show (1 : ℝ) / h = d by simp [h],
      show Real.cos d = 1 from Real.cos_nat_mul_two_pi n, one_mul]
  have hb := hC h hh
  rw [hvalue, Real.norm_of_nonneg hd₀.le] at hb
  exact (not_lt_of_ge hb) ((le_max_left _ _).trans_lt hd)

/-- The graph formula itself retains a fast-angle mode: adding an order-two
wave correction can make the first actual-time derivative of the potential
increment unbounded. No assertion about the correction recursion is used. -/
theorem not_exists_uniform_trial_potential_increment_time_deriv_bound (ψ : ST → ℝ) :
    let H (h : ℝ) := sourceScheduleScale h 1
    let V (h : ℝ) (z : ST) := H h z.1 ^ 2 * Real.sin (Real.exp z.1 / h)
    ¬ ∃ C : ℝ, ∀ h ∈ Ioc (0 : ℝ) 1,
      ‖deriv (fun a ↦ graphTrialPotential 2 ψ (V h) (H h) (fun _ ↦ 0) (a, 0) -
        graphTrialPotential 2 ψ (fun _ ↦ 0) (H h) (fun _ ↦ 0) (a, 0)) 0‖ ≤ C := by
  intro H V hbad
  obtain ⟨C, hb⟩ := hbad
  apply not_exists_uniform_fast_angle_sine_deriv_bound
  refine ⟨C / 2, fun h hh ↦ ?_⟩
  have he : (fun a ↦ graphTrialPotential 2 ψ (V h) (H h) (fun _ ↦ 0) (a, 0) -
      graphTrialPotential 2 ψ (fun _ ↦ 0) (H h) (fun _ ↦ 0) (a, 0)) =
      fun a ↦ 2 * Real.sin (Real.exp a / h) := by
    funext a
    have hp : 0 < H h a := mul_pos hh.1 (Real.exp_pos _)
    rw [graph_trial_potential_eq, graph_trial_potential_eq]
    simp only [← graph_trial_power_difference_factor]
    norm_num [V, mul_div_cancel_left₀, (pow_pos hp 2).ne']
  have hc := hb h hh
  rw [he, deriv_const_mul_field, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hc
  exact (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by rwa [mul_comm])

end NLW
