module

public import NLW.Acoustic.GraphTrialJoinInputs
public import NLW.Acoustic.GraphTrialUniformMetric
public import NLW.Acoustic.GraphJoinReservedJets
public import NLW.Scalar.LevelScheduleBadOutput

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All-order derivative bounds for the extended trial metric -/

public section

namespace NLW

open Function Filter Metric Set MeasureTheory
open scoped ContDiff Topology

local notation "ST" => ℝ × Space

private theorem norm_iteratedFDeriv_affine_le
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Y → Z} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] Y) (b : Y) (n : ℕ) (x : X) :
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

private theorem scale_pow {H : ℝ} (hH : 0 < H) (j : ℕ) :
    (H ^ (-1 / 2 : ℝ)) ^ j = H ^ (-(j : ℝ) / 2) := by
  rw [← Real.rpow_mul_natCast hH.le]
  congr 1
  ring

private theorem scale_ge_one {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) :
    1 ≤ H ^ (-1 / 2 : ℝ) := by
  rw [← Real.rpow_zero H]
  exact Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2 (by norm_num)

private theorem contDiffOn_trialLogDerivative_iterate {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) :
    ContDiffOn ℝ ∞ ((trialLogDerivative^[j]) f) (Ioi 0) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_id.contDiffOn.mul (ih.deriv_of_isOpen isOpen_Ioi (by simp))

private theorem iteratedDeriv_trial_exp {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s ↦ f (Real.exp s)) t = (trialLogDerivative^[j]) f (Real.exp t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply', trialLogDerivative]
    have hd := ((contDiffOn_trialLogDerivative_iterate hf j).contDiffAt
      (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by simp)
    rw [show deriv (fun s ↦ (trialLogDerivative^[j]) f (Real.exp s)) t = _ from
      (hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv]
    ring

section Graph

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

/-- The smoothed graph evaluated on the slow orbit and positive exponential scale is globally
smooth. Reserving `k` coefficient derivatives leaves a scale cost only above order `k`. The constants are uniform in the starting scale. -/
theorem exists_graph_trial_uniform_joint_growth (rate : E) (δ : ℝ)
    (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ} (k : ℕ)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ k (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ k, ∃ B : ℝ, ∀ y,
        ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ B) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    (∀ h > 0, ContDiff ℝ ∞ (ψ h)) ∧ ∀ n : ℕ, ∃ B ≥ (0 : ℝ),
      ∀ h > 0, ∀ a x, sourceScheduleScale h δ a ≤ 1 →
      ‖iteratedFDeriv ℝ n (ψ h) (a, x)‖ ≤
        B * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - k) := by
  classical
  let s := insert 0 (Finset.Icc 2 199)
  let f := trialGraphCoefficient base corr
  let F : ℝ × G → ℝ := fun q ↦ trialSmoothedSum s id f (Real.exp q.1) q.2
  let M : ST →L[ℝ] ℝ × G :=
    ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod (L.comp (graphTrialSlowArgument rate))
  let b (h : ℝ) : ℝ × G := (Real.log h, 0)
  have hsum := contDiffOn_trialSmoothedSum s id f (fun i hi ↦ (hf i hi).continuous)
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro q
    exact (hsum.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (Real.exp q.1, q.2) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨Real.exp_pos _, mem_univ _⟩))).comp
      (f := fun q : ℝ × G ↦ (Real.exp q.1, q.2)) q (contDiffAt_fst.exp.prodMk contDiffAt_snd)
  have he (h : ℝ) (hh : 0 < h) (z : ST) : Real.exp (b h + M z).1 = sourceScheduleScale h δ z.1 := by
    change Real.exp (Real.log h + -δ * z.1) = h * Real.exp (-δ * z.1)
    rw [Real.exp_add, Real.exp_log hh]
  have hψ (h : ℝ) (hh : 0 < h) : (fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)) = fun z ↦ F (b h + M z) := by
    funext z
    change trialSmoothedSum s id f (sourceScheduleScale h δ z.1) (L (z.1 • rate, z)) =
      trialSmoothedSum s id f (Real.exp (b h + M z).1) (0 + L (z.1 • rate, z))
    rw [he h hh, zero_add]
  refine ⟨fun h hh ↦ ?_, fun n ↦ ?_⟩
  · dsimp only
    rw [hψ h hh]
    exact hF.comp (contDiff_const.add M.contDiff)
  · have hmix (l m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x : G,
        ‖iteratedFDeriv ℝ m
          (fun y ↦ (trialLogDerivative^[l]) (fun H ↦ trialSmoothedSum s id f H y) H) x‖ ≤
          C * (H ^ (-1 / 2 : ℝ)) ^ (m - k) := by
      obtain ⟨C, hC, hc⟩ := exists_trialSmoothedSum_growth_bound s id f l (m - k) (min m k)
        (fun i hi ↦ (hf i hi).of_le (by exact_mod_cast min_le_right m k))
        (fun i hi ↦ hbd i hi _ (min_le_right _ _))
      rw [show m - k + min m k = m by omega] at hc
      exact ⟨C, hC, fun H hH x ↦ by rw [scale_pow hH.1]; exact hc H hH x⟩
    choose C hC hc using hmix
    let B := ∑ l ∈ Finset.range (n + 1), C l (n - l)
    have hB : 0 ≤ B := Finset.sum_nonneg (fun l _ ↦ hC l _)
    refine ⟨2 ^ n * B * ‖M‖ ^ n, by positivity, fun h hh a x hHa₀ ↦ ?_⟩
    let H := sourceScheduleScale h δ a
    let ρ := H ^ (-1 / 2 : ℝ)
    have hHa : H ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hh (Real.exp_pos _), hHa₀⟩
    have hslice (y : G) : ContDiffOn ℝ ∞ (fun H ↦ trialSmoothedSum s id f H y) (Ioi 0) :=
      hsum.comp (f := fun H : ℝ ↦ (H, y)) (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ ht ↦ ⟨ht, mem_univ _⟩)
    have hprod : ‖iteratedFDeriv ℝ n F (b h + M (a, x))‖ ≤ 2 ^ n * (B * ρ ^ (n - k)) := by
      refine norm_iteratedFDeriv_logScale_prod_le hF (t := (b h + M (a, x)).1)
        (x := (b h + M (a, x)).2) (B := B * ρ ^ (n - k))
        (mul_nonneg hB (pow_nonneg (Real.rpow_nonneg hHa.1.le _) _)) ?_
      intro l m hlm
      simp_rw [show ∀ y : G, iteratedDeriv l (fun t ↦ F (t, y)) (b h + M (a, x)).1 =
          (trialLogDerivative^[l]) (fun H ↦ trialSmoothedSum s id f H y) H from fun y ↦
        (iteratedDeriv_trial_exp (hslice y) l _).trans (congrArg _ (he h hh (a, x)))]
      refine (hc l m H hHa _).trans (mul_le_mul ?_ ?_ (pow_nonneg (Real.rpow_nonneg hHa.1.le _) _) hB)
      · rw [show m = n - l by omega]
        exact Finset.single_le_sum (fun l _ ↦ hC l _) (Finset.mem_range.mpr (by omega))
      · exact pow_le_pow_right₀ (scale_ge_one hHa) (by omega)
    dsimp only
    rw [hψ h hh]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n F (b h + M (a, x))‖ * ‖M‖ ^ n :=
        norm_iteratedFDeriv_affine_le hF M (b h) n (a, x)
      _ ≤ (2 ^ n * (B * ρ ^ (n - k))) * ‖M‖ ^ n :=
        mul_le_mul_of_nonneg_right hprod (pow_nonneg (norm_nonneg M) _)
      _ = (2 ^ n * B * ‖M‖ ^ n) * ρ ^ (n - k) := by ring

end Graph

section Estimates

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem exists_compact_jet_bound {K : Set Y} (hK : IsCompact K) {g : Y → Z}
    (hg : ContDiff ℝ ∞ g) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ n ≤ N, ∀ y ∈ K, ‖iteratedFDeriv ℝ n g y‖ ≤ C := by
  classical
  have hb (n : ℕ) : ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ n g y‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image
      (hg.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).norm.continuousOn
    exact ⟨C, fun y hy ↦ hC (mem_image_of_mem _ hy)⟩
  choose C hC using hb
  let B := 1 + ∑ i ∈ Finset.range (N + 1), max 0 (C i)
  refine ⟨B, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ le_max_left _ _), ?_⟩
  intro n hn y hy
  exact (hC n y hy).trans ((le_max_right _ _).trans
    ((Finset.single_le_sum (fun i _ ↦ le_max_left 0 (C i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left zero_le_one)))

private theorem norm_iteratedFDeriv_linear_le (L : X →L[ℝ] Y) {n : ℕ}
    (hn : 1 ≤ n) (x : X) : ‖iteratedFDeriv ℝ n L x‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  cases j with
  | zero => rw [norm_iteratedFDeriv_one, L.fderiv]
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (L : X → Y) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem norm_iteratedFDeriv_const_le (z : Z) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun _ : X ↦ z) x‖ ≤ ‖z‖ := by
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact norm_nonneg _

private theorem norm_iteratedFDeriv_prod_le_max {f : X → Y} {g : X → Z}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun u ↦ (f u, g u)) x‖ ≤
      max ‖iteratedFDeriv ℝ n f x‖ ‖iteratedFDeriv ℝ n g x‖ := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod]

private theorem exists_time_map_jet_bound {t₀ η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ n, 1 ≤ n → n ≤ N → ∀ z : ST,
      ‖iteratedFDeriv ℝ n (fun q : ST ↦ (graphCoefficientTime t₀ η q.1, q.2)) z‖ ≤ D := by
  let τ := graphCoefficientTime t₀ η
  have hτ : ContDiff ℝ ∞ τ := contDiff_graph_coefficient_time t₀ η
  obtain ⟨C, hC, hb⟩ := exists_compact_jet_bound
    (isCompact_Icc (a := t₀ + η) (b := t₀ + 2 * η)) hτ N
  let L := ContinuousLinearMap.fst ℝ ℝ Space
  let R := ContinuousLinearMap.snd ℝ ℝ Space
  let D := max (C * max 1 ‖L‖ ^ N) (max 1 ‖R‖)
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hτb (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (a : ℝ) :
      ‖iteratedFDeriv ℝ n τ a‖ ≤ C := by
    rcases lt_trichotomy a (t₀ + η) with ha | ha | ha
    · have he : τ =ᶠ[𝓝 a] fun _ ↦ t₀ + η := by
        filter_upwards [Iio_mem_nhds ha] with b hb
        have hn' : b - t₀ - η ≤ 0 := by
          change b < t₀ + η at hb
          linarith only [hb]
        simp only [τ, graphCoefficientTime,
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn' hη.le),
          mul_zero, add_zero]
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne (Nat.ne_of_gt hn),
        Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hC
    · exact hb n hnN a ⟨ha.ge, by linarith only [ha, hη]⟩
    · by_cases ha' : a ≤ t₀ + 2 * η
      · exact hb n hnN a ⟨ha.le, ha'⟩
      · have he : τ =ᶠ[𝓝 a] fun x ↦ x := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge ha')] with b hb
          exact graph_coefficient_time_eq hη hb.le
        rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
        exact (norm_iteratedFDeriv_linear_le (ContinuousLinearMap.id ℝ ℝ) hn a).trans
          ((ContinuousLinearMap.norm_id_le).trans hC)
  refine ⟨D, hD, fun n hn hnN z ↦ ?_⟩
  refine (norm_iteratedFDeriv_prod_le_max (hτ.comp L.contDiff) R.contDiff n z).trans (max_le ?_ ?_)
  · change ‖iteratedFDeriv ℝ n (τ ∘ L) z‖ ≤ D
    rw [L.iteratedFDeriv_comp_right hτ z (by simp)]
    refine ((iteratedFDeriv ℝ n τ (L z)).norm_compContinuousLinearMap_le
      (fun _ ↦ L)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine le_trans ?_ (le_max_left _ _)
    apply mul_le_mul (hτb n hn hnN (L z)) _ (pow_nonneg (norm_nonneg _) _) (zero_le_one.trans hC)
    exact (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) n).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖L‖) hnN)
  · exact (norm_iteratedFDeriv_linear_le R hn z).trans ((le_max_right _ _).trans (le_max_right _ _))

end Estimates


private theorem sum_sub_le {ι : Type*} (s : Finset ι) (b : ι → ℕ) (r : ℕ) :
    (∑ i ∈ s, (b i - r)) ≤ (∑ i ∈ s, b i) - r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    omega

private theorem norm_iteratedFDeriv_comp_reserved_le
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : Y → Z} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n r : ℕ) (x : X) {ρ C D : ℝ} (hρ : 1 ≤ ρ) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hd : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ D * ρ ^ (i - r)) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition n) * C * D ^ n) * ρ ^ (n - r) := by
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞),
    FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _c : OrderedFinpartition n, C * D ^ n * ρ ^ (n - r) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
      change ‖iteratedFDeriv ℝ c.length g (f x)‖ *
        (∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤ _
      refine (mul_le_mul (hb _ c.length_le)
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hd _ (c.partSize_le i))) (by positivity) hC).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, ← mul_assoc]
      have hs : (∑ i : Fin c.length, c.partSize i) = n := by
        simpa using (c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ)))
      have hp := (sum_sub_le Finset.univ c.partSize r).trans_eq (congrArg (· - r) hs)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD c.length_le) hC)
        (pow_le_pow_right₀ hρ hp) (by positivity) (by positivity)
    _ = _ := by simp [mul_assoc]


private theorem scale_weight_retracted_le {h δ t₀ η : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) (hη : 0 < η) {a : ℝ} (ha : 0 ≤ a) :
    sourceScheduleScale h δ (graphCoefficientTime t₀ η a) ^ (-1 / 2 : ℝ) ≤
      Real.exp (δ * (max 0 (t₀ + η)) / 2) * sourceScheduleScale h δ a ^ (-1 / 2 : ℝ) := by
  have he : ∀ b : ℝ, sourceScheduleScale h δ b ^ (-1 / 2 : ℝ) =
      h ^ (-1 / 2 : ℝ) * Real.exp (δ * b / 2) := by
    intro b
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
  nlinarith only [mul_le_mul_of_nonneg_left hj hδ]


section ExtendedMetric

local notation "J" => (ST →L[ℝ] ℝ) × Space
local notation "M" => Space →L[ℝ] Space

private noncomputable def extendedMetricFromJet (d : ℝ) (χ : Space → ℝ) (q : J) :
    Space × M :=
  (graphHighJetDrift d χ q.1 q.2, graphHighJetMetric d χ q.1 q.2)

private theorem extendedMetricFromJet_eq {t₀ η r R w d : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hw : 0 < w) (hd : 0 < d)
    {ψ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (z : ST) :
    let a := graphCoefficientTime t₀ η z.1
    extendedMetricFromJet d (graphSourceCutoff hr hrR) (fderiv ℝ ψ (a, z.2), z.2) =
      (graphGlobalDrift t₀ η hr hrR ψ z,
        levelScheduleMetric (graphGlobalMatrix t₀ η hr hrR ψ) z.1 z.2) := by
  intro a
  let q : ST := (a, z.2)
  let χ := graphSourceCutoff hr hrR
  have ha : t₀ < q.1 := lt_graph_coefficient_time hη _
  by_cases hx : z.2 ∈ tsupport χ
  · have hq : q ∈ Ioi t₀ ×ˢ ball (0 : Space) R :=
      ⟨ha, (graph_source_cutoff_spec hr hrR).2.2.1 hx⟩
    have hf := hψ.differentiable (by simp) q
    have hs := (hw.trans_le (hwlo q hq)).ne'
    have hD := hd.trans_le (hdlo q hq)
    have hP := graph_high_jet_time_time_eq_radicand hf hs hD.le
    have hi := graph_high_principal_inv_eq hd (hP.symm ▸ hdlo q hq)
    have hentry := graph_high_jet_coefficients_eq hf hs hD
    apply Prod.ext
    · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).injective
      ext i
      simp only [extendedMetricFromJet, graphHighJetDrift, graphGlobalDrift,
        ContinuousLinearEquiv.apply_symm_apply, hi, ← div_eq_mul_inv,
        graphCoefficientTimeExtend, graphAdjointExtendedDrift, graphAdjointExtend, graphSourceExtend,
        ite_eq_left ha, sub_zero, zero_add, q, a]
      rw [(hentry i i).1]
    · apply congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)
      ext i j
      simp only [Matrix.of_apply,
        hi, ← div_eq_mul_inv, graphGlobalMatrix, graphCoefficientTimeExtend,
        graphAdjointExtendedMatrix, graphAdjointExtend, graphSourceExtend, ite_eq_left ha, q, a]
      rw [(hentry i j).2]
  · have hzero : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport hx
    apply Prod.ext
    · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).injective
      ext i
      simp only [extendedMetricFromJet, graphHighJetDrift, graphGlobalDrift, graphCoefficientTimeExtend,
        ContinuousLinearEquiv.apply_symm_apply,
        show graphSourceCutoff hr hrR z.2 = 0 from hzero, zero_mul]
      exact (graph_adjoint_extend_eq_const (z := q) hx).symm
    · apply congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)
      ext i j
      simp only [Matrix.of_apply,
        graphGlobalMatrix, graphCoefficientTimeExtend,
        show graphSourceCutoff hr hrR z.2 = 0 from hzero, zero_mul, add_zero]
      exact (graph_adjoint_extend_eq_const (z := q) hx).symm

/-- A reserve of three joint phase derivatives gives a reserve of two joint
derivatives of the actual extended coefficients. The constants are uniform
over the input graph family and on the entire nonnegative time axis. -/
theorem exists_graph_global_metric_joint_growth
    {ι : Type*} {t₀ η r R w d δ : ℝ} {h : ι → ℝ} {ψ : ι → ST → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hw : 0 < w) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a →
      ‖iteratedFDeriv ℝ n (ψ i) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 3))
    (hwlo : ∀ i z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → w ≤ phaseGraphSlope 1 (ψ i) z)
    (hdlo : ∀ i z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → d ≤ physicalGraphRadicand (ψ i) z) :
    let F i (z : ST) := (graphGlobalDrift t₀ η hr hrR (ψ i) z,
      levelScheduleMetric (graphGlobalMatrix t₀ η hr hrR (ψ i)) z.1 z.2)
    (∀ i, ContDiff ℝ ∞ (F i)) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, 0 ≤ a →
      ‖iteratedFDeriv ℝ n (F i) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) := by
  classical
  intro F
  let χ := graphSourceCutoff hr hrR
  let G := extendedMetricFromJet d χ
  let Q i (z : ST) : J := (fderiv ℝ (ψ i) z, z.2)
  let T (z : ST) : ST := (graphCoefficientTime t₀ η z.1, z.2)
  let ρ i a := sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)
  have hρ i a (ha : t₀ < a) : 1 ≤ ρ i a :=
    scale_ge_one ⟨mul_pos (hh i) (Real.exp_pos _), hscale i a ha⟩
  have hχ := (graph_source_cutoff_spec hr hrR).1
  have hG : ContDiff ℝ ∞ G := by
    obtain ⟨h₁, h₂⟩ := contDiff_graph_high_jet_coefficients hd le_rfl
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : J → ST →L[ℝ] ℝ)) contDiff_snd hχ
    exact h₁.prodMk h₂
  have hQ i : ContDiff ℝ ∞ (Q i) :=
    ((hψ i).fderiv_right (m := ∞) (by simp)).prodMk contDiff_snd
  have hT : ContDiff ℝ ∞ T :=
    ((contDiff_graph_coefficient_time t₀ η).comp contDiff_fst).prodMk contDiff_snd
  have he i : (G ∘ Q i) ∘ T = F i :=
    funext (extendedMetricFromJet_eq hη hr hrR hw hd (hψ i) (hwlo i) (hdlo i))
  refine ⟨fun i ↦ he i ▸ (hG.comp (hQ i)).comp hT, fun n ↦ ?_⟩
  choose B hB hb using hb
  let D := 1 + R + ‖ContinuousLinearMap.snd ℝ ℝ Space‖ +
    ∑ j ∈ Finset.range (n + 1), B (j + 1)
  have hR : 0 < R := hr.trans hrR
  have hsum : 0 ≤ ∑ j ∈ Finset.range (n + 1), B (j + 1) :=
    Finset.sum_nonneg fun j _ ↦ hB _
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hR, hsum, norm_nonneg (ContinuousLinearMap.snd ℝ ℝ Space)]
  have hDR : R ≤ D := by dsimp [D]; linarith only [hsum, norm_nonneg (ContinuousLinearMap.snd ℝ ℝ Space)]
  have hDL : ‖ContinuousLinearMap.snd ℝ ℝ Space‖ ≤ D := by
    dsimp [D]
    linarith only [hsum, hR]
  have hDB j (hj : j ≤ n) : B (j + 1) ≤ D := by
    have ht := Finset.single_le_sum (f := fun j ↦ B (j + 1)) (fun j _ ↦ hB (j+1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp [D]
    linarith only [ht, hR, norm_nonneg (ContinuousLinearMap.snd ℝ ℝ Space)]
  let K : Set J := closedBall 0 D ×ˢ closedBall 0 R
  obtain ⟨C, hC, hc⟩ := exists_compact_jet_bound
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hG n (K := K)
  let I : Space × M := (0, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else 0))
  let P := ‖I‖ + ∑ j ∈ Finset.range (n + 1), (Fintype.card (OrderedFinpartition j) : ℝ) * C * D ^ j
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQb i j (hj : j ≤ n) a x (ha : t₀ < a) (hx : x ∈ tsupport χ) :
      ‖iteratedFDeriv ℝ j (Q i) (a, x)‖ ≤ D * ρ i a ^ (j - 2) := by
    refine (norm_iteratedFDeriv_prod_le_max
      ((hψ i).fderiv_right (m := ∞) (by simp)) contDiff_snd j (a, x)).trans (max_le ?_ ?_)
    · rw [norm_iteratedFDeriv_fderiv]
      have hjb := hb (j + 1) i a x ha
      rw [show j + 1 - 3 = j - 2 by omega] at hjb
      exact hjb.trans (mul_le_mul_of_nonneg_right (hDB j hj)
        (pow_nonneg (zero_le_one.trans (hρ i a ha)) _))
    · cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
        exact (mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr hrR).2.2.1 hx)).le.trans hDR
      | succ j =>
        exact (norm_iteratedFDeriv_linear_le (ContinuousLinearMap.snd ℝ ℝ Space)
          (Nat.succ_pos j) (a, x)).trans (hDL.trans (le_mul_of_one_le_right
            (zero_le_one.trans hD) (one_le_pow₀ (hρ i a ha))))
  have hcomp i j (hj : j ≤ n) a x (ha : t₀ < a) :
      ‖iteratedFDeriv ℝ j (G ∘ Q i) (a, x)‖ ≤ P * ρ i a ^ (j - 2) := by
    by_cases hx : x ∈ tsupport χ
    · have hK : Q i (a, x) ∈ K := by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
        · rw [← norm_iteratedFDeriv_one]
          have h₁ := hb 1 i a x ha
          rw [show (1 : ℕ) - 3 = 0 by decide, pow_zero, mul_one] at h₁
          exact h₁.trans (hDB 0 (Nat.zero_le n))
        · exact (mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr hrR).2.2.1 hx)).le
      refine (norm_iteratedFDeriv_comp_reserved_le (hQ i) hG j 2 (a, x) (hρ i a ha)
        (zero_le_one.trans hC) hD (fun l hl ↦ hc l (hl.trans hj) _ hK)
        (fun l hl ↦ hQb i l (hl.trans hj) a x ha hx)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans (hρ i a ha)) _)
      exact (Finset.single_le_sum (f := fun j ↦ (Fintype.card (OrderedFinpartition j) : ℝ) * C * D ^ j)
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    · have hext : (G ∘ Q i) =ᶠ[𝓝 (a, x)] fun _ ↦ I := by
        filter_upwards [continuous_snd.continuousAt.eventually
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)] with z hz
        have hz' : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport hz
        apply Prod.ext
        · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).injective
          ext l
          simp [G, Q, I, extendedMetricFromJet, graphHighJetDrift, hz']
        · apply congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)
          ext l m
          simp [Q, hz']
      rw [(hext.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (norm_iteratedFDeriv_const_le I j (a, x)).trans
        ((show ‖I‖ ≤ P from le_add_of_nonneg_right (by positivity)).trans
          (le_mul_of_one_le_right hP (one_le_pow₀ (hρ i a ha))))
  obtain ⟨U, hU, hu⟩ := exists_time_map_jet_bound (t₀ := t₀) hη n
  let V := Real.exp (δ * max 0 (t₀ + η) / 2)
  refine ⟨(n.factorial : ℝ) * P * U ^ n * V ^ (n - 2), by positivity,
    fun i a x ha ↦ ?_⟩
  rw [← he]
  let b := graphCoefficientTime t₀ η a
  have hb₀ : t₀ < b := lt_graph_coefficient_time hη _
  have hj := norm_iteratedFDeriv_comp_le (hG.comp (hQ i)) hT
    (by simp : (n : ℕ∞ω) ≤ ∞) (a, x) (C := P * ρ i b ^ (n - 2)) (D := U)
    (fun j hj ↦ (hcomp i j hj b x hb₀).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ i b hb₀)
        (Nat.sub_le_sub_right hj 2)) hP))
    (fun j hj hjn ↦ (hu j hj hjn (a, x)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hU hj))
  refine hj.trans ?_
  have htime := scale_weight_retracted_le (t₀ := t₀) (hh i) hδ hη ha
  change ρ i b ≤ V * ρ i a at htime
  calc
    _ ≤ (n.factorial : ℝ) * (P * (V * ρ i a) ^ (n - 2)) * U ^ n := by
      have hp := pow_le_pow_left₀ (zero_le_one.trans (hρ i b hb₀)) htime (n - 2)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hP) (by positivity))
        (pow_nonneg (zero_le_one.trans hU) _)
    _ = _ := by rw [mul_pow]; ring

end ExtendedMetric


section MixedJets

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem time_slice_joint_bound {f : ST → Y} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    let T (z : ST) := iteratedDeriv m (fun a ↦ f (a, z.2)) z.1
    ContDiff ℝ ∞ T ∧
      ∀ n z, ‖iteratedFDeriv ℝ n T z‖ ≤ ‖iteratedFDeriv ℝ (n + m) f z‖ := by
  induction m with
  | zero => exact ⟨hf, fun _ _ ↦ le_rfl⟩
  | succ m ih =>
    dsimp only at ih ⊢
    let g (z : ST) := iteratedDeriv m (fun a ↦ f (a, z.2)) z.1
    let e : ST := (1, 0)
    let L := ContinuousLinearMap.apply ℝ Y e
    have hd : ContDiff ℝ ∞ (fderiv ℝ g) := ih.1.fderiv_right (m := ∞) (by simp)
    have he : (fun z : ST ↦ iteratedDeriv (m + 1) (fun a ↦ f (a, z.2)) z.1) =
        L ∘ fderiv ℝ g := by
      funext z
      rw [iteratedDeriv_succ]
      have hc : HasDerivAt (fun a : ℝ ↦ (a, z.2)) e z.1 :=
        HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2)
      have hg : HasFDerivAt g (fderiv ℝ g z) ((z.1, z.2) : ST) :=
        (ih.1.differentiable (by simp) z).hasFDerivAt
      exact (hg.comp_hasDerivAt z.1 hc).deriv
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro l
      rw [one_mul]
      simpa [L, e, Prod.norm_def] using l.le_opNorm e
    rw [he]
    refine ⟨L.contDiff.comp hd, fun n z ↦ ?_⟩
    refine (L.norm_iteratedFDeriv_comp_left hd.contDiffAt
      (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (by
        rw [show n + (m + 1) = n + 1 + m by omega]
        exact ih.2 (n + 1) z)

private theorem norm_iteratedFDeriv_fin_time_jets_le {f : ST → Y}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (a : ℝ) (x : Space) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m ≤ 2, ‖iteratedFDeriv ℝ (n + m) f (a, x)‖ ≤ C) :
    let jet (x : Space) (j : Fin 3) := iteratedDeriv (j : ℕ) (fun s ↦ f (s, x)) a
    ContDiff ℝ ∞ jet ∧ ‖iteratedFDeriv ℝ n jet x‖ ≤ C := by
  intro jet
  have hs j : ContDiff ℝ ∞ (fun y : Space ↦ jet y j) :=
    (time_slice_joint_bound hf (j : ℕ)).1.comp (contDiff_const.prodMk contDiff_id)
  have hjet := contDiff_pi.mpr hs
  refine ⟨hjet, ContinuousMultilinearMap.opNorm_le_bound hC (fun v ↦ ?_)⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).2
  intro j
  let P : (Fin 3 → Y) →L[ℝ] Y := ContinuousLinearMap.proj j
  have hp := P.iteratedFDeriv_comp_left (x := x) hjet.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)
  have he : (iteratedFDeriv ℝ n jet x v) j =
      iteratedFDeriv ℝ n (fun y : Space ↦ jet y j) x v := by
    change P (iteratedFDeriv ℝ n jet x v) = _
    rw [show (fun y : Space ↦ jet y j) = P ∘ jet from rfl, hp]
    rfl
  rw [he]
  obtain ⟨hT, hTb⟩ := time_slice_joint_bound hf (j : ℕ)
  have hj : ‖iteratedFDeriv ℝ n (fun y : Space ↦ jet y j) x‖ ≤ C :=
    (norm_iteratedFDeriv_graph_spatial_slice_le hT a x n).trans
      ((hTb n (a, x)).trans (hb j.val (by omega)))
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hj (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))


private theorem exists_fin_time_jet_budget
    {ι : Type*} {f : ι → ST → Y} {H : ι → ℝ → ℝ} {V : ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hV : 1 ≤ V)
    (hH : ∀ i a, 0 < H i a)
    (hρ : ∀ i a, 0 ≤ a → 1 ≤ V * H i a ^ (-1 / 2 : ℝ))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, 0 ≤ a →
      ‖iteratedFDeriv ℝ n (f i) (a, x)‖ ≤ C * (H i a ^ (-1 / 2 : ℝ)) ^ (n - 2)) :
    ∃ Djet : ℕ → ℝ, (∀ N, 1 ≤ Djet N) ∧
      ∀ i N a, 0 ≤ a →
        let jet := fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ) (fun s ↦ f i (s, x)) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet N ^ k * Djet N / Real.sqrt (H i a) ^ k := by
  classical
  choose C hC hbound using hb
  let Djet (N : ℕ) := V + ∑ j ∈ Finset.range (2 * (N + 13) + 3), C j
  have hD N : V ≤ Djet N := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hC j)
  refine ⟨Djet, fun N ↦ hV.trans (hD N), fun i N a ha ↦ ?_⟩
  let ρ := H i a ^ (-1 / 2 : ℝ)
  have hp : 0 ≤ ρ := Real.rpow_nonneg (hH i a).le _
  have hD₀ : 0 ≤ Djet N := zero_le_one.trans (hV.trans (hD N))
  have hρ' : 1 ≤ V * ρ := hρ i a ha
  have hs (k : ℕ) (hk : k ≤ 2 * (N + 13)) (x : Space) :=
    norm_iteratedFDeriv_fin_time_jets_le (hf i) k a x
      (C := Djet N * (V * ρ) ^ k)
      (mul_nonneg hD₀ (pow_nonneg (zero_le_one.trans hρ') _)) (fun m hm ↦ by
        have hC' : C (k + m) ≤ Djet N :=
          (Finset.single_le_sum (fun j _ ↦ hC j)
            (Finset.mem_range.mpr (show k + m < 2 * (N + 13) + 3 by omega))).trans
            (le_add_of_nonneg_left (zero_le_one.trans hV))
        have he : ρ ≤ V * ρ := le_mul_of_one_le_left hp hV
        have hw := (pow_le_pow_left₀ hp he (k + m - 2)).trans
          (pow_le_pow_right₀ hρ' (show k + m - 2 ≤ k by omega))
        exact (hbound (k + m) i a x ha).trans (mul_le_mul hC' hw (pow_nonneg hp _) hD₀))
  refine ⟨(hs 0 (Nat.zero_le _) 0).1, fun k hk x ↦ (hs k hk x).2.trans ?_⟩
  dsimp only [ρ]
  rw [mul_pow, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (hH i a).le,
    ← Real.sqrt_eq_rpow, inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hV) (hD N) k) hD₀).trans_eq
      (mul_comm _ _)) (by positivity)

end MixedJets

/-- Joint bounds with two reserved derivatives yield the scheduled metric jet
budget. The comparison of scales uses the time retraction even at early times. -/
theorem exists_graph_global_metric_time_jet_budget
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} {ψ : ι → ST → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ)
    (hh : ∀ i, 0 < h i) (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hs : ∀ i, ContDiff ℝ ∞ (fun z : ST ↦ (graphGlobalDrift t₀ η hr hrR (ψ i) z,
      levelScheduleMetric (graphGlobalMatrix t₀ η hr hrR (ψ i)) z.1 z.2)))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, 0 ≤ a →
      ‖iteratedFDeriv ℝ n (fun z : ST ↦ (graphGlobalDrift t₀ η hr hrR (ψ i) z,
        levelScheduleMetric (graphGlobalMatrix t₀ η hr hrR (ψ i)) z.1 z.2)) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 2)) :
    ∃ Djet : ℕ → ℝ, (∀ N, 1 ≤ Djet N) ∧ ∀ i N a, 0 ≤ a →
      let g := graphGlobalMatrix t₀ η hr hrR (ψ i)
      let jet := fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ) (fun s ↦ levelScheduleMetric g s x) a
      ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N + 13), ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet N ^ k * Djet N /
          Real.sqrt (sourceScheduleScale (h i) δ a) ^ k := by
  let f (i : ι) (z : ST) := levelScheduleMetric (graphGlobalMatrix t₀ η hr hrR (ψ i)) z.1 z.2
  let V := Real.exp (δ * max 0 (t₀ + η) / 2)
  have hf' (i : ι) : ContDiff ℝ ∞ (f i) := (hs i).snd
  have hPos (i : ι) (a : ℝ) : 0 < sourceScheduleScale (h i) δ a :=
    mul_pos (hh i) (Real.exp_pos _)
  have hρ (i : ι) (a : ℝ) (ha : 0 ≤ a) :
      1 ≤ V * sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ) := by
    let b := graphCoefficientTime t₀ η a
    exact (scale_ge_one ⟨hPos i b, hscale i b
      (lt_graph_coefficient_time hη _)⟩).trans (scale_weight_retracted_le
        (t₀ := t₀) (hh i) hδ hη ha)
  exact exists_fin_time_jet_budget (H := fun i ↦ sourceScheduleScale (h i) δ) hf'
    (show 1 ≤ V from Real.one_le_exp_iff.mpr (by positivity)) hPos hρ (fun n ↦ by
      obtain ⟨C, hC, hb⟩ := hb n
      refine ⟨C, hC, fun i a x ha ↦ ?_⟩
      let P := ContinuousLinearMap.snd ℝ Space LevelMetric
      exact (P.norm_iteratedFDeriv_comp_left (hs i).contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans
          (hb i a x ha)))

private theorem contDiff_levelScheduleMetric_time_slice
    {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ContDiff ℝ ∞ (fun z : ST ↦ levelScheduleMetric g z.1 z.2))
    (x : Space) : ContDiff ℝ ∞ (fun a : ℝ ↦ levelScheduleMetric g a x) := by
  let A (a : ℝ) : ST := (a, x)
  have hA : ContDiff ℝ ∞ A := contDiff_id.prodMk contDiff_const
  change ContDiff ℝ ∞ ((fun z : ST ↦ levelScheduleMetric g z.1 z.2) ∘ A)
  exact hg.comp hA

section Trial

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The smoothed graph trials supplied by the common join construction have
one spatial budget for the three time jets of the globally extended metric.
The budget at stage `N` is fixed before the scale, time, or delays are chosen. -/
theorem exists_graph_trial_all_metric_jets
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 3, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C) :
    ∃ Djet : ℕ → ℝ, (∀ N, 1 ≤ Djet N) ∧ ∀ h ∈ Ioo (0 : ℝ) h₀,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      let g := graphGlobalMatrix t₀ η hr hrR graph.ψ
      (∀ x, ContDiff ℝ ∞ (fun a ↦ levelScheduleMetric g a x)) ∧
      ∀ N a, 0 ≤ a →
        let jet := fun x (m : Fin 3) ↦
          iteratedDeriv (m : ℕ) (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤
            Djet N ^ k * Djet N / Real.sqrt (sourceScheduleScale h δ a) ^ k := by
  classical
  let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L base corr
    ((q.1 • rate, acousticScale h δ q.1), q)
  obtain ⟨hψ, hgrowth⟩ := exists_graph_trial_uniform_joint_growth rate δ L 3 hf hbd
  let S := {h ∈ Ioo (0 : ℝ) h₀ |
    ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      w ≤ phaseGraphSlope 1 (ψ h) z ∧ ε ^ 2 ≤ physicalGraphRadicand (ψ h) z}
  obtain ⟨hs, hb⟩ := exists_graph_global_metric_joint_growth
    (ψ := fun h : S ↦ ψ h.val) (h := fun h : S ↦ h.val)
    hη hr hrR hw (sq_pos_of_pos hε) hδ
    (fun h ↦ h.property.1.1)
    (fun h ↦ hscale h.val h.property.1)
    (fun h ↦ hψ h.val h.property.1.1)
    (fun n ↦ by
      obtain ⟨C, hC, hb⟩ := hgrowth n
      exact ⟨C, hC, fun h a x ha ↦ hb h.val h.property.1.1 a x (hscale h.val h.property.1 a ha)⟩)
    (fun h z hz ↦ (h.property.2 z hz).1) (fun h z hz ↦ (h.property.2 z hz).2)
  obtain ⟨Djet, hD, hjet⟩ := exists_graph_global_metric_time_jet_budget
    (h := fun h : S ↦ h.val) (ψ := fun h : S ↦ ψ h.val) hη hr hrR hδ
    (fun h ↦ h.property.1.1) (fun h ↦ hscale h.val h.property.1) hs hb
  refine ⟨Djet, hD, fun h hh graph hR hw' hε' hp ↦ ?_⟩
  change graph.ψ = ψ h at hp
  have hm : h ∈ S := by
    refine ⟨hh, fun z hz ↦ ?_⟩
    rw [← hp]
    rw [← hR] at hz
    exact ⟨hw'.trans (graph.slope_bounds z hz).1,
      (((sq_le_sq₀ hε.le graph.gap_pos.le).2 hε').trans
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))⟩
  rw [hp]
  let i : S := ⟨h, hm⟩
  let g := graphGlobalMatrix t₀ η hr hrR (ψ h)
  have hSmooth : ContDiff ℝ ∞ (fun z : ST ↦ levelScheduleMetric g z.1 z.2) := (hs i).snd
  have hSlice := contDiff_levelScheduleMetric_time_slice (g := g) hSmooth
  have hJets := hjet i
  exact ⟨hSlice, hJets⟩

end Trial


section SeparatedShifts

/-- Spatial smoothing controls every polynomially weighted Fourier tail at
separation (c/H). The threshold for a stage also pays for the factor
(H^{-i/32}) from the active stage count. -/
theorem JoinCoefficientJetBounds.exists_separated_shift_thresholds
    {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {r : ℕ} {U : ℝ → Space → ℝ} {b : ℝ → ℝ}
    (hj : JoinCoefficientJetBounds K T H r U b) (hK : IsCompact K)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) (d k R : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ a ∈ T, ∀ i : ℕ, H a ≤ ε i →
        H a ^ (-((i : ℝ) / 32)) *
          (∫ z in {z : Space | c * (H a)⁻¹ ≤ ‖z‖},
            japaneseBracket z ^ k *
              ‖joinCycleDensity d (fun a x ↦ (U a x : ℂ)) (fun a ↦ (b a : ℂ)) a z‖) ≤ H a ^ R := by
  obtain ⟨hs, he, _, _, _, hJ, _, hj⟩ := (hj.of_le_reserve (Nat.zero_le r) hH).cycle_jets hH
  obtain ⟨C, hC, hm⟩ := exists_joinCycleDensity_growing_moments hK d hs he hH hJ hj
  let n (i : ℕ) := k + 2 * R + i + 6
  let D (i : ℕ) := c⁻¹ ^ n i * C (k + n i)
  let ε (i : ℕ) := (max 1 (D i))⁻¹
  have hmax (i : ℕ) : 0 < max 1 (D i) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ε, fun i ↦ ⟨inv_pos.mpr (hmax i), (inv_le_one₀ (hmax i)).2 (le_max_left _ _)⟩, ?_⟩
  intro a ha i hsmall
  have hp := (hH a ha).1
  let A := Real.sqrt (Real.sqrt (H a))
  have hA : 0 < A := Real.sqrt_pos.2 (Real.sqrt_pos.2 hp)
  have hA₄ : A ^ 4 = H a := by
    dsimp only [A]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have ht := join_cycle_tail_le (k := k) (n := n i) hA hc
    (hm k a ha).1 (hm (k + n i) a ha).1
  rw [hA₄] at ht
  let E : ℝ := (n i : ℝ) - ((k + n i + 4 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - R
  have hE : 1 ≤ E := by
    dsimp [E, n]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hD : 0 ≤ D i := mul_nonneg (pow_nonneg (inv_nonneg.mpr hc.le) _) (hC _)
  have hpay : D i * H a ^ E ≤ 1 := by
    calc
      _ ≤ D i * H a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hp.le (hH a ha).2 hE) hD
      _ ≤ max 1 (D i) * H a := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      _ ≤ max 1 (D i) * ε i := mul_le_mul_of_nonneg_left hsmall (hmax i).le
      _ = 1 := mul_inv_cancel₀ (hmax i).ne'
  calc
    _ ≤ H a ^ (-((i : ℝ) / 32)) *
        ((c⁻¹ * H a) ^ n i *
          (C (k + n i) * H a ^ (-(((k + n i + 4 : ℕ) : ℝ) / 2)))) :=
      mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_left (hm _ a ha).2 (by positivity)))
        (Real.rpow_nonneg hp.le _)
    _ = (D i * H a ^ E) * H a ^ R := by
      dsimp only [D, E]
      rw [mul_pow, ← Real.rpow_natCast (H a) (n i), ← Real.rpow_natCast (H a) R]
      rw [show ((n i : ℝ) - ((k + n i + 4 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - (R : ℝ)) =
        (-((i : ℝ) / 32) + (n i : ℝ) + -(((k + n i + 4 : ℕ) : ℝ) / 2)) - R by ring,
        Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_add hp]
      field_simp [(Real.rpow_pos_of_pos hp (R : ℝ)).ne']
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpay (pow_nonneg hp.le R)

/-- The actual metric coefficient slots have arbitrary-order separated-shift
tails on the late join region. One threshold at each stage works for all
matrix entries. -/
theorem RegularGraphTrial.exists_joinGeometry_separated_metric_shifts
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    {h δ t₀ η a₀ : ℝ} (graph : RegularGraphTrial h δ t₀)
    (hh : 0 < h) (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hscale : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hψ : graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q)))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    (d k R : ℕ) {c : ℝ} (hc : 0 < c) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let g := graphGlobalMatrix t₀ η hr graph.joinCoefficientRadius_lt graph.ψ
    let H := sourceScheduleScale h δ
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ a > a₀, ∀ i : ℕ, H a ≤ ε i → ∀ l m,
        H a ^ (-((i : ℝ) / 32)) *
          (∫ z in {z : Space | c * (H a)⁻¹ ≤ ‖z‖},
            japaneseBracket z ^ k * ‖joinCycleDensity d (fun a x ↦ (g l m (a, x) : ℂ))
              (fun _ ↦ if l = m then 1 else 0) a z‖) ≤ H a ^ R := by
  classical
  intro hr g H
  have hH (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh (Real.exp_pos _), hscale a ha⟩
  have hLate (a : ℝ) (ha : a ∈ Ioi a₀) : H a ∈ Ioc (0 : ℝ) 1 :=
    hH a ((show t₀ < t₀ + 2 * η by linarith only [hη]).trans (ha₀.trans_lt ha))
  obtain ⟨_, hp, hq⟩ := graph_trial_evaluated_graph_jets (R := graph.r) rate hh hscale L hf hbd
  have hHigh : GraphFixedJets t₀ graph.r (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ 3 graph.ψ := by
    rw [hψ]
    simpa only [H, show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hq.1
  obtain ⟨_, _, hg⟩ := graph.joinGeometry_reserved_coefficient_jets hη ha₀ hH
    (hψ.symm ▸ hp.1) hHigh
  have hK : IsCompact (tsupport (graphSourceCutoff hr graph.joinCoefficientRadius_lt)) :=
    (graph_source_cutoff_spec hr graph.joinCoefficientRadius_lt).2.1
  have hs (p : Fin 3 × Fin 3) :=
    (hg p.1 p.2).exists_separated_shift_thresholds hK hLate d k R hc
  choose ε hε hb using hs
  let S : Finset (Fin 3 × Fin 3) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  let e (i : ℕ) := S.inf' hS (fun p ↦ ε p i)
  have hle i p : e i ≤ ε p i := Finset.inf'_le _ (Finset.mem_univ p)
  refine ⟨e, fun i ↦ ⟨(Finset.lt_inf'_iff hS).2 fun p _ ↦ (hε p i).1,
    (hle i hS.choose).trans (hε hS.choose i).2⟩, fun a ha i hsmall l m ↦ ?_⟩
  simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using
    hb (l, m) a ha i (hsmall.trans (hle i (l, m)))

end SeparatedShifts

end NLW
