module

public import NLW.Acoustic.GraphTrialPotential
public import NLW.Acoustic.GraphTrialResidualGrowth

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Evaluated jets of the smoothed graph trial

The graph is pulled back along an affine map in logarithmic scale.
The wave uses an affine argument map on each fixed-time slice.
-/

public section

namespace NLW

open Function Set Metric ContinuousLinearMap
open scoped ContDiff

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

private theorem spatialJets_of_joint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {f : ST → F} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j : ℕ, (j : WithTop ℕ) ≤ N → ∃ B ≥ (0 : ℝ), ∀ a > t₀,
      ∀ x ∈ ball (0 : Space) R, ‖iteratedFDeriv ℝ j f (a, x)‖ ≤ B * ρ a ^ j) :
    GraphSpatialJets t₀ R ρ N f := by
  classical
  choose B hB hbound using hb
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  let D (j : ℕ) := if hj : (j : WithTop ℕ) ≤ N then B j hj * ‖L‖ ^ j else 0
  have hD (j : ℕ) : 0 ≤ D j := by
    dsimp only [D]
    split
    · exact mul_nonneg (hB _ _) (pow_nonneg (norm_nonneg L) _)
    · exact le_rfl
  refine GraphSpatialJets.of_contDiffOn hf.contDiffOn ⟨D, hD, ?_⟩
  intro j hj a ha x hx
  simp only [D, dite_eq_left hj]
  have h := norm_iteratedFDeriv_affine_le hf L (a, 0) j x
  have he (y : Space) : (a, 0) + L y = (a, y) := by simp [L]
  simp only [he] at h
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (a, x)‖ * ‖L‖ ^ j := h
    _ ≤ (B j hj * ρ a ^ j) * ‖L‖ ^ j :=
      mul_le_mul_of_nonneg_right (hbound j hj a ha x hx) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

private theorem joint_bound_map_fderiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (L : (X →L[ℝ] ℝ) →L[ℝ] Y) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  exact L.norm_iteratedFDeriv_comp_left (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)

private theorem fixedJets_of_joint {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {k : ℕ} {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j : ℕ, (j : WithTop ℕ) ≤ N → ∀ m ≤ k, ∃ B ≥ (0 : ℝ), ∀ a > t₀,
      ∀ x ∈ ball (0 : Space) R, ‖iteratedFDeriv ℝ (j + m) f (a, x)‖ ≤ B * ρ a ^ j) :
    GraphFixedJets t₀ R ρ N k f := by
  induction k generalizing f with
  | zero =>
    refine ⟨hf.contDiffOn, spatialJets_of_joint hf (fun j hj ↦ ?_)⟩
    simpa only [Nat.add_zero] using hb j hj 0 le_rfl
  | succ k ih =>
    refine ⟨ih hf (fun j hj m hm ↦ hb j hj m (hm.trans (Nat.le_succ k))), fun i ↦ ?_⟩
    let L := ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)
    change GraphFixedJets t₀ R ρ N k (L ∘ fderiv ℝ f)
    apply ih (L.contDiff.comp (hf.fderiv_right (m := ∞) (by simp)))
    intro j hj m hm
    obtain ⟨B, hB, hb⟩ := hb j hj (m + 1) (Nat.succ_le_succ hm)
    refine ⟨‖L‖ * B, mul_nonneg (norm_nonneg L) hB, fun a ha x hx ↦ ?_⟩
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (j + (m + 1)) f (a, x)‖ :=
        joint_bound_map_fderiv hf L (j + m) (a, x)
      _ ≤ ‖L‖ * (B * ρ a ^ j) := mul_le_mul_of_nonneg_left (hb a ha x hx) (norm_nonneg L)
      _ = _ := by rw [mul_assoc]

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
smooth. Reserving `k` coefficient derivatives leaves a scale cost only above order `k`. -/
theorem graph_trial_evaluated_joint_bounds (rate : E) {h δ t₀ : ℝ} (hh : 0 < h)
    (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ} (k : ℕ)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ k (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ k, ∃ B : ℝ, ∀ y,
        ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ B) :
    let ψ := fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    ContDiff ℝ ∞ ψ ∧ ∀ n : ℕ, ∃ B ≥ (0 : ℝ), ∀ a > t₀, ∀ x : Space,
      ‖iteratedFDeriv ℝ n ψ (a, x)‖ ≤
        B * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - k) := by
  classical
  let s := insert 0 (Finset.Icc 2 199)
  let f := trialGraphCoefficient base corr
  let F : ℝ × G → ℝ := fun q ↦ trialSmoothedSum s id f (Real.exp q.1) q.2
  let M : ST →L[ℝ] ℝ × G :=
    ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod (L.comp (graphTrialSlowArgument rate))
  let b : ℝ × G := (Real.log h, 0)
  have hsum := contDiffOn_trialSmoothedSum s id f (fun i hi ↦ (hf i hi).continuous)
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro q
    exact (hsum.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (Real.exp q.1, q.2) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨Real.exp_pos _, mem_univ _⟩))).comp
      (f := fun q : ℝ × G ↦ (Real.exp q.1, q.2)) q (contDiffAt_fst.exp.prodMk contDiffAt_snd)
  have he (z : ST) : Real.exp (b + M z).1 = sourceScheduleScale h δ z.1 := by
    change Real.exp (Real.log h + -δ * z.1) = h * Real.exp (-δ * z.1)
    rw [Real.exp_add, Real.exp_log hh]
  have hψ : (fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)) = fun z ↦ F (b + M z) := by
    funext z
    change trialSmoothedSum s id f (sourceScheduleScale h δ z.1) (L (z.1 • rate, z)) =
      trialSmoothedSum s id f (Real.exp (b + M z).1) (0 + L (z.1 • rate, z))
    rw [he, zero_add]
  dsimp only
  rw [hψ]
  refine ⟨hF.comp (contDiff_const.add M.contDiff), fun n ↦ ?_⟩
  have hmix (l m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x : G,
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
  refine ⟨2 ^ n * B * ‖M‖ ^ n, by positivity, fun a ha x ↦ ?_⟩
  let H := sourceScheduleScale h δ a
  let ρ := H ^ (-1 / 2 : ℝ)
  have hHa : H ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hh (Real.exp_pos _), hH a ha⟩
  have hslice (y : G) : ContDiffOn ℝ ∞ (fun H ↦ trialSmoothedSum s id f H y) (Ioi 0) :=
    hsum.comp (f := fun H : ℝ ↦ (H, y)) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  have hprod : ‖iteratedFDeriv ℝ n F (b + M (a, x))‖ ≤ 2 ^ n * (B * ρ ^ (n - k)) := by
    refine norm_iteratedFDeriv_logScale_prod_le hF (t := (b + M (a, x)).1)
      (x := (b + M (a, x)).2) (B := B * ρ ^ (n - k))
      (mul_nonneg hB (pow_nonneg (Real.rpow_nonneg hHa.1.le _) _)) ?_
    intro l m hlm
    simp_rw [show ∀ y : G, iteratedDeriv l (fun t ↦ F (t, y)) (b + M (a, x)).1 =
        (trialLogDerivative^[l]) (fun H ↦ trialSmoothedSum s id f H y) H from fun y ↦
      (iteratedDeriv_trial_exp (hslice y) l _).trans (congrArg _ (he (a, x)))]
    refine (hc l m H hHa _).trans (mul_le_mul ?_ ?_ (pow_nonneg (Real.rpow_nonneg hHa.1.le _) _) hB)
    · rw [show m = n - l by omega]
      exact Finset.single_le_sum (fun l _ ↦ hC l _) (Finset.mem_range.mpr (by omega))
    · exact pow_le_pow_right₀ (scale_ge_one hHa) (by omega)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n F (b + M (a, x))‖ * ‖M‖ ^ n :=
      norm_iteratedFDeriv_affine_le hF M b n (a, x)
    _ ≤ (2 ^ n * (B * ρ ^ (n - k))) * ‖M‖ ^ n :=
      mul_le_mul_of_nonneg_right hprod (pow_nonneg (norm_nonneg M) _)
    _ = (2 ^ n * B * ‖M‖ ^ n) * ρ ^ (n - k) := by ring

end Graph

private theorem graph_first_jets_of_joint {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {ψ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ j : ℕ, (j : WithTop ℕ) ≤ N → ∀ m ≤ 3, ∃ B ≥ (0 : ℝ), ∀ a > t₀,
      ∀ x ∈ ball (0 : Space) R, ‖iteratedFDeriv ℝ (j + m) ψ (a, x)‖ ≤ B * ρ a ^ j) :
    GraphFixedJets t₀ R ρ N 3 ψ ∧
    GraphSpatialJets t₀ R ρ N (fun z ↦ gradient (fun y ↦ ψ (z.1, y)) z.2) ∧
    GraphSpatialJets t₀ R ρ N (phaseGraphSlope 1 ψ) := by
  let Lg : (ST →L[ℝ] ℝ) →L[ℝ] Space :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ Space ST ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space))
  let Lw := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ST)
  have hgrad : (fun z : ST ↦ gradient (fun y ↦ ψ (z.1, y)) z.2) = Lg ∘ fderiv ℝ ψ := by
    funext z
    have hd : HasFDerivAt (fun y : Space ↦ ψ (z.1, y))
        ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 :=
      ((hψ.differentiable (by simp) z).hasFDerivAt.comp z.2
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)))
    rw [gradient, hd.fderiv]
    rfl
  have hw : phaseGraphSlope 1 ψ = fun z ↦ (Lw ∘ fderiv ℝ ψ) z + 1 := by
    funext z
    simp [phaseGraphSlope, Lw, add_comm]
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (m := ∞) (by simp)
  have mapped {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (L : (ST →L[ℝ] ℝ) →L[ℝ] Y) (j : ℕ) (hj : (j : WithTop ℕ) ≤ N) :
      ∃ B ≥ (0 : ℝ), ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ ψ) (a, x)‖ ≤ B * ρ a ^ j := by
    obtain ⟨B, hB, h⟩ := hb j hj 1 (by decide)
    refine ⟨‖L‖ * B, mul_nonneg (norm_nonneg L) hB, fun a ha x hx ↦ ?_⟩
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (j + 1) ψ (a, x)‖ := joint_bound_map_fderiv hψ L j (a, x)
      _ ≤ ‖L‖ * (B * ρ a ^ j) := mul_le_mul_of_nonneg_left (h a ha x hx) (norm_nonneg L)
      _ = _ := by rw [mul_assoc]
  refine ⟨fixedJets_of_joint hψ hb, ?_, ?_⟩
  · rw [hgrad]
    exact spatialJets_of_joint (Lg.contDiff.comp hd) (mapped Lg)
  · rw [hw]
    apply spatialJets_of_joint ((Lw.contDiff.comp hd).add contDiff_const)
    intro j hj
    obtain ⟨B, hB, h⟩ := mapped Lw j hj
    cases j with
    | zero =>
      refine ⟨B + 1, add_nonneg hB zero_le_one, fun a ha x hx ↦ ?_⟩
      simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h ⊢
      exact (norm_add_le _ _).trans (add_le_add (h a ha x hx) (by rw [norm_one]))
    | succ j =>
      refine ⟨B, hB, fun a ha x hx ↦ ?_⟩
      rw [iteratedFDeriv_add_const_apply (Nat.succ_le_succ (Nat.zero_le j))]
      exact h a ha x hx

section GraphJets

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

/-- The evaluated graph supplies the three reserved spacetime derivatives for the trial
potential and the spatial gradient and slope jets for the uncut trial estimates. -/
theorem graph_trial_evaluated_graph_jets (rate : E) {h δ t₀ R : ℝ} (hh : 0 < h)
    (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ B : ℝ, ∀ y,
        ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ B) :
    let ψ := fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    let ρ := fun a ↦ sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)
    ContDiff ℝ ∞ ψ ∧
    (GraphFixedJets t₀ R (fun _ ↦ 1) 100 3 ψ ∧
      GraphSpatialJets t₀ R (fun _ ↦ 1) 100 (fun z ↦ gradient (fun y ↦ ψ (z.1, y)) z.2) ∧
      GraphSpatialJets t₀ R (fun _ ↦ 1) 100 (phaseGraphSlope 1 ψ)) ∧
    (GraphFixedJets t₀ R ρ ⊤ 3 ψ ∧
      GraphSpatialJets t₀ R ρ ⊤ (fun z ↦ gradient (fun y ↦ ψ (z.1, y)) z.2) ∧
      GraphSpatialJets t₀ R ρ ⊤ (phaseGraphSlope 1 ψ)) := by
  dsimp only
  obtain ⟨hψ, hlow⟩ := graph_trial_evaluated_joint_bounds rate hh hH L 103 hf hbd
  obtain ⟨_, hgrowth⟩ := graph_trial_evaluated_joint_bounds rate hh hH L 3
    (fun i hi ↦ (hf i hi).of_le (by decide)) (fun i hi l hl ↦ hbd i hi l (hl.trans (by decide)))
  refine ⟨hψ, graph_first_jets_of_joint hψ ?_, graph_first_jets_of_joint hψ ?_⟩
  · intro j hj m hm
    have hj' : j ≤ 100 := WithTop.coe_le_coe.mp hj
    obtain ⟨B, hB, hb⟩ := hlow (j + m)
    refine ⟨B, hB, fun a ha x _ ↦ ?_⟩
    simpa only [show j + m - 103 = 0 by omega, pow_zero, mul_one, one_pow] using hb a ha x
  · intro j _ m hm
    obtain ⟨B, hB, hb⟩ := hgrowth (j + m)
    refine ⟨B, hB, fun a ha x _ ↦ (hb a ha x).trans ?_⟩
    have hpos : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (scale_ge_one ⟨hpos, hH a ha⟩) (by omega)) hB

end GraphJets

section Profile

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]

/-- The evaluated wave and its normalized error have bounded spatial jets through order
100. At all orders only spatial derivatives on the smoothed coefficients carry a scale cost.
The leading value is constant in each spatial slice because it depends only on the fast angle. -/
theorem graph_trial_evaluated_profile_jets
    (rate : E) {h δ t₀ R : ℝ} (hh : 0 < h)
    (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (Q : (E × ℝ) × ST →L[ℝ] W) {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hP : ∀ q, P (Q q) = P₀ q.1.2) {C : ℝ} (hC : 0 ≤ C)
    (hPBd : ∀ θ, |P₀ θ| ≤ C)
    (hw : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwb : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let V := graphTrialSmoothedProfile Q P wave ∘ graphTrialClock rate h δ
    let H := sourceScheduleScale h δ
    let e := fun z : ST ↦ (V z - P₀ (acousticFastPhase h δ z.1)) / H z.1 ^ 2
    GraphSpatialJets t₀ R (fun _ ↦ 1) 100 V ∧
    GraphSpatialJets t₀ R (fun _ ↦ 1) 100 e ∧
    GraphSpatialJets t₀ R (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ V ∧
    GraphSpatialJets t₀ R (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ e := by
  dsimp only
  let H := sourceScheduleScale h δ
  let V := graphTrialSmoothedProfile Q P wave ∘ graphTrialClock rate h δ
  let e := fun z : ST ↦ (V z - P₀ (acousticFastPhase h δ z.1)) / H z.1 ^ 2
  let L : Space →L[ℝ] W :=
    Q.comp ((ContinuousLinearMap.inr ℝ (E × ℝ) ST).comp (ContinuousLinearMap.inr ℝ ℝ Space))
  let b (a : ℝ) := Q ((a • rate, acousticFastPhase h δ a), (a, 0))
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have harg (a : ℝ) (x : Space) :
      Q ((a • rate, acousticFastPhase h δ a), (a, x)) = b a + L x := by
    change Q ((a • rate, acousticFastPhase h δ a), (a, x)) =
      Q ((a • rate, acousticFastPhase h δ a), (a, 0)) + Q ((0, 0), (0, x))
    rw [← Q.map_add]
    simp
  have herr (a : ℝ) : (fun x : Space ↦ e (a, x)) =
      fun x ↦ trialSmoothedWaveQuotient wave (H a) (b a + L x) := by
    funext x
    change (trialSmoothedWave P wave (H a) (Q ((a • rate, acousticFastPhase h δ a), (a, x))) -
      P₀ (acousticFastPhase h δ a)) / H a ^ 2 = _
    rw [← hP ((a • rate, acousticFastPhase h δ a), (a, x)),
      trialSmoothedWave_sub_div P wave (hpos a), harg]
  have hslice (a : ℝ) : ContDiff ℝ ∞ (trialSmoothedWaveQuotient wave (H a)) := by
    have hs := contDiffOn_trialSmoothedSum (Finset.Icc 2 200) (fun i ↦ i - 2) wave
      (fun i hi ↦ (hw i hi).continuous)
    rw [← contDiffOn_univ]
    exact hs.comp (f := fun y : W ↦ (H a, y)) (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hy ↦ ⟨hpos a, hy⟩)
  have he (a : ℝ) : ContDiff ℝ ∞ (fun x : Space ↦ e (a, x)) := by
    rw [herr]
    exact (hslice a).comp (contDiff_const.add L.contDiff)
  have hv (a : ℝ) : (fun x : Space ↦ V (a, x)) =
      fun x ↦ e (a, x) * H a ^ 2 + P₀ (acousticFastPhase h δ a) := by
    funext x
    have hs := (div_eq_iff (pow_ne_zero 2 (hpos a).ne')).mp (show
      (V (a, x) - P₀ (acousticFastPhase h δ a)) / H a ^ 2 = e (a, x) from rfl)
    exact (sub_eq_iff_eq_add.mp hs)
  have pack {ρ : ℝ → ℝ} {N : WithTop ℕ}
      (hb : ∀ j : ℕ, (j : WithTop ℕ) ≤ N → ∃ B ≥ (0 : ℝ), ∀ a > t₀, ∀ x : Space,
        ‖iteratedFDeriv ℝ j (trialSmoothedWaveQuotient wave (H a)) (b a + L x)‖ ≤ B * ρ a ^ j) :
      GraphSpatialJets t₀ R ρ N V ∧ GraphSpatialJets t₀ R ρ N e := by
    classical
    choose B hB hbound using hb
    let D (j : ℕ) := if hj : (j : WithTop ℕ) ≤ N then B j hj * ‖L‖ ^ j else 0
    have hD (j : ℕ) : 0 ≤ D j := by
      dsimp only [D]
      split
      · exact mul_nonneg (hB _ _) (pow_nonneg (norm_nonneg L) _)
      · exact le_rfl
    have hE (j : ℕ) (hj : (j : WithTop ℕ) ≤ N) (a : ℝ) (ha : a > t₀) (x : Space) :
        ‖iteratedFDeriv ℝ j (fun y ↦ e (a, y)) x‖ ≤ D j * ρ a ^ j := by
      rw [herr]
      simp only [D, dite_eq_left hj]
      calc
        _ ≤ ‖iteratedFDeriv ℝ j (trialSmoothedWaveQuotient wave (H a)) (b a + L x)‖ * ‖L‖ ^ j :=
          norm_iteratedFDeriv_affine_le (hslice a) L (b a) j x
        _ ≤ (B j hj * ρ a ^ j) * ‖L‖ ^ j :=
          mul_le_mul_of_nonneg_right (hbound j hj a ha x) (pow_nonneg (norm_nonneg L) _)
        _ = _ := by ring
    refine ⟨⟨fun a _ ↦ ?_, ⟨fun j ↦ if j = 0 then D j + C else D j,
      fun j ↦ by
        dsimp only
        split
        · exact add_nonneg (hD j) hC
        · exact hD j, ?_⟩⟩,
      ⟨fun a _ ↦ (he a).contDiffOn, ⟨D, hD, fun j hj a ha x _ ↦ hE j hj a ha x⟩⟩⟩
    · rw [hv]
      exact (((he a).mul contDiff_const).add contDiff_const).contDiffOn
    · intro j hj a ha x _
      have hpow := pow_le_one₀ (hpos a).le (hH a ha) (n := 2)
      have h := hE j hj a ha x
      rw [hv]
      cases j with
      | zero =>
        simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
        simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, ite_true]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hPBd _))
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (H a))]
        exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans h
      | succ j =>
        simp only [ite_eq_right (Nat.succ_ne_zero j)]
        rw [iteratedFDeriv_add_const_apply (Nat.succ_le_succ (Nat.zero_le j))]
        simp_rw [show ∀ y : Space, e (a, y) * H a ^ 2 = H a ^ 2 • e (a, y) from
          fun y ↦ mul_comm _ _]
        rw [iteratedFDeriv_const_smul_apply' ((he a).contDiffAt.of_le (by simp)), norm_smul,
          Real.norm_of_nonneg (sq_nonneg (H a))]
        exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans h
  have hlo : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 V ∧
      GraphSpatialJets t₀ R (fun _ ↦ 1) 100 e := by
    apply pack
    intro j hj
    obtain ⟨B, hB, hb⟩ := exists_trialSmoothedWaveQuotient_bound_200 wave 0 hw hwb
    refine ⟨B, hB, fun a ha x ↦ ?_⟩
    have hj' : j ≤ 100 := WithTop.coe_le_coe.mp hj
    have hb' := hb 0 j (by omega) (H a) ⟨hpos a, hH a ha⟩ (b a + L x)
    rw [Nat.zero_add] at hb'
    simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, zero_div,
      Real.rpow_zero, mul_one, one_pow] using hb'
  have hall : GraphSpatialJets t₀ R (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ V ∧
      GraphSpatialJets t₀ R (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ e := by
    apply pack
    intro j _
    obtain ⟨B, hB, hb⟩ := exists_trialSmoothedWaveQuotient_bound_200 wave j hw hwb
    refine ⟨B, hB, fun a ha x ↦ ?_⟩
    rw [scale_pow (hpos a)]
    simpa only [Nat.add_zero, Function.iterate_zero, id_eq] using
      hb 0 0 (by decide) (H a) ⟨hpos a, hH a ha⟩ (b a + L x)
  exact ⟨hlo.1, hlo.2, hall.1, hall.2⟩

end Profile

/-- The zeroth quotient jet supplies the axis error in the regular graph trial. -/
theorem exists_graph_trial_axis_error_of_quotient_jets
    {h δ t₀ R : ℝ} (hh : 0 < h) (hδ : δ ≠ 0) (hR : 0 < R)
    {V : ST → ℝ} {P : ℝ → ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    (hN : (0 : WithTop ℕ) ≤ N)
    (he : GraphSpatialJets t₀ R ρ N (fun z ↦
      (V z - P (acousticFastPhase h δ z.1)) / sourceScheduleScale h δ z.1 ^ 2)) :
    ∃ CV ≥ (0 : ℝ), ∀ a > t₀,
      |V (a, 0) - P (1 / (δ * sourceScheduleScale h δ a))| ≤
        CV * sourceScheduleScale h δ a ^ 2 := by
  obtain ⟨B, hB, hb⟩ := he.bounds
  refine ⟨B 0, hB 0, fun a ha ↦ ?_⟩
  have hq := hb 0 hN a ha 0 (mem_ball_self hR)
  have hpos : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
  have hphase : acousticFastPhase h δ a = 1 / (δ * sourceScheduleScale h δ a) := by
    rw [acousticFastPhase, ite_eq_right hδ, sourceScheduleScale, neg_mul, Real.exp_neg]
    field_simp
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hpos 2),
    pow_zero, mul_one, hphase] using (show
      |V (a, 0) - P (acousticFastPhase h δ a)| ≤ B 0 * sourceScheduleScale h δ a ^ 2 from by
        apply (div_le_iff₀ (pow_pos hpos 2)).mp
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_div,
          abs_of_pos (pow_pos hpos 2), pow_zero, mul_one] using hq)

end NLW
