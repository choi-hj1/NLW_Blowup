module

public import NLW.Acoustic.GraphHighTransportParameters
public import NLW.Oscillator.RegularAssembly

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common metric bounds for the smoothed graph trial

The starting scale changes the translation in logarithmic scale. The
derivative costs of the affine pullback depend only on its linear part.
-/

public section

namespace NLW

open Function Filter Set Metric MeasureTheory
open scoped ContDiff Topology

local notation "ST" => ℝ × Space

section Phase

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

private theorem log_derivative_comp_exp {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ f (Real.exp s)) t =
      (trialLogDerivative^[n]) f (Real.exp t) := by
  have hs (j : ℕ) : ContDiffOn ℝ ∞ ((trialLogDerivative^[j]) f) (Ioi 0) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_id.contDiffOn.mul (ih.deriv_of_isOpen isOpen_Ioi (by simp))
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply', trialLogDerivative]
    have hd := ((hs n).contDiffAt (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by simp)
    exact (hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv.trans (mul_comm _ _)

/-- The reflected graph coefficients give joint phase derivative bounds with
constants chosen before the starting scale. Only the scale at the evaluation
point needs to lie in the positive unit interval. -/
theorem exists_graph_trial_uniform_joint_bounds (rate : E) (δ : ℝ)
    (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ} (k : ℕ)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ k (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ k, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ B) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    (∀ h > 0, ContDiff ℝ ∞ (ψ h)) ∧
    ∀ n ≤ k, ∃ B ≥ (0 : ℝ), ∀ h > 0, ∀ z : ST, sourceScheduleScale h δ z.1 ≤ 1 →
      ‖iteratedFDeriv ℝ n (ψ h) z‖ ≤ B := by
  classical
  intro ψ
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
  have he (h : ℝ) (hh : 0 < h) (z : ST) :
      Real.exp (b h + M z).1 = sourceScheduleScale h δ z.1 := by
    change Real.exp (Real.log h + -δ * z.1) = h * Real.exp (-δ * z.1)
    rw [Real.exp_add, Real.exp_log hh]
  have hψ (h : ℝ) (hh : 0 < h) : ψ h = (fun z ↦ F (b h + M z)) := by
    funext z
    change trialSmoothedSum s id f (sourceScheduleScale h δ z.1) (L (z.1 • rate, z)) =
      trialSmoothedSum s id f (Real.exp (b h + M z).1) (0 + L (z.1 • rate, z))
    rw [he h hh, zero_add]
  refine ⟨fun h hh ↦ ?_, ?_⟩
  · rw [hψ h hh]
    exact hF.comp (contDiff_const.add M.contDiff)
  · intro n hn
    have hmix (l m : ℕ) (hm : m ≤ k) :
        ∃ C ≥ (0 : ℝ), ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x : G,
          ‖iteratedFDeriv ℝ m
            (fun y ↦ (trialLogDerivative^[l]) (fun H ↦ trialSmoothedSum s id f H y) H) x‖ ≤ C := by
      obtain ⟨C, hC, hc⟩ := exists_trialSmoothedSum_growth_bound s id f l 0 m
        (fun i hi ↦ (hf i hi).of_le (by exact_mod_cast hm)) (fun i hi ↦ hbd i hi m hm)
      rw [show (0 : ℕ) + m = m from Nat.zero_add m] at hc
      exact ⟨C, hC, fun H hH x ↦ by simpa using hc H hH x⟩
    choose C hC hc using hmix
    let B := ∑ l ∈ Finset.range (n + 1), C l (n - l) ((Nat.sub_le n l).trans hn)
    have hB : 0 ≤ B := Finset.sum_nonneg (fun l _ ↦ hC l _ _)
    refine ⟨2 ^ n * B * ‖M‖ ^ n, by positivity, fun h hh z hHz ↦ ?_⟩
    let H := sourceScheduleScale h δ z.1
    have hHa : H ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hh (Real.exp_pos _), hHz⟩
    have hslice (y : G) : ContDiffOn ℝ ∞ (fun H ↦ trialSmoothedSum s id f H y) (Ioi 0) :=
      hsum.comp (f := fun H : ℝ ↦ (H, y)) (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ ht ↦ ⟨ht, mem_univ _⟩)
    have hprod : ‖iteratedFDeriv ℝ n F (b h + M z)‖ ≤ 2 ^ n * B := by
      refine norm_iteratedFDeriv_logScale_prod_le hF (t := (b h + M z).1)
        (x := (b h + M z).2) hB ?_
      intro l m hlm
      simp_rw [show ∀ y : G, iteratedDeriv l (fun t ↦ F (t, y)) (b h + M z).1 =
          (trialLogDerivative^[l]) (fun H ↦ trialSmoothedSum s id f H y) H from fun y ↦
        (log_derivative_comp_exp (hslice y) l _).trans (congrArg _ (he h hh z))]
      have hm : m = n - l := by omega
      rw [hm]
      exact (hc l (n - l) ((Nat.sub_le n l).trans hn) H hHa _).trans
        (show C l (n - l) ((Nat.sub_le n l).trans hn) ≤ B from
          Finset.single_le_sum (f := fun j : ℕ ↦ C j (n - j) ((Nat.sub_le n j).trans hn))
            (fun j _ ↦ hC j _ _) (Finset.mem_range.mpr (show l < n + 1 by omega)))
    rw [hψ h hh, show (fun z ↦ F (b h + M z)) = (fun q ↦ F (b h + q)) ∘ M from rfl,
      M.iteratedFDeriv_comp_right (f := fun q ↦ F (b h + q))
        (hF.comp (contDiff_const.add contDiff_id)) z (by simp)]
    change ‖(iteratedFDeriv ℝ n (fun q ↦ F (b h + q)) (M z)).compContinuousLinearMap
      (fun _ ↦ M)‖ ≤ _
    rw [iteratedFDeriv_comp_add_left]
    refine ((iteratedFDeriv ℝ n F (b h + M z)).norm_compContinuousLinearMap_le
      (fun _ ↦ M)).trans ?_
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right hprod (pow_nonneg (norm_nonneg M) n)

end Phase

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

section MetricFamily

open scoped RealInnerProductSpace

local notation "Jet" => (ST →L[ℝ] ℝ) × Space
local notation "Entries" => Fin 3 → Fin 3 → ℝ
local notation "Coeffs" => Space × Entries

private noncomputable def metricFromJet (d : ℝ) (χ : Space → ℝ) (q : Jet) : Coeffs :=
  let P := graphHighJetPrincipal q.1 q.2
  let v := graphHighPrincipalInv d (P 0 0)
  (graphHighJetDrift d χ q.1 q.2,
    fun i j ↦ let c : ℝ := if i = j then 1 else 0
              c + χ q.2 * ((P i.succ 0 * v) * (P j.succ 0 * v) - P i.succ j.succ * v - c))

private theorem contDiff_metricFromJet {d : ℝ} (hd : 0 < d) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (metricFromJet d χ) := by
  have hP := contDiff_graphHighJetPrincipal (∞ : ℕ∞ω)
  have hv := (contDiff_graphHighPrincipalInv hd (le_refl (∞ : ℕ∞ω))).comp (hP 0 0)
  have hU (i : Fin 3) := (hP i.succ 0).mul hv
  refine (contDiff_graph_high_jet_coefficients hd (le_refl (∞ : ℕ∞ω))
    contDiff_fst contDiff_snd hχ).1.prodMk ?_
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  exact contDiff_const.add ((hχ.comp contDiff_snd).mul
    ((((hU i).mul (hU j)).sub ((hP i.succ j.succ).mul hv)).sub contDiff_const))

private theorem metricFromJet_eq_extended {t₀ r R w d : ℝ} (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hd : 0 < d) {ψ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {z : ST} (ha : t₀ < z.1) :
    metricFromJet d (graphSourceCutoff hr hrR) (fderiv ℝ ψ z, z.2) =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
        (fun i ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i z),
        fun i j ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j z) := by
  let χ := graphSourceCutoff hr hrR
  have hsub := (graph_source_cutoff_spec hr hrR).2.2.1
  by_cases hx : z.2 ∈ tsupport χ
  · have hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) R := ⟨ha, hsub hx⟩
    have hdiff := hψ.differentiable (by simp) z
    have hn := (hw.trans_le (hwlo z hz)).ne'
    have hrad := hd.trans_le (hdlo z hz)
    have hP := graph_high_jet_time_time_eq_radicand hdiff hn hrad.le
    have hinv := graph_high_principal_inv_eq hd (hP.symm ▸ hdlo z hz)
    have hentry := graph_high_jet_coefficients_eq hdiff hn hrad
    apply Prod.ext
    · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).injective
      ext i
      simp only [metricFromJet, graphHighJetDrift, ContinuousLinearEquiv.apply_symm_apply,
        hinv, ← div_eq_mul_inv, graphAdjointExtendedDrift, graphAdjointExtend, graphSourceExtend,
        ite_eq_left ha, sub_zero, zero_add]
      rw [(hentry i i).1]
    · ext i j
      simp only [metricFromJet, hinv, ← div_eq_mul_inv, graphAdjointExtendedMatrix,
        graphAdjointExtend, graphSourceExtend, ite_eq_left ha]
      rw [(hentry i j).2]
  · have hzero : graphSourceCutoff hr hrR z.2 = 0 := image_eq_zero_of_notMem_tsupport hx
    apply Prod.ext
    · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).injective
      ext i
      simp only [metricFromJet, graphHighJetDrift, ContinuousLinearEquiv.apply_symm_apply,
        hzero, zero_mul, graphAdjointExtendedDrift]
      exact (graph_adjoint_extend_eq_const (z := z) hx).symm
    · ext i j
      simp only [metricFromJet, hzero, zero_mul, add_zero, graphAdjointExtendedMatrix]
      exact (graph_adjoint_extend_eq_const (z := z) hx).symm

private theorem exists_uniform_spatial_extension_jets
    {ι : Type*} {t₀ r R d : ℝ} {N : ℕ} {ψ : ι → ST → ℝ}
    (hr : 0 < r) (hrR : r < R) (hd : 0 < d)
    (hψ : ∀ h, ContDiff ℝ ∞ (ψ h))
    (hb : ∀ n ≤ N + 1, ∃ C ≥ (0 : ℝ), ∀ h z, t₀ < z.1 →
      ‖iteratedFDeriv ℝ n (ψ h) z‖ ≤ C) :
    let χ := graphSourceCutoff hr hrR
    let A h (z : ST) := metricFromJet d χ (fderiv ℝ (ψ h) z, z.2)
    ∃ C ≥ (1 : ℝ), ∀ h z, t₀ < z.1 → ∀ n ≤ N, ‖iteratedFDeriv ℝ n (A h) z‖ ≤ C := by
  classical
  intro χ A
  have hχ := (graph_source_cutoff_spec hr hrR).1
  have hsub := (graph_source_cutoff_spec hr hrR).2.2.1
  choose B hB hb using hb
  -- Use a finite sum with the range-membership proof retained for each summand.
  let D := 1 + ‖ContinuousLinearMap.snd ℝ ℝ Space‖ +
    ∑ n ∈ (Finset.range (N + 1)).attach, B (n.val + 1)
      (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp n.property)))
  have hD₀ : 1 ≤ D :=
    (le_add_of_nonneg_right (norm_nonneg (ContinuousLinearMap.snd ℝ ℝ Space))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ hB _ _))
  have hD₁ : ‖ContinuousLinearMap.snd ℝ ℝ Space‖ ≤ D :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ hB _ _))
  have hBD n (hn : n ≤ N) : B (n + 1) (Nat.succ_le_succ hn) ≤ D := by
    let i : {i // i ∈ Finset.range (N + 1)} := ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩
    exact (Finset.single_le_sum (f := fun j : {j // j ∈ Finset.range (N + 1)} ↦
      B (j.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp j.property))))
      (fun j _ ↦ hB _ _) (Finset.mem_attach _ i)).trans
      (le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _)))
  let K : Set Jet := closedBall 0 D ×ˢ closedBall 0 R
  obtain ⟨J, hJ, hj⟩ := exists_compact_jet_bound
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (contDiff_metricFromJet hd hχ) N
    (K := K)
  refine ⟨1 + (N.factorial : ℝ) * J * D ^ N, ?_, ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  intro h z hz n hn
  let F (u : ST) : Jet := (fderiv ℝ (ψ h) u, u.2)
  have hF : ContDiff ℝ ∞ F := ((hψ h).fderiv_right (m := ∞) (by simp)).prodMk contDiff_snd
  by_cases hx : z.2 ∈ tsupport χ
  · have hFz : F z ∈ K := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hsub hx)).le⟩
      rw [← norm_iteratedFDeriv_one]
      exact (hb 1 (by omega) h z hz).trans (hBD 0 (Nat.zero_le N))
    have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedFDeriv ℝ i F z‖ ≤ D ^ i := by
      refine (norm_iteratedFDeriv_prod_le_max
        ((hψ h).fderiv_right (m := ∞) (by simp)) contDiff_snd i z).trans ?_
      refine (max_le ?_ ?_).trans ((by simpa only [pow_one] using pow_le_pow_right₀ hD₀ hi))
      · rw [norm_iteratedFDeriv_fderiv]
        exact (hb (i + 1) (Nat.succ_le_succ (hin.trans hn)) h z hz).trans (hBD i (hin.trans hn))
      · exact (norm_iteratedFDeriv_linear_le (ContinuousLinearMap.snd ℝ ℝ Space) hi z).trans hD₁
    change ‖iteratedFDeriv ℝ n (metricFromJet d χ ∘ F) z‖ ≤ _
    apply (norm_iteratedFDeriv_comp_le (contDiff_metricFromJet hd hχ) hF
      (by simp : (n : ℕ∞ω) ≤ ∞) z (fun i hi ↦ hj i (hi.trans hn) (F z) hFz) hinner).trans
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    gcongr

  · let I : Coeffs := (0, fun i j ↦ if i = j then 1 else 0)
    have he : A h =ᶠ[𝓝 z] fun _ ↦ I := by
      filter_upwards [continuous_snd.continuousAt.eventually
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)] with u hu
      have hu' : χ u.2 = 0 := image_eq_zero_of_notMem_tsupport hu
      apply Prod.ext
      · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).injective
        ext i
        simp [A, I, metricFromJet, graphHighJetDrift, hu']
      · ext i j
        simp [A, I, metricFromJet, hu']
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (norm_iteratedFDeriv_const_le I n z).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    change max ‖(0 : Space)‖ ‖I.2‖ ≤ 1
    refine max_le (by simp) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_)
    by_cases h : i = j <;> simp [I, h]

/-- Uniform phase jets and fixed positive physical margins supply one ellipticity
constant and one joint derivative bound for the extended drift and metric.
The bounds include the part of the time extension before the late tail. -/
theorem exists_graph_global_uniform_metric_bounds
    {ι : Type*} {t₀ η r R w d : ℝ} {N : ℕ} {ψ : ι → ST → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hw : 0 < w) (hd : 0 < d)
    (hψ : ∀ h, ContDiff ℝ ∞ (ψ h))
    (hb : ∀ n ≤ max 1 (N + 1), ∃ C ≥ (0 : ℝ), ∀ h z, t₀ < z.1 →
      ‖iteratedFDeriv ℝ n (ψ h) z‖ ≤ C)
    (hwlo : ∀ h z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → w ≤ phaseGraphSlope 1 (ψ h) z)
    (hdlo : ∀ h z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → d ≤ physicalGraphRadicand (ψ h) z) :
    let B h := graphGlobalDrift t₀ η hr hrR (ψ h)
    let g h := graphGlobalMatrix t₀ η hr hrR (ψ h)
    ∃ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ h,
      ContDiff ℝ ∞ (B h) ∧ (∀ i j, ContDiff ℝ ∞ (g h i j)) ∧
      (∀ z i j, g h i j z = g h j i z) ∧
      (∀ z (v : Space),
        c * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, g h i j z * (v i * v j) ∧
        ∑ i, ∑ j, g h i j z * (v i * v j) ≤ (9 * D) * ‖v‖ ^ 2) ∧
      ∀ n ≤ N, ∀ z, ‖iteratedFDeriv ℝ n (B h) z‖ ≤ D ∧
        ∀ i j, ‖iteratedFDeriv ℝ n (g h i j) z‖ ≤ D := by
  intro B g
  let χ := graphSourceCutoff hr hrR
  let A h (z : ST) := metricFromJet d χ (fderiv ℝ (ψ h) z, z.2)
  let T (z : ST) := (graphCoefficientTime t₀ η z.1, z.2)
  have hA (h : ι) : ContDiff ℝ ∞ (A h) :=
    (contDiff_metricFromJet hd (graph_source_cutoff_spec hr hrR).1).comp
      (((hψ h).fderiv_right (m := ∞) (by simp)).prodMk contDiff_snd)
  have hT : ContDiff ℝ ∞ T :=
    (((contDiff_graph_coefficient_time t₀ η).comp contDiff_fst).prodMk contDiff_snd)
  have hTa (z : ST) : t₀ < (T z).1 := lt_graph_coefficient_time hη z.1
  have hEq (h : ι) : A h ∘ T = (fun z ↦ (B h z, fun i j ↦ g h i j z)) :=
    funext fun z ↦ metricFromJet_eq_extended hr hrR hw hd (hψ h) (hwlo h) (hdlo h) (hTa z)
  obtain ⟨C, hC, hc⟩ := exists_uniform_spatial_extension_jets hr hrR hd hψ
    (fun n hn ↦ hb n (hn.trans (le_max_right _ _)))
  obtain ⟨K, hK, hk⟩ := exists_time_map_jet_bound (t₀ := t₀) hη N
  let D := 1 + (N.factorial : ℝ) * C * K ^ N
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hAj h n (hn : n ≤ N) z : ‖iteratedFDeriv ℝ n (A h ∘ T) z‖ ≤ D := by
    refine (norm_iteratedFDeriv_comp_le (hA h) hT (by simp : (n : ℕ∞ω) ≤ ∞) z (D := K)
      (fun i hi ↦ hc h (T z) (hTa z) i (hi.trans hn)) (fun i hi hin ↦ ?_)).trans ?_
    · exact (hk i hi (hin.trans hn) z).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hK hi)
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      gcongr

  let P := ContinuousLinearMap.fst ℝ Space Entries
  let Q (i j : Fin 3) : Coeffs →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ Space Entries))
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Space Entries
  have hQ (i j : Fin 3) : ‖Q i j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact (norm_le_pi_norm (a.2 i) j).trans ((norm_le_pi_norm a.2 i).trans (norm_snd_le a))
  have hBe h : B h = P ∘ (A h ∘ T) := by rw [hEq]; rfl
  have hge h i j : g h i j = Q i j ∘ (A h ∘ T) := by rw [hEq]; rfl
  have hBj h n (hn : n ≤ N) z : ‖iteratedFDeriv ℝ n (B h) z‖ ≤ D := by
    rw [hBe]
    exact (P.norm_iteratedFDeriv_comp_left ((hA h).comp hT).contDiffAt
      (by simp : (n : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_mul hP (hAj h n hn z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hgj h n (hn : n ≤ N) z i j : ‖iteratedFDeriv ℝ n (g h i j) z‖ ≤ D := by
    rw [hge]
    exact ((Q i j).norm_iteratedFDeriv_comp_left ((hA h).comp hT).contDiffAt
      (by simp : (n : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_mul (hQ i j) (hAj h n hn z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  obtain ⟨G, hG, hGb⟩ := hb 1 (le_max_left _ _)
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  let J := G * ‖L‖
  have hJ : 0 ≤ J := mul_nonneg hG (norm_nonneg _)
  have hgBound h (z : ST) (hz : t₀ < z.1) :
      ‖gradient (fun y ↦ ψ h (z.1, y)) z.2‖ ≤ J := by
    have he : fderiv ℝ (fun y ↦ ψ h (z.1, y)) z.2 = (fderiv ℝ (ψ h) z).comp L :=
      (((hψ h).differentiable (by simp) z).hasFDerivAt.comp z.2
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
    rw [← (InnerProductSpace.toDual ℝ Space).norm_map, toDual_gradient, he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa only [norm_iteratedFDeriv_one] using hGb h z hz)
        (norm_nonneg _))
  let ell := w ^ 2 / ((1 + R * J) ^ 2 * (1 + (R + 1) * J) ^ 2)
  have hR : 0 < R := hr.trans hrR
  have hell : 0 < ell := by dsimp only [ell]; positivity
  refine ⟨min ell 1, lt_min hell zero_lt_one, D, hD, fun h ↦ ?_⟩
  refine ⟨(hBe h).symm ▸ P.contDiff.comp ((hA h).comp hT),
    fun i j ↦ (hge h i j).symm ▸ (Q i j).contDiff.comp ((hA h).comp hT),
    fun z i j ↦ graph_global_matrix_symm hr hrR (ψ h) i j z, ?_,
    fun n hn z ↦ ⟨hBj h n hn z, hgj h n hn z⟩⟩
  intro z v
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq]
    exact graph_global_matrix_elliptic hη hr hrR
      (fun q hq ξ ↦ graph_trial_spatial_matrix_elliptic ((hψ h).differentiable (by simp) q)
        (hd.trans_le (hdlo h q hq)) (mem_ball_zero_iff.mp hq.2).le (hgBound h q hq.1)
        hw (hwlo h q hq) ξ) z (fun i ↦ v i)
  · calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, D * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hv (i : Fin 3) : |v i| ≤ ‖v‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le v i
        have hgi : |g h i j z| ≤ D := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hgj h 0 (Nat.zero_le _) z i j
        calc
          _ ≤ |g h i j z * (v i * v j)| := le_abs_self _
          _ = |g h i j z| * (|v i| * |v j|) := by simp only [abs_mul]
          _ ≤ _ := by rw [pow_two]; gcongr <;> apply_rules [abs_nonneg]
      _ = _ := by simp [mul_assoc]; ring

end MetricFamily

/-- Restriction to a spatial slice is affine with linear part of norm at most
one, so spatial derivatives cost no more than the joint derivatives. -/
theorem norm_iteratedFDeriv_graph_spatial_slice_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ST → F} (hf : ContDiff ℝ ∞ f) (a : ℝ) (y : Space) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun x : Space ↦ f (a, x)) y‖ ≤
      ‖iteratedFDeriv ℝ n f (a, y)‖ := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  let g (z : ST) := f ((a, 0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun x : Space ↦ f (a, x)) = g ∘ L := by
    funext x
    simp [g, L]
  rw [he, L.iteratedFDeriv_comp_right hg y (by simp)]
  refine ((iteratedFDeriv ℝ n g (L y)).norm_compContinuousLinearMap_le
    (fun _ ↦ L)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ n (fun z : ST ↦ f ((a, 0) + z)) (L y)‖ * ‖L‖ ^ n ≤ _
  rw [iteratedFDeriv_comp_add_left, show (a, (0 : Space)) + L y = (a, y) by simp [L]]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space))

/-- The carrier's scalar drift components inherit the spatial-slice bounds for
the vector drift with the same constant. -/
theorem norm_iteratedFDeriv_graph_drift_component_le
    {B : ST → Space} (hB : ContDiff ℝ ∞ B)
    (a : ℝ) (y : Space) (i : Fin 3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun x : Space ↦ B (a, x) i) y‖ ≤
      ‖iteratedFDeriv ℝ n (fun x : Space ↦ B (a, x)) y‖ := by
  let L : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact PiLp.norm_apply_le z i
  have hs : ContDiff ℝ ∞ (fun x : Space ↦ B (a, x)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  change ‖iteratedFDeriv ℝ n (L ∘ (fun x : Space ↦ B (a, x))) y‖ ≤ _
  exact (L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- A time jet is obtained by contraction of joint derivatives with the unit
time direction. This bound holds at every point of the extended cylinder. -/
theorem norm_iteratedFDeriv_graphAdjointTimeJet_le {f : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (graphAdjointTimeJet m f) ∧
    ∀ n z, ‖iteratedFDeriv ℝ n (graphAdjointTimeJet m f) z‖ ≤
      ‖iteratedFDeriv ℝ (n + m) f z‖ := by
  induction m with
  | zero => exact ⟨hf, fun _ _ ↦ le_rfl⟩
  | succ m ih =>
    let e : ST := (1, 0)
    let L := ContinuousLinearMap.apply ℝ ℝ e
    let g := graphAdjointTimeJet m f
    have hgd : ContDiff ℝ ∞ (fderiv ℝ g) := ih.1.fderiv_right (m := ∞) (by simp)
    have he : graphAdjointTimeJet (m + 1) f = L ∘ fderiv ℝ g := by
      funext z
      simp only [graphAdjointTimeJet, spacetimeBasisPartial, spacetimeBasisDirection_zero]
      rfl
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro l
      rw [one_mul]
      simpa [L, e, Prod.norm_def] using l.le_opNorm e
    refine ⟨he.symm ▸ L.contDiff.comp hgd, fun n z ↦ ?_⟩
    rw [he]
    refine (L.norm_iteratedFDeriv_comp_left hgd.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (ih.2 (n + 1) z)).trans_eq
      (by rw [show n + 1 + m = n + (m + 1) by omega])

section Trial

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The actual trials from common reflected coefficient data have a single
ellipticity constant and a single derivative budget. The lower slope and
timelike gap are read from the regular graph trial, and their fixed lower
bounds can be the reserves of the normalized recursion. The extended matrix
bounds apply to every scale below the common scale cap. -/
theorem exists_graph_trial_uniform_metric_bounds
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C) :
    ∃ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      let B := graphGlobalDrift t₀ η hr hrR graph.ψ
      let g := graphGlobalMatrix t₀ η hr hrR graph.ψ
      ContDiff ℝ ∞ B ∧ (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
      (∀ z i j, g i j z = g j i z) ∧
      (∀ z (v : Space),
        c * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * (v i * v j) ∧
        ∑ i, ∑ j, g i j z * (v i * v j) ≤ (9 * D) * ‖v‖ ^ 2) ∧
      (∀ z i j, |g i j z| ≤ D) ∧
      (∀ n ≤ 102, ∀ z, ‖iteratedFDeriv ℝ n B z‖ ≤ D ∧
        ∀ i j, ‖iteratedFDeriv ℝ n (g i j) z‖ ≤ D) ∧
      (∀ n ≤ 102, ∀ a x, ‖iteratedFDeriv ℝ n (fun y ↦ B (a, y)) x‖ ≤ D) ∧
      ∀ n m : ℕ, n + m ≤ 102 → ∀ i j a x,
        ‖iteratedFDeriv ℝ n (fun y ↦ graphAdjointTimeJet m (g i j) (a, y)) x‖ ≤ D := by
  let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L base corr
    ((q.1 • rate, acousticScale h δ q.1), q)
  obtain ⟨hψ, hj⟩ := exists_graph_trial_uniform_joint_bounds rate δ L 103 hf hbd
  let S := {h ∈ Ioo (0 : ℝ) h₀ |
    ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      w ≤ phaseGraphSlope 1 (ψ h) z ∧ ε ^ 2 ≤ physicalGraphRadicand (ψ h) z}
  obtain ⟨c, hc, D, hD, h⟩ := exists_graph_global_uniform_metric_bounds
    (N := 102) (ψ := fun h : S ↦ ψ h.val) hη hr hrR hw (sq_pos_of_pos hε)
    (fun h ↦ hψ h.val h.property.1.1)
    (fun n hn ↦ by
      obtain ⟨C, hC, hCn⟩ := hj n hn
      exact ⟨C, hC, fun h z hz ↦ hCn h.val h.property.1.1 z (hscale h.val h.property.1 z.1 hz)⟩)
    (fun h z hz ↦ (h.property.2 z hz).1) (fun h z hz ↦ (h.property.2 z hz).2)
  refine ⟨c, hc, D, hD, fun h₁ hh graph hR hw' hε' hp ↦ ?_⟩
  have hm : h₁ ∈ S := by
    refine ⟨hh, fun z hz ↦ ?_⟩
    change graph.ψ = ψ h₁ at hp
    rw [← hp]
    rw [← hR] at hz
    exact ⟨hw'.trans (graph.slope_bounds z hz).1,
      (((sq_le_sq₀ hε.le graph.gap_pos.le).2 hε').trans
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))⟩
  change graph.ψ = ψ h₁ at hp
  obtain ⟨hB, hg, hsym, hquad, hjoint⟩ := h ⟨h₁, hm⟩
  dsimp only at hB hg hsym hquad hjoint
  rw [← hp] at hB hg hsym hquad hjoint
  refine ⟨hB, hg, hsym, hquad, ?_, hjoint, ?_, ?_⟩
  · intro z i j
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hjoint 0 (by decide) z).2 i j
  · intro n hn a x
    exact (norm_iteratedFDeriv_graph_spatial_slice_le hB a x n).trans (hjoint n hn (a, x)).1
  · intro n m hnm i j a x
    obtain ⟨hs, ht⟩ := norm_iteratedFDeriv_graphAdjointTimeJet_le (hg i j) m
    exact (norm_iteratedFDeriv_graph_spatial_slice_le hs a x n).trans
      ((ht n (a, x)).trans ((hjoint (n + m) hnm (a, x)).2 i j))

end Trial


section InverseFrame

open scoped Matrix.Norms.Operator

local notation "AngleFrequency" => ℝ × ℝ
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def regularFrameEntry (i j : Fin 2) : Mat₂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm A i j)

private theorem contDiffAt_regularFrameInv_entry {F : AngleFrequency → Mat₂}
    {q : AngleFrequency} (hF : ContDiffAt ℝ ∞ F q) (hdet : (F q).det ≠ 0)
    (i j : Fin 2) : ContDiffAt ℝ ∞ (fun q ↦ (F q)⁻¹ i j) q := by
  have h (l k : Fin 2) : ContDiffAt ℝ ∞ (fun y ↦ F y l k) q :=
    (regularFrameEntry l k).contDiff.contDiffAt.comp q hF
  have hd : ContDiffAt ℝ ∞ (fun y ↦ (F y).det) q := by
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have ha : ContDiffAt ℝ ∞ (fun y ↦ (F y).adjugate i j) q := by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_two] <;> first | exact h _ _ | exact (h _ _).neg
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hd.inv hdet).mul ha

/-- A regular oscillator frame has uniform entrywise inverse jets through any
fixed order on the interior of its small-frequency band. The bound includes
frequencies arbitrarily close to zero and is uniform in the angle. -/
theorem exists_oscillator_regular_inverse_frame_uniform_jets
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {U : Set ℝ} (hU : IsOpen U) (hband : Icc (0 : ℝ) (1 / 8) ⊆ U)
    (hR : ContDiffOn ℝ ∞ (oscillatorRegularHillFrame p hP hg) (univ ×ˢ U))
    (hperiod : ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      Periodic (fun θ ↦ oscillatorRegularHillFrame p hP hg (θ, k)) Real.pi)
    (hdet : ∀ θ, ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      (oscillatorRegularHillFrame p hP hg (θ, k)).det ≠ 0)
    (i j : Fin 2) (N : ℕ) :
    let F (q : AngleFrequency) := (oscillatorRegularHillFrame p hP hg q)⁻¹ i j
    ∃ C ≥ (1 : ℝ), ∀ θ k, k ∈ Ioo (0 : ℝ) (1 / 8) →
      ContDiffAt ℝ ∞ F (θ, k) ∧
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n F (θ, k)‖ ≤ C := by
  classical
  intro F
  let R := oscillatorRegularHillFrame p hP hg
  let V := (univ ×ˢ U) ∩ {q : AngleFrequency | (R q).det ≠ 0}
  have hdetc : ContinuousOn (fun q ↦ (R q).det) (univ ×ˢ U) := by
    have h (l k : Fin 2) := (regularFrameEntry l k).continuous.comp_continuousOn hR.continuousOn
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hV : IsOpen V := hdetc.isOpen_inter_preimage (isOpen_univ.prod hU) isClosed_singleton.isOpen_compl
  have hVdiff : ContDiffOn ℝ ∞ F V := by
    intro q hq
    exact (contDiffAt_regularFrameInv_entry
      (hR.contDiffAt ((isOpen_univ.prod hU).mem_nhds hq.1)) hq.2 i j).contDiffWithinAt
  let K := Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (1 / 8)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKV : K ⊆ V := fun q hq ↦ ⟨⟨mem_univ _, hband hq.2⟩, hdet q.1 q.2 hq.2⟩
  have hb (n : ℕ) : ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDeriv ℝ n F q‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image
      ((hVdiff.continuousOn_iteratedFDerivWithin (by simp : (n : ℕ∞ω) ≤ ∞)
        hV.uniqueDiffOn).norm.mono hKV)
    refine ⟨C, fun q hq ↦ ?_⟩
    have hqV : q ∈ V := hKV hq
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      ((hVdiff.contDiffAt (hV.mem_nhds hqV)).of_le (by simp)) hqV]
    exact hC (mem_image_of_mem _ hq)
  choose C hC using hb
  let D := 1 + ∑ n ∈ Finset.range (N + 1), max 0 (C n)
  refine ⟨D, le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ le_max_left _ _), ?_⟩
  intro θ k hk
  have hk' : k ∈ Icc (0 : ℝ) (1 / 8) := Ioo_subset_Icc_self hk
  have hzV : (θ, k) ∈ V := ⟨⟨mem_univ _, hband hk'⟩, hdet θ k hk'⟩
  refine ⟨hVdiff.contDiffAt (hV.mem_nhds hzV), fun n hn ↦ ?_⟩
  let θ₀ := toIcoMod Real.pi_pos 0 θ
  let m := toIcoDiv Real.pi_pos 0 θ
  let b : AngleFrequency := (-(m • Real.pi), 0)
  have hK' : (θ₀, k) ∈ K := ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.pi_pos θ), hk'⟩
  have he : F =ᶠ[𝓝 (θ, k)] fun q ↦ F (b + q) := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hk)] with q hq
    change ((R q)⁻¹) i j = ((R (b + q))⁻¹) i j
    have hper := (hperiod q.2 (Ioo_subset_Icc_self hq)).sub_zsmul_eq m (x := q.1)
    have hbq : b + q = (q.1 - m • Real.pi, q.2) := by
      apply Prod.ext
      · change -(m • Real.pi) + q.1 = q.1 - m • Real.pi
        rw [sub_eq_add_neg, add_comm]
      · exact zero_add _
    rw [hbq]
    exact (congrArg (fun A : Mat₂ ↦ A⁻¹ i j) hper).symm
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_comp_add_left]
  have he' : b + (θ, k) = (θ₀, k) := by
    have hθ := toIcoMod_add_toIcoDiv_zsmul Real.pi_pos 0 θ
    change θ₀ + m • Real.pi = θ at hθ
    rw [← hθ]
    simp [b]
  rw [he']
  exact (hC n _ hK').trans ((le_max_right 0 _).trans
    ((Finset.single_le_sum (fun l _ ↦ le_max_left 0 (C l))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left zero_le_one)))


private theorem norm_iteratedFDeriv_comp_le_local
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} {f : X → Y} {x : X} {n : ℕ} {C D : ℝ}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiff ℝ ∞ f)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨U, hU, hxU, hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hgU
  let V := f ⁻¹' U
  have hV : IsOpen V := hU.preimage hf.continuous
  have hxV : x ∈ V := hxU
  have hmap : MapsTo f V U := fun _ hx ↦ hx
  have he₁ (i : ℕ) (hi : i ≤ n) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hg.of_le (by exact_mod_cast hi)) hxU
  have he₂ (i : ℕ) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      (hf.contDiffAt.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) hxV
  have he₃ := iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
    (hg.comp x (hf.contDiffAt.of_le (by simp))) hxV
  rw [← he₃]
  exact norm_iteratedFDerivWithin_comp_le hgU (hf.of_le (by simp)).contDiffOn le_rfl
    hU.uniqueDiffOn hV.uniqueDiffOn hmap hxV
    (fun i hi ↦ by rw [he₁ i (by exact_mod_cast hi)]; exact hC i (by exact_mod_cast hi))
    (fun i hi hin ↦ by rw [he₂ i]; exact hD i hi (by exact_mod_cast hin))

/-- The physical inverse frame with a smooth cutoff inside the regular band
inherits a uniform spatial derivative budget from the positive evaluated
frequency. Only jets where the cutoff can act enter the bound. -/
theorem exists_oscillator_cutoff_inverse_frame_uniform_spatial_jets
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {U : Set ℝ} (hU : IsOpen U) (hband : Icc (0 : ℝ) (1 / 8) ⊆ U)
    (hR : ContDiffOn ℝ ∞ (oscillatorRegularHillFrame p hP hg) (univ ×ˢ U))
    (hperiod : ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      Periodic (fun θ ↦ oscillatorRegularHillFrame p hP hg (θ, k)) Real.pi)
    (hdet : ∀ θ, ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      (oscillatorRegularHillFrame p hP hg (θ, k)).det ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ℝ} (hK : K < 1 / 8)
    (hχout : ∀ k > K, χ k = 0) (i j : Fin 2) (N : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Space → ℝ) (θ : ℝ),
      ContDiff ℝ ∞ k → (∀ y, 0 < k y) →
      (∀ n, 1 ≤ n → n ≤ N → ∀ y, k y < 1 / 8 → ‖iteratedFDeriv ℝ n k y‖ ≤ D) →
      ∀ n ≤ N, ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ χ (k x) •
          (oscillatorRegularHillFrame p hP hg (θ, k x))⁻¹ i j) y‖ ≤ C := by
  obtain ⟨A, hA, hF⟩ := exists_oscillator_regular_inverse_frame_uniform_jets
    hP hg hU hband hR hperiod hdet i j N
  obtain ⟨B, hB, hχb⟩ := exists_compact_jet_bound
    (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 8)) hχ N
  let C := (N.factorial : ℝ) * A * D ^ N
  let J := (N.factorial : ℝ) * B * D ^ N
  refine ⟨2 ^ N * (J * C), by positivity, fun k θ hk hpos hkb n hn y ↦ ?_⟩
  by_cases hy : k y < 1 / 8
  · let F (q : AngleFrequency) := (oscillatorRegularHillFrame p hP hg q)⁻¹ i j
    let G (x : Space) := (θ, k x)
    have hG : ContDiff ℝ ∞ G := contDiff_const.prodMk hk
    have hz : k y ∈ Ioo (0 : ℝ) (1 / 8) := ⟨hpos y, hy⟩
    obtain ⟨hFs, hFb⟩ := hF θ (k y) hz
    have hGs (l : ℕ) (hl : 1 ≤ l) (hlN : l ≤ N) :
        ‖iteratedFDeriv ℝ l G y‖ ≤ D := by
      refine (norm_iteratedFDeriv_prod_le_max (contDiff_const (c := θ)) hk l y).trans (max_le ?_ ?_)
      · rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hl), Pi.zero_apply, norm_zero]
        exact zero_le_one.trans hD
      · exact hkb l hl hlN y hy
    have hp (l : ℕ) (hl : 1 ≤ l) : D ≤ D ^ l := by
      simpa only [pow_one] using pow_le_pow_right₀ hD hl
    have hC' (l : ℕ) (hl : l ≤ N) : ‖iteratedFDeriv ℝ l (F ∘ G) y‖ ≤ C := by
      apply (norm_iteratedFDeriv_comp_le_local (f := G) (x := y) (n := l) (D := D)
        (hFs.of_le (by simp)) hG
        (fun j hj ↦ hFb j (hj.trans hl)) (fun j hj hjl ↦
          (hGs j hj (hjl.trans hl)).trans (hp j hj))).trans
      dsimp only [C]
      gcongr
    have hJ' (l : ℕ) (hl : l ≤ N) : ‖iteratedFDeriv ℝ l (χ ∘ k) y‖ ≤ J := by
      apply (norm_iteratedFDeriv_comp_le hχ hk (by simp : (l : ℕ∞ω) ≤ ∞) y
        (fun j hj ↦ hχb j (hj.trans hl) (k y) (Ioo_subset_Icc_self hz))
        (fun j hj hjl ↦ (hkb j hj (hjl.trans hl) y hy).trans (hp j hj))).trans
      dsimp only [J]
      gcongr
    change ‖iteratedFDeriv ℝ n (fun x ↦ (χ ∘ k) x • (F ∘ G) x) y‖ ≤ _
    obtain ⟨V, hV, hyV, hFV⟩ := (hFs.comp y hG.contDiffAt).contDiffOn'
      (m := (n : ℕ∞ω)) (by simp) (by simp)
    simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hFV
    have hχV : ContDiffOn ℝ n (χ ∘ k) V := ((hχ.comp hk).of_le (by simp)).contDiffOn
    have he (l : ℕ) : iteratedFDerivWithin ℝ l (F ∘ G) V y =
        iteratedFDeriv ℝ l (F ∘ G) y :=
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        ((hFs.comp y hG.contDiffAt).of_le (by simp)) hyV
    have heχ (l : ℕ) : iteratedFDerivWithin ℝ l (χ ∘ k) V y =
        iteratedFDeriv ℝ l (χ ∘ k) y :=
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        ((hχ.comp hk).contDiffAt.of_le (by simp)) hyV
    have heprod : iteratedFDerivWithin ℝ n
        (fun x ↦ (χ ∘ k) x • (F ∘ G) x) V y =
        iteratedFDeriv ℝ n (fun x ↦ (χ ∘ k) x • (F ∘ G) x) y :=
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        (((hχ.comp hk).contDiffAt.smul (hFs.comp y hG.contDiffAt)).of_le (by simp)) hyV
    rw [← heprod]
    apply (norm_iteratedFDerivWithin_smul_le hχV hFV hV.uniqueDiffOn hyV le_rfl).trans
    calc
      _ ≤ ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * J * C := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        rw [heχ, he (n - l)]
        gcongr
        · exact hJ' l (hl'.trans hn)
        · exact hC' (n - l) ((Nat.sub_le _ _).trans hn)
      _ = 2 ^ n * (J * C) := by
        simp_rw [mul_assoc]
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  · have he : (fun x ↦ χ (k x) • (oscillatorRegularHillFrame p hP hg (θ, k x))⁻¹ i j)
        =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hk.continuous.continuousAt.eventually (Ioi_mem_nhds (hK.trans_le (le_of_not_gt hy)))]
        with x hx
      rw [hχout _ hx, zero_smul]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (norm_iteratedFDeriv_const_le (0 : ℂ) n y).trans
      (show ‖(0 : ℂ)‖ ≤ 2 ^ N * (J * C) by rw [norm_zero]; positivity)


private theorem norm_iteratedFDeriv_finset_sum_le {ι : Type*} {s : Finset ι}
    {f : ι → Space → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (n : ℕ) (y : Space) :
    ‖iteratedFDeriv ℝ n (fun x ↦ ∑ i ∈ s, f i x) y‖ ≤
      ∑ i ∈ s, ‖iteratedFDeriv ℝ n (f i) y‖ := by
  rw [iteratedFDeriv_fun_sum_apply (fun i hi ↦
    ((hf i hi).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt)]
  exact norm_sum_le _ _

/-- The regularized physical dispersion has bounded spatial derivatives
where its positive scale times the dispersion stays in a fixed bounded band.
The constants depend on the uniform metric jets and ellipticity. -/
theorem exists_uniform_graph_scaled_dispersion_spatial_jets
    {ι : Type*} {g : ι → Fin 3 → Fin 3 → Space → ℝ}
    {c M K : ℝ} {N : ℕ} (hc : 0 < c) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hs : ∀ h i j, ContDiff ℝ ∞ (g h i j))
    (hq : ∀ h y (ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h i j y * (ξ i * ξ j) ∧
      ∑ i, ∑ j, g h i j y * (ξ i * ξ j) ≤ (9 * M) * ‖ξ‖ ^ 2)
    (hj : ∀ h i j n, n ≤ N → ∀ y, ‖iteratedFDeriv ℝ n (g h i j) y‖ ≤ M) :
    ∃ D ≥ (1 : ℝ), ∀ h (H : ℝ) (ξ : Space), 0 < H →
      let k y := H * narrowGapFrequency (fun x ↦ Matrix.of fun i j ↦ g h i j x) 1 y (fun i ↦ ξ i)
      ContDiff ℝ ∞ k ∧ (∀ y, 0 < k y) ∧
      ∀ n, 1 ≤ n → n ≤ N → ∀ y, k y < K → ‖iteratedFDeriv ℝ n k y‖ ≤ D := by
  let c₀ := min 1 c
  have hc₀ : 0 < c₀ := lt_min zero_lt_one hc
  let Sqrt (u : ℝ) := Real.sqrt
    (c₀ / 2 + Real.smoothTransition ((4 * u / c₀) - 2) * (u - c₀ / 2))
  have hSqrtEq (u : ℝ) (hu : c₀ ≤ u) : Sqrt u = Real.sqrt u := by
    have he : 1 ≤ 4 * u / c₀ - 2 := by
      have h := (le_div_iff₀ hc₀).2 (show 3 * c₀ ≤ 4 * u by linarith only [hc₀, hu])
      linarith only [h]
    dsimp only [Sqrt]
    rw [Real.smoothTransition.one_of_one_le he, one_mul, add_sub_cancel]
  have hSs : ContDiff ℝ ∞ Sqrt := by
    have hT : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.smoothTransition ((4 * u / c₀) - 2)) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const c₀).sub contDiff_const)
    apply (contDiff_const.add (hT.mul (contDiff_id.sub contDiff_const))).sqrt
    intro u
    apply ne_of_gt
    by_cases hu : u ≤ c₀ / 2
    · have hh : 4 * u / c₀ - 2 ≤ 0 := by
        have hh' := (div_le_iff₀ hc₀).2 (show 4 * u ≤ 2 * c₀ by linarith only [hu])
        linarith only [hh']
      rw [Real.smoothTransition.zero_of_nonpos hh, zero_mul, add_zero]
      positivity
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hu)))
  obtain ⟨A, hA, hAb⟩ := exists_compact_jet_bound
    (isCompact_Icc (a := c₀) (b := 9 * M + 1)) hSs N
  let D := 1 + (K / Real.sqrt c₀) * ((N.factorial : ℝ) * A * (9 * M) ^ N)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D, hD, fun h H ξ hH ↦ ?_⟩
  intro k
  let L := 1 + ‖ξ‖ ^ 2
  have hL : 0 < L := by dsimp only [L]; positivity
  let W (i j : Fin 3) := (ξ i * ξ j) / L
  let v (y : Space) := L⁻¹ + ∑ i, ∑ j, W i j * g h i j y
  have hv : ContDiff ℝ ∞ v :=
    contDiff_const.add (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const.mul (hs h i j)))
  have hvEq (y : Space) : L * v y = 1 + ∑ i, ∑ j, g h i j y * (ξ i * ξ j) := by
    simp only [v, mul_add, mul_inv_cancel₀ hL.ne', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [W]
    rw [← mul_assoc, mul_div_cancel₀ _ hL.ne', mul_comm]
  have hvB (y : Space) : v y ∈ Icc c₀ (9 * M + 1) := by
    have hmin₁ : c₀ ≤ 1 := min_le_left _ _
    have hmin₂ : c₀ ≤ c := min_le_right _ _
    constructor
    · apply le_of_mul_le_mul_left _ hL
      rw [hvEq]
      calc
        L * c₀ = c₀ + c₀ * ‖ξ‖ ^ 2 := by dsimp only [L]; ring
        _ ≤ 1 + c * ‖ξ‖ ^ 2 := add_le_add hmin₁ (mul_le_mul_of_nonneg_right hmin₂ (sq_nonneg _))
        _ ≤ _ := add_le_add le_rfl (hq h y ξ).1
    · apply le_of_mul_le_mul_left _ hL
      rw [hvEq]
      calc
        _ ≤ 1 + (9 * M) * ‖ξ‖ ^ 2 := add_le_add le_rfl (hq h y ξ).2
        _ ≤ L * (9 * M + 1) := by
          dsimp only [L]
          nlinarith only [show 0 ≤ 9 * M by positivity, sq_nonneg ‖ξ‖]
  let s := H * Real.sqrt L
  have hs₀ : 0 < s := mul_pos hH (Real.sqrt_pos_of_pos hL)
  have hkE : k = fun y ↦ s * Sqrt (v y) := by
    funext y
    change H * Real.sqrt (1 ^ 2 + ∑ i, ∑ j, g h i j y * ξ i * ξ j) = _
    simp_rw [mul_assoc]
    rw [one_pow, ← hvEq, Real.sqrt_mul hL.le, hSqrtEq _ (hvB y).1]
    exact (mul_assoc _ _ _).symm
  refine ⟨hkE.symm ▸ contDiff_const.mul (hSs.comp hv), fun y ↦ ?_, fun n hn hnN y hy ↦ ?_⟩
  · rw [hkE]
    change 0 < s * Sqrt (v y)
    rw [hSqrtEq _ (hvB y).1]
    exact mul_pos hs₀ (Real.sqrt_pos_of_pos (hc₀.trans_le (hvB y).1))
  have hW (i j : Fin 3) : |W i j| ≤ 1 := by
    have hξ (i : Fin 3) : |ξ i| ≤ ‖ξ‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le ξ i
    dsimp only [W]
    rw [abs_div, abs_of_pos hL, div_le_one hL, abs_mul]
    exact (by
      rw [pow_two]
      exact mul_le_mul (hξ i) (hξ j) (abs_nonneg _) (norm_nonneg _)
      : |ξ i| * |ξ j| ≤ ‖ξ‖ ^ 2).trans (le_add_of_nonneg_left zero_le_one)
  have hvj (l : ℕ) (hl : 1 ≤ l) (hlN : l ≤ N) :
      ‖iteratedFDeriv ℝ l v y‖ ≤ (9 * M) ^ l := by
    have hsum := (norm_iteratedFDeriv_finset_sum_le (s := Finset.univ)
      (f := fun i x ↦ ∑ j, W i j * g h i j x)
      (fun i _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul (hs h i j)) l y)
    have he : v = fun x ↦ (∑ i, ∑ j, W i j * g h i j x) + L⁻¹ := by
      funext x
      exact add_comm _ _
    rw [he, iteratedFDeriv_add_const_apply hl]
    refine hsum.trans (le_trans ?_ (by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 9 * M by linarith only [hM]) hl))
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, M := by
        refine Finset.sum_le_sum fun i _ ↦
          (norm_iteratedFDeriv_finset_sum_le (fun j _ ↦ contDiff_const.mul (hs h i j)) l y).trans ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [show (fun x ↦ W i j * g h i j x) = (fun x ↦ W i j • g h i j x) from rfl,
          iteratedFDeriv_const_smul_apply' ((hs h i j).contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hW i j)).trans (hj h i j l hlN y))
      _ = _ := by simp; ring
  have hsj : ‖iteratedFDeriv ℝ n (Sqrt ∘ v) y‖ ≤ (N.factorial : ℝ) * A * (9 * M) ^ N := by
    apply (norm_iteratedFDeriv_comp_le hSs hv (by simp : (n : ℕ∞ω) ≤ ∞) y
      (fun l hl ↦ hAb l (hl.trans hnN) (v y) (hvB y))
      (fun l hl hl' ↦ hvj l hl (hl'.trans hnN))).trans
    gcongr
    linarith only [hM]
  have hscale : s ≤ K / Real.sqrt c₀ := by
    apply (le_div_iff₀ (Real.sqrt_pos_of_pos hc₀)).2
    calc
      s * Real.sqrt c₀ ≤ s * Sqrt (v y) := by
        rw [hSqrtEq _ (hvB y).1]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvB y).1) hs₀.le
      _ = k y := by rw [hkE]
      _ ≤ K := hy.le
  rw [hkE, show (fun y ↦ s * Sqrt (v y)) = fun y ↦ s • (Sqrt ∘ v) y from rfl,
    iteratedFDeriv_const_smul_apply' ((hSs.comp hv).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos hs₀]
  exact (mul_le_mul hscale hsj (norm_nonneg _) (div_nonneg hK (Real.sqrt_nonneg _))).trans
    (le_add_of_nonneg_left zero_le_one)


/-- Common metric bounds imply spatial symbol bounds for the cutoff inverse
of the oscillator frame at the physical graph dispersion. The constants are
jointly uniform in the graph index, positive scale, covector, and angle. -/
theorem exists_uniform_graph_cutoff_inverse_frame_spatial_jets
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {U : Set ℝ} (hU : IsOpen U) (hband : Icc (0 : ℝ) (1 / 8) ⊆ U)
    (hR : ContDiffOn ℝ ∞ (oscillatorRegularHillFrame p hP hg) (univ ×ˢ U))
    (hperiod : ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      Periodic (fun θ ↦ oscillatorRegularHillFrame p hP hg (θ, k)) Real.pi)
    (hdet : ∀ θ, ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      (oscillatorRegularHillFrame p hP hg (θ, k)).det ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ℝ} (hK : K < 1 / 8)
    (hχout : ∀ k > K, χ k = 0) (i j : Fin 2)
    {ι : Type*} {m : ι → Fin 3 → Fin 3 → Space → ℝ}
    {c M : ℝ} {N : ℕ} (hc : 0 < c) (hM : 1 ≤ M)
    (hs : ∀ h l r, ContDiff ℝ ∞ (m h l r))
    (hq : ∀ h y (ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ ∑ l, ∑ r, m h l r y * (ξ l * ξ r) ∧
      ∑ l, ∑ r, m h l r y * (ξ l * ξ r) ≤ (9 * M) * ‖ξ‖ ^ 2)
    (hj : ∀ h l r n, n ≤ N → ∀ y, ‖iteratedFDeriv ℝ n (m h l r) y‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ h (θ H : ℝ) (ξ : Space), 0 < H →
      let k y := H * narrowGapFrequency (fun x ↦ Matrix.of fun l r ↦ m h l r x) 1 y (fun l ↦ ξ l)
      ∀ n ≤ N, ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ χ (k x) •
          (oscillatorRegularHillFrame p hP hg (θ, k x))⁻¹ i j) y‖ ≤ C := by
  obtain ⟨D, hD, hdisp⟩ :=
    exists_uniform_graph_scaled_dispersion_spatial_jets hc hM (by norm_num : 0 ≤ (1 : ℝ) / 8)
      hs hq hj
  obtain ⟨C, hC, hframe⟩ := exists_oscillator_cutoff_inverse_frame_uniform_spatial_jets
    hP hg hU hband hR hperiod hdet hχ hK hχout i j N hD
  refine ⟨C, hC, fun h θ H ξ hH ↦ ?_⟩
  intro k
  obtain ⟨hs', hp, hder⟩ := hdisp h H ξ hH
  exact hframe k θ hs' hp hder


end InverseFrame

section TrialInverseFrame

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

open scoped Matrix.Norms.Operator

/-- For actual graph trials with common reflected coefficients, the cutoff
inverse oscillator frame has one spatial jet budget for every admissible
starting scale. Regularity, periodicity and invertibility of the oscillator
frame on its regular band are the inputs supplied by
`exists_oscillator_regular_hill_frame_band`. -/
theorem exists_graph_trial_uniform_cutoff_inverse_frame_bounds
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {U : Set ℝ} (hU : IsOpen U) (hband : Icc (0 : ℝ) (1 / 8) ⊆ U)
    (hR : ContDiffOn ℝ ∞ (oscillatorRegularHillFrame p hP hg) (univ ×ˢ U))
    (hperiod : ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      Periodic (fun θ ↦ oscillatorRegularHillFrame p hP hg (θ, k)) Real.pi)
    (hdet : ∀ θ, ∀ k ∈ Icc (0 : ℝ) (1 / 8),
      (oscillatorRegularHillFrame p hP hg (θ, k)).det ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ℝ} (hK : K < 1 / 8)
    (hχout : ∀ k > K, χ k = 0) (i j : Fin 2) :
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      ∀ (a : ℝ) (ξ : Space),
        let k y := sourceScheduleScale h δ a *
          narrowGapFrequency (fun x ↦ Matrix.of fun l r ↦
            graphGlobalMatrix t₀ η hr hrR graph.ψ l r (a, x)) 1 y (fun l ↦ ξ l)
        ∀ n ≤ 102, ∀ y,
          ‖iteratedFDeriv ℝ n (fun x ↦ χ (k x) •
            (oscillatorRegularHillFrame p hP hg (acousticFastPhase h δ a, k x))⁻¹ i j) y‖ ≤ C := by
  let S := Σ h : Ioo (0 : ℝ) h₀, {graph : RegularGraphTrial h.val δ t₀ //
    graph.r = R ∧ w ≤ graph.wMin ∧ ε ≤ graph.ε ∧
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h.val δ q.1), q))}
  let m (v : S × ℝ) (l k : Fin 3) (y : Space) :=
    graphGlobalMatrix t₀ η hr hrR v.1.2.val.ψ l k (v.2, y)
  obtain ⟨c, hc, D, hD, hb⟩ :=
    exists_graph_trial_uniform_metric_bounds rate L hη hr hrR hw hε hscale hf hbd
  have hm (v : S) := hb v.1.val v.1.property v.2.val
    v.2.property.1 v.2.property.2.1 v.2.property.2.2.1 v.2.property.2.2.2
  have hms (v : S × ℝ) (l k : Fin 3) : ContDiff ℝ ∞ (m v l k) :=
    (((hm v.1).2.1) l k).comp (contDiff_const.prodMk contDiff_id)
  have hmb (v : S × ℝ) l k n (hn : n ≤ 102) y :
      ‖iteratedFDeriv ℝ n (m v l k) y‖ ≤ D :=
    (norm_iteratedFDeriv_graph_spatial_slice_le ((hm v.1).2.1 l k) v.2 y n).trans
      (((hm v.1).2.2.2.2.2.1 n hn (v.2, y)).2 l k)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_graph_cutoff_inverse_frame_spatial_jets
    hP hg hU hband hR hperiod hdet hχ hK hχout i j hc hD hms
    (fun v y ξ ↦ (hm v.1).2.2.2.1 (v.2, y) ξ) hmb
  refine ⟨C, hC, fun h hh graph hr' hw' hε' he a ξ ↦ ?_⟩
  let v : S := ⟨⟨h, hh⟩, ⟨graph, hr', hw', hε', he⟩⟩
  exact hbound (v, a) (acousticFastPhase h δ a) (sourceScheduleScale h δ a) ξ
    (mul_pos hh.1 (Real.exp_pos _))

end TrialInverseFrame

end NLW
