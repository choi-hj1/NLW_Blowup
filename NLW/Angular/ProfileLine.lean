module

public import NLW.Angular.ProfileJets
public import NLW.Angular.LineWave

import NLW.Angular.CircleDecay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rapid slow profiles on cyclic Fourier lines

Differentiation in the slow variables commutes with circle Fourier extraction.
Periodic integration by parts then provides the frequency weights.
-/

public section

open Set MeasureTheory ContinuousMultilinearMap
open scoped ContDiff BigOperators

namespace NLW

private theorem iteratedFDeriv_prod_mk_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) (n : ℕ) (z : E) (t : ℝ) :
    iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z =
      (iteratedFDeriv ℝ n g (z, t)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ E ℝ) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have h : ContDiff ℝ ∞ (fun p : E × ℝ ↦ g (p + (0, t))) :=
    hg.comp (contDiff_id.add contDiff_const)
  have he : (fun y ↦ g (y, t)) = (fun p : E × ℝ ↦ g (p + (0, t))) ∘ L := by
    funext y
    simp [L]
  rw [he, L.iteratedFDeriv_comp_right h z (by simp), iteratedFDeriv_comp_add_right]
  simp [L]

private theorem contDiff_fourier_integrand {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (k : ℤ) :
    ContDiff ℝ ∞ (fun p : ProfilePoint × ℝ ↦
      AddCircle.fourier (-k) (p.2 : AddCircle (2 * Real.pi)) • g p) := by
  have hreal : ContDiff ℝ ∞ (fun p : ProfilePoint × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  simp only [AddCircle.fourier_coe_apply, smul_eq_mul]
  fun_prop

private theorem line_fourier_coeff_eq_integral (f : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos f k =
      (1 / (2 * Real.pi)) • ∫ t in Ioc 0 (2 * Real.pi),
        AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi)) • f t := by
  simp only [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourier_coe_apply, sub_zero,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Each Fourier coefficient of an ambient smooth slow-angle family is smooth in the
slow variables. -/
theorem contDiff_line_fourier_coeff {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (k : ℤ) :
    ContDiff ℝ ∞ (fun z ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ g (z, t)) k) := by
  simp only [line_fourier_coeff_eq_integral]
  let F := fun p : ProfilePoint × ℝ ↦
    AddCircle.fourier (-k) (p.2 : AddCircle (2 * Real.pi)) • g p
  have h := ContDiff.parametric_integral (μ := volume) (f := Function.curry F)
    (k := Icc 0 (2 * Real.pi)) (s₀ := Ioc 0 (2 * Real.pi))
    isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top.ne)
    (by rw [Function.uncurry_curry]; exact contDiff_fourier_integrand hg k)
  simpa only [F, Function.curry] using h.const_smul (1 / (2 * Real.pi))

private theorem iteratedFDeriv_line_integral {F : ProfilePoint × ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (z : ProfilePoint) (v : Fin n → ProfilePoint) :
    iteratedFDeriv ℝ n (fun y ↦ ∫ t in Ioc 0 (2 * Real.pi), F (y, t)) z v =
      ∫ t in Ioc 0 (2 * Real.pi), iteratedFDeriv ℝ n (fun y ↦ F (y, t)) z v := by
  let U := Metric.ball z 1
  let K := Ioc 0 (2 * Real.pi)
  let L := ContinuousLinearMap.inl ℝ ProfilePoint ℝ
  let P := ftaylorSeries ℝ F
  have hcompact : IsCompact (Metric.closedBall z 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hUK : U ×ˢ K ⊆ Metric.closedBall z 1 ×ˢ Icc 0 (2 * Real.pi) :=
    prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self
  have hbound (i : ℕ) : ∃ C : ℝ, ∀ p ∈ U ×ˢ K, ‖P p i‖ ≤ C := by
    have hc : Continuous (fun p ↦ ‖P p i‖) :=
      (hF.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨C, hC⟩ := (hcompact.image hc).bddAbove
    exact ⟨C, fun p hp ↦ hC ⟨p, hUK hp, rfl⟩⟩
  choose C hC using hbound
  have hTaylor := hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (μ := volume) (s := U) (t := K) (F := Function.curry F) (p := P)
    (n := ∞) Metric.isOpen_ball (isCompact_Icc.isSeparable.mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 2 * Real.pi)))
    measurableSet_Ioc (measure_Ioc_lt_top.ne)
    (by rw [Function.uncurry_curry]; exact hF.ftaylorSeries.hasFTaylorSeriesUpToOn (U ×ˢ K))
    (fun y hy t ht i _ ↦ hC i (y, t) ⟨hy, ht⟩)
  have hz : z ∈ U := Metric.mem_ball_self zero_lt_one
  have hjet := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
    Metric.isOpen_ball.uniqueDiffOn hz
  rw [iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hz] at hjet
  change (∫ t in K, (P (z, t) n).compContinuousLinearMap (fun _ ↦ L)) =
      iteratedFDeriv ℝ n (fun y ↦ ∫ t in K, F (y, t)) z at hjet
  rw [← hjet, ContinuousMultilinearMap.integral_apply]
  · simp only [iteratedFDeriv_prod_mk_left hF, P, ftaylorSeries]
    rfl
  · have hc : Continuous (fun t ↦ (P (z, t) n).compContinuousLinearMap (fun _ ↦ L)) :=
      (compContinuousLinearMapL (fun _ : Fin n ↦ L)).continuous.comp
        ((hF.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id))
    exact hc.continuousOn.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self (measure_Ioc_lt_top.ne)

/-- Slow derivatives of the circle coefficient are the corresponding circle coefficients
of the evaluated slow derivatives. -/
theorem iteratedFDeriv_line_fourier_coeff {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) (k : ℤ) (z : ProfilePoint) (v : Fin n → ProfilePoint) :
    iteratedFDeriv ℝ n (fun y ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ g (y, t)) k)
        z v =
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v) k := by
  simp only [line_fourier_coeff_eq_integral]
  let F := fun p : ProfilePoint × ℝ ↦
    AddCircle.fourier (-k) (p.2 : AddCircle (2 * Real.pi)) • g p
  have hF : ContDiff ℝ ∞ F := contDiff_fourier_integrand hg k
  have hi := ContDiff.parametric_integral (μ := volume) (f := Function.curry F)
    isCompact_Icc (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 2 * Real.pi))
    (measure_Ioc_lt_top.ne) (by rwa [Function.uncurry_curry])
  change ContDiff ℝ ∞ (fun y ↦ ∫ t in Ioc 0 (2 * Real.pi), F (y, t)) at hi
  have he := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := n) (x := z)
    (a := 1 / (2 * Real.pi)) (hi.of_le (by simp)).contDiffAt
  simp only [F] at he
  rw [he, smul_apply]
  have hint := iteratedFDeriv_line_integral hF n z v
  simp only [F] at hint
  rw [hint]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  let L := (ContinuousLinearMap.mul ℝ ℂ) (AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi)))
  have hs : ContDiff ℝ ∞ (fun y ↦ g (y, t)) := hg.comp (contDiff_prodMk_left t)
  exact congrArg (fun A : ProfilePoint [×n]→L[ℝ] ℂ ↦ A v)
    (L.iteratedFDeriv_comp_left hs.contDiffAt (by simp))

/-- The slow differentiation formula also holds within the closed time half-space,
including at the initial time. -/
theorem iteratedFDerivWithin_line_wave_coefficients_zsmul {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) {q : WaveLattice} (hq : q.1 ≠ 0)
    (a : ℝ) (n : ℕ) (k : ℤ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (v : Fin n → ProfilePoint) :
    iteratedFDerivWithin ℝ n (fun y ↦ lineWaveCoefficients q (fun t ↦ g (y, t)) (k • q))
        (profileDomain a) z v =
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v) k := by
  simp only [line_wave_coefficients_apply_zsmul hq]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    ((contDiff_line_fourier_coeff hg k).of_le (by simp)).contDiffAt hz]
  exact iteratedFDeriv_line_fourier_coeff hg n k z v

private theorem angle_deriv_joint_jet {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (n m : ℕ) (z : ProfilePoint) (v : Fin n → ProfilePoint) :
    ∃ w : Fin (n + m) → ProfilePoint × ℝ,
      (∏ i, ‖w i‖) = (∏ i, ‖v i‖) ∧
      iteratedDeriv m (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v) =
        (fun t ↦ iteratedFDeriv ℝ (n + m) g (z, t) w) := by
  induction m with
  | zero =>
    refine ⟨fun i ↦ (v i, 0), ?_, ?_⟩
    · simp
    · simp only [iteratedDeriv_zero, iteratedFDeriv_prod_mk_left hg]
      rfl
  | succ m ih =>
    obtain ⟨w, hw, hjet⟩ := ih
    refine ⟨Fin.cons (0, 1) w, ?_, ?_⟩
    · change (∏ i : Fin ((n + m) + 1), ‖(Fin.cons ((0, 1) : ProfilePoint × ℝ) w : Fin ((n + m) + 1) → _) i‖) = _
      rw [Fin.prod_univ_succ]
      simp [hw]
    rw [iteratedDeriv_succ, hjet]
    funext t
    have hd := hg.differentiable_iteratedFDeriv (m := n + m)
      (by exact_mod_cast (ENat.natCast_lt_top (n + m))) (z, t)
    have hcomp := (hd.hasFDerivAt.continuousMultilinear_apply_const w).comp t
      (hasFDerivAt_prodMk_right z t)
    rw [show deriv (fun s ↦ iteratedFDeriv ℝ (n + m) g (z, s) w) t = _ from
      hcomp.hasDerivAt.deriv]
    change _ = iteratedFDeriv ℝ ((n + m) + 1) g (z, t) (Fin.cons (0, 1) w)
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private theorem contDiff_slow_jet_angle {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) (z : ProfilePoint) (v : Fin n → ProfilePoint) :
    ContDiff ℝ ∞ (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v) := by
  let w : Fin n → ProfilePoint × ℝ := fun i ↦ (v i, 0)
  simp only [iteratedFDeriv_prod_mk_left hg]
  exact (ContinuousMultilinearMap.apply ℝ _ ℂ w).contDiff.comp
    ((hg.iteratedFDeriv_right (i := n) (m := ∞) (by simp)).comp (contDiff_prodMk_right z))

private theorem exists_weighted_slow_jet_fourier_bound {a : ℝ} {S : Set (ℝ × ℝ)}
    {g : ProfilePoint × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDeriv ℝ n g (z, t)‖ ≤ C)
    (n j b c : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ profileDomain a, ∀ k : ℤ, ∀ v : Fin n → ProfilePoint,
      ((1 + |(k : ℝ)|) ^ j * profileSlowWeight S b c z) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v) k‖ ≤ B * ∏ i, ‖v i‖ := by
  obtain ⟨C₀, hC₀⟩ := hbound n b c
  obtain ⟨Cⱼ, hCⱼ⟩ := hbound (n + j) b c
  let C := max 0 (max C₀ Cⱼ)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨2 ^ j * C, by positivity, fun z hz k v ↦ ?_⟩
  let W := profileSlowWeight S b c z
  let H := fun t ↦ iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight S b c z)
  let M := (C * ∏ i, ‖v i‖) / W
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hC (by positivity)) hW.le
  have hangle (m : ℕ)
      (hm : ∀ t ∈ Icc 0 (2 * Real.pi), W * ‖iteratedFDeriv ℝ (n + m) g (z, t)‖ ≤ C) :
      ∀ t ∈ Icc 0 (2 * Real.pi), ‖iteratedDeriv m H t‖ ≤ M := by
    obtain ⟨w, hw, hjet⟩ := angle_deriv_joint_jet hg n m z v
    intro t ht
    change ‖iteratedDeriv m H t‖ ≤ (C * ∏ i, ‖v i‖) / W
    rw [show iteratedDeriv m H = _ from hjet]
    apply (le_div_iff₀ hW).2
    calc
      _ ≤ (‖iteratedFDeriv ℝ (n + m) g (z, t)‖ * ∏ i, ‖w i‖) * W :=
        mul_le_mul_of_nonneg_right ((iteratedFDeriv ℝ (n + m) g (z, t)).le_opNorm w) hW.le
      _ = (W * ‖iteratedFDeriv ℝ (n + m) g (z, t)‖) * ∏ i, ‖v i‖ := by rw [hw]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm t ht) (by positivity)
  have hpH : Function.Periodic H (2 * Real.pi) := by
    intro t
    have he (s : ℝ) :
        iteratedFDerivWithin ℝ n (fun y ↦ g (y, s)) (profileDomain a) z =
          iteratedFDeriv ℝ n (fun y ↦ g (y, s)) z :=
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
        ((hg.comp (contDiff_prodMk_left s)).of_le (by simp)).contDiffAt hz
    change iteratedFDeriv ℝ n (fun y ↦ g (y, t + 2 * Real.pi)) z v =
      iteratedFDeriv ℝ n (fun y ↦ g (y, t)) z v
    rw [← he (t + 2 * Real.pi), ← he t]
    exact congrArg (fun A : ProfilePoint [×n]→L[ℝ] ℂ ↦ A v)
      (iteratedFDerivWithin_congr (fun y hy ↦ hp y hy t) hz n)
  have h₀ : ∀ t ∈ Icc 0 (2 * Real.pi), ‖H t‖ ≤ M := by
    simpa only [iteratedDeriv_zero] using hangle 0
      (fun t ht ↦ (hC₀ z hz t ht).trans ((le_max_left _ _).trans (le_max_right 0 _)))
  have hⱼ : ∀ t ∈ Icc 0 (2 * Real.pi), ‖iteratedDeriv j H t‖ ≤ M :=
    hangle j (fun t ht ↦ (hCⱼ z hz t ht).trans ((le_max_right _ _).trans (le_max_right 0 _)))
  have hdecay := one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos hpH j
    ((contDiff_slow_jet_angle hg n z v).of_le (by simp)) h₀ hⱼ k
  rw [mul_div_cancel_right₀ _ Real.pi_ne_zero,
    max_eq_right (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))] at hdecay
  change ((1 + |(k : ℝ)|) ^ j * W) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖ ≤ _
  calc
    _ = ((1 + |(k : ℝ)|) ^ j * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖) * W := by ring
    _ ≤ (2 ^ j * M) * W := mul_le_mul_of_nonneg_right hdecay hW.le
    _ = (2 ^ j * C) * ∏ i, ‖v i‖ := by
      rw [mul_assoc, div_mul_cancel₀ _ hW.ne', ← mul_assoc]

/-- A jointly smooth periodic function with all joint jets rapidly decreasing in the slow
weights yields a rapid lattice profile after Fourier extraction and embedding on a line.
The jet bounds need only hold on the slow half-space and one full angle period. -/
theorem rapid_profile_line_wave_coefficients {a : ℝ} {S : Set (ℝ × ℝ)}
    {q : WaveLattice} (hq : q.1 ≠ 0) {g : ProfilePoint × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDeriv ℝ n g (z, t)‖ ≤ C) :
    RapidProfile a S (fun z ↦ lineWaveCoefficients q (fun t ↦ g (z, t))) := by
  have hoff (r : WaveLattice) (hr : r ∉ range (fun k : ℤ ↦ k • q)) :
      (fun z ↦ lineWaveCoefficients q (fun t ↦ g (z, t)) r) = fun _ ↦ 0 := by
    funext z
    exact line_embedding_apply_of_not_mem_range _ hr
  constructor
  · intro r
    by_cases hr : r ∈ range (fun k : ℤ ↦ k • q)
    · obtain ⟨k, rfl⟩ := hr
      simpa only [line_wave_coefficients_apply_zsmul hq] using
        (contDiff_line_fourier_coeff hg k).contDiffOn (s := profileDomain a)
    · rw [hoff r hr]
      exact contDiffOn_const
  · intro n j b c
    obtain ⟨B, hB, hjet⟩ := exists_weighted_slow_jet_fourier_bound hg hp hbound n j b c
    have hq₀ := zero_le_one.trans (one_le_lattice_weight q)
    refine ⟨latticeWeight q ^ j * B, fun z hz r ↦ ?_⟩
    by_cases hr : r ∈ range (fun k : ℤ ↦ k • q)
    · obtain ⟨k, rfl⟩ := hr
      let A := iteratedFDerivWithin ℝ n
        (fun y ↦ lineWaveCoefficients q (fun t ↦ g (y, t)) (k • q)) (profileDomain a) z
      let W := profileSlowWeight S b c z
      let K := (1 + |(k : ℝ)|) ^ j * W
      have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight S b c z)
      have hK : 0 < K := by dsimp [K]; positivity
      have hA : ‖A‖ ≤ B / K := by
        apply opNorm_le_bound (div_nonneg hB hK.le)
        intro v
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hK).2
        rw [mul_comm _ K]
        rw [show A v = _ from
          iteratedFDerivWithin_line_wave_coefficients_zsmul hg hq a n k hz v]
        exact hjet z hz k v
      change (latticeWeight (k • q) ^ j * W) * ‖A‖ ≤ _
      have hw := lattice_weight_le_of_nsmul_eq_zsmul (M := 1) Nat.one_pos (one_nsmul (k • q))
      calc
        _ ≤ ((latticeWeight q * (1 + |(k : ℝ)|)) ^ j * W) * ‖A‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight _)) hw _) hW.le)
            (norm_nonneg _)
        _ = latticeWeight q ^ j * (K * ‖A‖) := by simp only [mul_pow, K, mul_assoc]
        _ ≤ latticeWeight q ^ j * B :=
          mul_le_mul_of_nonneg_left (by rwa [mul_comm, ← le_div_iff₀ hK]) (pow_nonneg hq₀ _)
    · rw [hoff r hr]
      have hz' : ‖iteratedFDerivWithin ℝ n (fun _ : ProfilePoint ↦ (0 : ℂ))
          (profileDomain a) z‖ = 0 := by
        cases n with
        | zero => simp only [norm_iteratedFDerivWithin_zero, norm_zero]
        | succ n => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n)]; exact norm_zero
      rw [hz', mul_zero]
      exact mul_nonneg (pow_nonneg hq₀ _) hB

/-- The real-valued version, using the isometric inclusion of the reals into the complex
numbers before taking Fourier coefficients. -/
theorem rapid_profile_line_wave_coefficients_real {a : ℝ} {S : Set (ℝ × ℝ)}
    {q : WaveLattice} (hq : q.1 ≠ 0) {g : ProfilePoint × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDeriv ℝ n g (z, t)‖ ≤ C) :
    RapidProfile a S (fun z ↦ lineWaveCoefficients q (fun t ↦ (g (z, t) : ℂ))) := by
  refine rapid_profile_line_wave_coefficients hq (g := Complex.ofRealLI ∘ g)
    (Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hg)
    (fun z hz t ↦ congrArg Complex.ofReal (hp z hz t)) ?_
  intro n b c
  obtain ⟨C, hC⟩ := hbound n b c
  refine ⟨C, fun z hz t ht ↦ ?_⟩
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (by simp)]
  exact hC z hz t ht

end NLW
