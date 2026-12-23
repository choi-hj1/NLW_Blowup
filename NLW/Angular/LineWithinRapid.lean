module

public import NLW.Angular.ProfileJets
public import NLW.Angular.ForcedLineEquation

import NLW.Angular.WithinIntegration
import NLW.Angular.CircleDecay
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rapid Fourier profiles on a closed time half-space

Within differentiation commutes with circle Fourier extraction. Angle differentiation
of the resulting slow jets uses only joint jets on the closed domain.
-/

public section

open Set MeasureTheory ContinuousMultilinearMap
open scoped ContDiff BigOperators Pointwise

namespace NLW

private theorem convex_slow_domain (a : ℝ) : Convex ℝ (profileDomain a) :=
  (convex_Ici a).prod convex_univ

private theorem uniqueDiffOn_joint_domain (a : ℝ) :
    UniqueDiffOn ℝ (profileDomain a ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ

private theorem iteratedFDerivWithin_slow_slice
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℝ} {g : ProfilePoint × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (t : ℝ) :
    iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z =
      (iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ ProfilePoint ℝ) := by
  let A : ProfilePoint →ᴬ[ℝ] ProfilePoint × ℝ :=
    { toFun := fun x ↦ (x, t)
      linear := LinearMap.inl ℝ ProfilePoint ℝ
      map_vadd' _ _ := by simp
      cont := continuous_id.prodMk continuous_const }
  have h := ((hg.ftaylorSeriesWithin (uniqueDiffOn_joint_domain a)).comp_continuousAffineMap A).mono
    (show profileDomain a ⊆ A ⁻¹' (profileDomain a ×ˢ univ) from
      fun x hx ↦ ⟨hx, mem_univ t⟩)
  exact (h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
    (uniqueDiffOn_profile_domain a) hz).symm

private theorem line_fourier_coeff_eq_unit_integral (f : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos f k =
      ∫ u in (0 : ℝ)..1,
        AddCircle.fourier (-k) ((2 * Real.pi * u : ℝ) : AddCircle (2 * Real.pi)) •
          f (2 * Real.pi * u) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  let F := fun t : ℝ ↦ AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi)) • f t
  change _ = ∫ u in (0 : ℝ)..1, F (2 * Real.pi * u)
  rw [intervalIntegral.integral_comp_mul_left F Real.two_pi_pos.ne', mul_zero, mul_one, one_div]

private theorem contDiff_line_character (k : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi)) : ℂ)) := by
  have hreal : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  simp only [AddCircle.fourier_coe_apply]
  fun_prop

private theorem contDiffOn_scaled_fourier_integrand
    {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ)) (k : ℤ) :
    ContDiffOn ℝ ∞
      (fun p : ProfilePoint × ℝ ↦
        AddCircle.fourier (-k) ((2 * Real.pi * p.2 : ℝ) : AddCircle (2 * Real.pi)) •
          g (p.1, 2 * Real.pi * p.2)) (profileDomain a ×ˢ univ) := by
  have ht : ContDiff ℝ ∞ (fun p : ProfilePoint × ℝ ↦ 2 * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  have hf : ContDiffOn ℝ ∞ (fun p : ProfilePoint × ℝ ↦ g (p.1, 2 * Real.pi * p.2))
      (profileDomain a ×ˢ univ) := hg.comp (contDiff_fst.prodMk ht).contDiffOn
    (fun p hp ↦ (⟨hp.1, mem_univ _⟩ : (p.1, 2 * Real.pi * p.2) ∈ profileDomain a ×ˢ univ))
  exact ((contDiff_line_character k).comp ht).contDiffOn.smul hf

/-- Fourier extraction of a jointly smooth family on the closed half-space is smooth
within the slow half-space. -/
theorem contDiffOn_line_fourier_coeff {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ)) (k : ℤ) :
    ContDiffOn ℝ ∞ (fun z ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ g (z, t)) k)
      (profileDomain a) := by
  simp only [line_fourier_coeff_eq_unit_integral]
  apply contDiffOn_unit_intervalIntegral (convex_slow_domain a) (uniqueDiffOn_profile_domain a)
  exact (contDiffOn_scaled_fourier_integrand hg k).mono (prod_mono_right (subset_univ _))

/-- Evaluated slow derivatives, including at the initial time, commute with angle
Fourier extraction. -/
theorem iteratedFDerivWithin_line_fourier_coeff {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n : ℕ) (k : ℤ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    iteratedFDerivWithin ℝ n
        (fun y ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ g (y, t)) k)
        (profileDomain a) z v =
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v) k := by
  simp only [line_fourier_coeff_eq_unit_integral]
  let F : ProfilePoint × ℝ → ℂ := fun p ↦
    AddCircle.fourier (-k) ((2 * Real.pi * p.2 : ℝ) : AddCircle (2 * Real.pi)) •
      g (p.1, 2 * Real.pi * p.2)
  have hF : ContDiffOn ℝ ∞ F (profileDomain a ×ˢ univ) :=
    contDiffOn_scaled_fourier_integrand hg k
  have hJ := iteratedFDerivWithin_unit_intervalIntegral (F := Function.curry F)
    (convex_slow_domain a) (uniqueDiffOn_profile_domain a)
    ((hF.mono (prod_mono_right (subset_univ (Icc (0 : ℝ) 1))))) n hz
  change iteratedFDerivWithin ℝ n (fun y ↦ ∫ u in (0 : ℝ)..1, F (y, u))
    (profileDomain a) z =
      ∫ u in (0 : ℝ)..1, iteratedFDerivWithin ℝ n (fun y ↦ F (y, u)) (profileDomain a) z at hJ
  simp only [F] at hJ
  rw [hJ]
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ProfilePoint) ℂ v
  have hcont : Continuous (fun u ↦
      iteratedFDerivWithin ℝ n (fun y ↦ F (y, u)) (profileDomain a) z) := by
    simp only [iteratedFDerivWithin_slow_slice hF n hz]
    exact (compContinuousLinearMapL
      (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ ProfilePoint ℝ)).continuous.comp ((hF.continuousOn_iteratedFDerivWithin (by simp)
        (uniqueDiffOn_joint_domain a)).comp_continuous
          (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hz, mem_univ _⟩))
  change A (∫ u in (0 : ℝ)..1,
    iteratedFDerivWithin ℝ n (fun y ↦ F (y, u)) (profileDomain a) z) = _
  rw [← A.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro u _
  let t := 2 * Real.pi * u
  let L := (ContinuousLinearMap.mul ℝ ℂ) (AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi)))
  have hs : ContDiffOn ℝ ∞ (fun y ↦ g (y, t)) (profileDomain a) :=
    hg.comp (contDiff_prodMk_left t).contDiffOn (fun y hy ↦ ⟨hy, mem_univ _⟩)
  exact congrArg (fun B : ProfilePoint [×n]→L[ℝ] ℂ ↦ B v)
    (L.iteratedFDerivWithin_comp_left ((hs z hz).of_le (by simp))
      (uniqueDiffOn_profile_domain a) hz le_rfl)

private theorem angle_deriv_within_joint_jet {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n m : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    ∃ w : Fin (n + m) → ProfilePoint × ℝ,
      (∏ i, ‖w i‖) = (∏ i, ‖v i‖) ∧
      iteratedDeriv m (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t))
        (profileDomain a) z v) =
        (fun t ↦ iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ) (z, t) w) := by
  induction m with
  | zero =>
    refine ⟨fun i ↦ (v i, 0), ?_, ?_⟩
    · simp
    · simp only [iteratedDeriv_zero, iteratedFDerivWithin_slow_slice hg n hz]
      rfl
  | succ m ih =>
    obtain ⟨w, hw, hjet⟩ := ih
    refine ⟨Fin.cons (0, 1) w, ?_, ?_⟩
    · change (∏ i : Fin ((n + m) + 1), ‖(Fin.cons ((0, 1) : ProfilePoint × ℝ) w : Fin ((n + m) + 1) → _) i‖) = _
      rw [Fin.prod_univ_succ]
      simp [hw]
    rw [iteratedDeriv_succ, hjet]
    funext t
    let D := profileDomain a ×ˢ (univ : Set ℝ)
    have hd := hg.differentiableOn_iteratedFDerivWithin (m := n + m)
      (by exact_mod_cast (ENat.natCast_lt_top (n + m))) (uniqueDiffOn_joint_domain a)
      (z, t) ⟨hz, mem_univ t⟩
    have hcomp := (hd.hasFDerivWithinAt.continuousMultilinear_apply_const w).comp t
      (hasFDerivAt_prodMk_right z t).hasFDerivWithinAt
      (show MapsTo (fun s : ℝ ↦ (z, s)) univ D from fun s _ ↦ ⟨hz, mem_univ s⟩)
    change deriv (fun s ↦ iteratedFDerivWithin ℝ (n + m) g D (z, s) w) t = _
    rw [show deriv (fun s ↦ iteratedFDerivWithin ℝ (n + m) g D (z, s) w) t = _ from
      hcomp.hasFDerivAt_of_univ.hasDerivAt.deriv]
    change _ = iteratedFDerivWithin ℝ ((n + m) + 1) g D (z, t) (Fin.cons (0, 1) w)
    rw [iteratedFDerivWithin_succ_apply_left]
    rfl

private theorem contDiff_within_slow_jet_angle {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    ContDiff ℝ ∞ (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v) := by
  let w : Fin n → ProfilePoint × ℝ := fun i ↦ (v i, 0)
  simp only [iteratedFDerivWithin_slow_slice hg n hz]
  rw [← contDiffOn_univ]
  have hjet : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ))
      (profileDomain a ×ˢ univ) := fun p hp ↦
    (hg p hp).iteratedFDerivWithin_right (uniqueDiffOn_joint_domain a) (by simp) hp
  exact (ContinuousMultilinearMap.apply ℝ _ ℂ w).contDiff.comp_contDiffOn
    (hjet.comp (contDiff_prodMk_right z).contDiffOn (fun t _ ↦ ⟨hz, mem_univ t⟩))

private theorem exists_weighted_within_slow_jet_fourier_bound {a : ℝ} {S : Set (ℝ × ℝ)}
    {g : ProfilePoint × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)‖ ≤ C)
    (n j b c : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ profileDomain a, ∀ k : ℤ, ∀ v : Fin n → ProfilePoint,
      ((1 + |(k : ℝ)|) ^ j * profileSlowWeight S b c z) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v) k‖ ≤ B * ∏ i, ‖v i‖ := by
  obtain ⟨C₀, hC₀⟩ := hbound n b c
  obtain ⟨Cⱼ, hCⱼ⟩ := hbound (n + j) b c
  let C := max 0 (max C₀ Cⱼ)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨2 ^ j * C, by positivity, fun z hz k v ↦ ?_⟩
  let W := profileSlowWeight S b c z
  let H := fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight S b c z)
  let M := (C * ∏ i, ‖v i‖) / W
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hC (by positivity)) hW.le
  have hangle (m : ℕ)
      (hm : ∀ t ∈ Icc 0 (2 * Real.pi), W * ‖iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ) (z, t)‖ ≤ C) :
      ∀ t ∈ Icc 0 (2 * Real.pi), ‖iteratedDeriv m H t‖ ≤ M := by
    obtain ⟨w, hw, hjet⟩ := angle_deriv_within_joint_jet hg n m hz v
    intro t ht
    change ‖iteratedDeriv m H t‖ ≤ (C * ∏ i, ‖v i‖) / W
    rw [show iteratedDeriv m H = _ from hjet]
    apply (le_div_iff₀ hW).2
    calc
      _ ≤ (‖iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ) (z, t)‖ * ∏ i, ‖w i‖) * W :=
        mul_le_mul_of_nonneg_right ((iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ) (z, t)).le_opNorm w) hW.le
      _ = (W * ‖iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ) (z, t)‖) * ∏ i, ‖v i‖ := by rw [hw]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm t ht) (by positivity)
  have hpH : Function.Periodic H (2 * Real.pi) := by
    intro t
    exact congrArg (fun A : ProfilePoint [×n]→L[ℝ] ℂ ↦ A v)
      (iteratedFDerivWithin_congr (fun y hy ↦ hp y hy t) hz n)
  have h₀ : ∀ t ∈ Icc 0 (2 * Real.pi), ‖H t‖ ≤ M := by
    simpa only [iteratedDeriv_zero] using hangle 0
      (fun t ht ↦ (hC₀ z hz t ht).trans ((le_max_left _ _).trans (le_max_right 0 _)))
  have hⱼ : ∀ t ∈ Icc 0 (2 * Real.pi), ‖iteratedDeriv j H t‖ ≤ M :=
    hangle j (fun t ht ↦ (hCⱼ z hz t ht).trans ((le_max_right _ _).trans (le_max_right 0 _)))
  have hdecay := one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos hpH j
    ((contDiff_within_slow_jet_angle hg n hz v).of_le (by simp)) h₀ hⱼ k
  rw [mul_div_cancel_right₀ _ Real.pi_ne_zero,
    max_eq_right (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))] at hdecay
  change ((1 + |(k : ℝ)|) ^ j * W) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖ ≤ _
  calc
    _ = ((1 + |(k : ℝ)|) ^ j * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖) * W := by ring
    _ ≤ (2 ^ j * M) * W := mul_le_mul_of_nonneg_right hdecay hW.le
    _ = (2 ^ j * C) * ∏ i, ‖v i‖ := by
      rw [mul_assoc, div_mul_cancel₀ _ hW.ne', ← mul_assoc]

/-- A periodic function smooth within the closed domain with joint jets rapidly decreasing in the slow
weights yields a rapid lattice profile after Fourier extraction and embedding on a line.
The jet bounds need only hold on the slow half-space and one full angle period. -/
theorem rapid_profile_line_wave_coefficients_of_contDiffOn {a : ℝ} {S : Set (ℝ × ℝ)}
    {q : WaveLattice} (hq : q.1 ≠ 0) {g : ProfilePoint × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)‖ ≤ C) :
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
        (contDiffOn_line_fourier_coeff hg k)
    · rw [hoff r hr]
      exact contDiffOn_const
  · intro n j b c
    obtain ⟨B, hB, hjet⟩ := exists_weighted_within_slow_jet_fourier_bound hg hp hbound n j b c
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
        have hAeq : A v = AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v) k := by
          dsimp only [A]
          simp only [line_wave_coefficients_apply_zsmul hq]
          exact iteratedFDerivWithin_line_fourier_coeff hg n k hz v
        rw [hAeq]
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
theorem rapid_profile_line_wave_coefficients_real_of_contDiffOn {a : ℝ} {S : Set (ℝ × ℝ)}
    {q : WaveLattice} (hq : q.1 ≠ 0) {g : ProfilePoint × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S b c z * ‖iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)‖ ≤ C) :
    RapidProfile a S (fun z ↦ lineWaveCoefficients q (fun t ↦ (g (z, t) : ℂ))) := by
  refine rapid_profile_line_wave_coefficients_of_contDiffOn hq (g := Complex.ofRealLI ∘ g)
    (Complex.ofRealLI.toContinuousLinearMap.contDiff.comp_contDiffOn hg)
    (fun z hz t ↦ congrArg Complex.ofReal (hp z hz t)) ?_
  intro n b c
  obtain ⟨C, hC⟩ := hbound n b c
  refine ⟨C, fun z hz t ht ↦ ?_⟩
  rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hg (z, t) ⟨hz, mem_univ t⟩)
    (uniqueDiffOn_joint_domain a) ⟨hz, mem_univ t⟩ (by simp)]
  exact hC z hz t ht

/-- An angle period of a family on the closed half-space is an angle period of every
joint within derivative there. -/
theorem periodic_iteratedFDerivWithin_profile {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a T : ℝ} {g : ProfilePoint × ℝ → G}
    (hp : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) T)
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    Function.Periodic
      (fun t ↦ iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)) T := by
  intro t
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  let h : ProfilePoint × ℝ := (0, T)
  have hD : h +ᵥ D = D := by
    ext p
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    simp only [D, mem_prod, mem_univ, and_true]
    change (- (0 : ProfilePoint) + p.1 ∈ profileDomain a) ↔ p.1 ∈ profileDomain a
    rw [neg_zero, zero_add]
  have he : EqOn (fun p ↦ g (p + h)) g D := by
    intro p hp'
    change g (p.1 + 0, p.2 + T) = g (p.1, p.2)
    rw [add_zero]
    exact hp p.1 hp'.1 p.2
  have hj := iteratedFDerivWithin_congr (𝕜 := ℝ) he (show (z, t) ∈ D from ⟨hz, mem_univ t⟩) n
  rw [iteratedFDerivWithin_comp_add_right, hD] at hj
  change iteratedFDerivWithin ℝ n g D (z + 0, t + T) = _ at hj
  simpa only [add_zero] using hj

/-- A cover whose angle traverses an integer number of periods gives a rapid lattice
profile. The weighted joint bounds need only be supplied on one period of the original
angle. The phase is arbitrary. -/
theorem rapid_profile_covered_line_coefficients_of_period
    {a T : ℝ} {S : Set (ℝ × ℝ)} {p : WaveLattice} (hp : p.1 ≠ 0)
    {M N : ℕ} (hT : 0 < T) (hcover : (M : ℝ) * (2 * Real.pi) = N • T)
    (φ : ℝ) {g : ProfilePoint × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hper : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) T)
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 T,
      profileSlowWeight S b c z *
        ‖iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)‖ ≤ C) :
    RapidProfile a S (coveredLineCoefficients p M φ (fun x ↦ g ((x.1, x.2.1), x.2.2))) := by
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  let L : (ProfilePoint × ℝ) →L[ℝ] ProfilePoint × ℝ :=
    (ContinuousLinearMap.id ℝ ProfilePoint).prodMap ((M : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let A : (ProfilePoint × ℝ) →ᴬ[ℝ] ProfilePoint × ℝ :=
    { toFun := fun x ↦ L x + (0, φ)
      linear := L.toLinearMap
      map_vadd' := fun x y ↦ by
        change L (y + x) + (0, φ) = L y + (L x + (0, φ))
        rw [map_add, add_assoc]
      cont := L.continuous.add continuous_const }
  have hA (x : ProfilePoint × ℝ) : A x = (x.1, (M : ℝ) * x.2 + φ) := by
    change (x.1 + 0, (M : ℝ) * x.2 + φ) = _
    rw [add_zero]
  have hMaps : MapsTo A D D := by
    intro x hx
    rw [hA]
    exact ⟨hx.1, mem_univ _⟩
  have hTaylor := ((hg.ftaylorSeriesWithin (uniqueDiffOn_joint_domain a)).comp_continuousAffineMap A).mono
    (show D ⊆ A ⁻¹' D from hMaps)
  have heq : coveredLineCoefficients p M φ (fun x ↦ g ((x.1, x.2.1), x.2.2)) =
      (fun z ↦ lineWaveCoefficients p (fun t ↦ ((g ∘ A) (z, t) : ℂ))) := by
    funext z
    unfold coveredLineCoefficients
    apply congrArg (lineWaveCoefficients p)
    funext t
    rw [Function.comp_apply, hA]
  rw [heq]
  refine rapid_profile_line_wave_coefficients_real_of_contDiffOn hp hTaylor.contDiffOn ?_ ?_
  · intro z hz t
    change g (A (z, t + 2 * Real.pi)) = g (A (z, t))
    rw [hA, hA]
    rw [show (M : ℝ) * (t + 2 * Real.pi) + φ = (M : ℝ) * t + φ + N • T by
      rw [← hcover]; ring]
    exact (hper z hz).nsmul N _
  · intro n b c
    obtain ⟨C, hC⟩ := hbound n b c
    refine ⟨C * ‖L‖ ^ n, fun z hz t _ ↦ ?_⟩
    have hjet := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
      (uniqueDiffOn_joint_domain a) (show (z, t) ∈ D from ⟨hz, mem_univ t⟩)
    change (iteratedFDerivWithin ℝ n g D (A (z, t))).compContinuousLinearMap (fun _ ↦ L) =
      iteratedFDerivWithin ℝ n (g ∘ A) D (z, t) at hjet
    rw [← hjet, hA]
    let θ := (M : ℝ) * t + φ
    let u := toIcoMod hT 0 θ
    have hu : u ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT θ)
    have hshift := toIcoMod_add_toIcoDiv_zsmul hT 0 θ
    have hperiod := (periodic_iteratedFDerivWithin_profile hper n hz).zsmul (toIcoDiv hT 0 θ) u
    change iteratedFDerivWithin ℝ n g D (z, u + toIcoDiv hT 0 θ • T) =
      iteratedFDerivWithin ℝ n g D (z, u) at hperiod
    rw [show u + toIcoDiv hT 0 θ • T = θ from hshift] at hperiod
    change profileSlowWeight S b c z *
      ‖(iteratedFDerivWithin ℝ n g D (z, θ)).compContinuousLinearMap (fun _ ↦ L)‖ ≤ _
    rw [hperiod]
    calc
      _ ≤ profileSlowWeight S b c z * (‖iteratedFDerivWithin ℝ n g D (z, u)‖ * ‖L‖ ^ n) := by
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (one_le_profile_slow_weight S b c z))
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDerivWithin ℝ n g D (z, u)).norm_compContinuousLinearMap_le (fun _ ↦ L)
      _ = (profileSlowWeight S b c z * ‖iteratedFDerivWithin ℝ n g D (z, u)‖) * ‖L‖ ^ n :=
        (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC z hz u hu) (pow_nonneg (norm_nonneg _) _)

/-- A periodic profile of period `2 * π * M` gives rapid coefficients on the
`M`-turn cover from within regularity and one-period weighted derivative bounds. -/
theorem rapid_profile_covered_line_coefficients_of_contDiffOn
    {a : ℝ} {S : Set (ℝ × ℝ)} {p : WaveLattice} (hp : p.1 ≠ 0)
    {M : ℕ} (hM : 0 < M) (φ : ℝ) {g : ProfilePoint × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hper : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi * M))
    (hbound : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi * M),
      profileSlowWeight S b c z *
        ‖iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t)‖ ≤ C) :
    RapidProfile a S (coveredLineCoefficients p M φ (fun x ↦ g ((x.1, x.2.1), x.2.2))) :=
  rapid_profile_covered_line_coefficients_of_period (N := 1) hp
    (mul_pos Real.two_pi_pos (Nat.cast_pos.mpr hM)) (by rw [one_nsmul, mul_comm])
    φ hg hper hbound

end NLW
