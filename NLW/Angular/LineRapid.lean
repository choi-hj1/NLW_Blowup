module

public import NLW.Angular.LineSolution
public import NLW.Angular.SlowProfileAlgebra

import NLW.Angular.LineWithinRapid
import NLW.Angular.CircleDecay
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rapid solutions on incident lines

One-period bounds for the joint within derivatives of the Eulerian wave give rapid
coefficients on the primitive cover. The resulting slow profile carries the projected
equation and the zero initial data on the closed time domain.
-/

public section

open Set ContinuousMultilinearMap
open scoped BigOperators ContDiff

namespace NLW

private theorem contDiff_slow_jet_on_angle {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    ContDiff ℝ ∞ (fun t ↦ iteratedFDerivWithin ℝ n
      (fun y ↦ g (y, t)) (profileDomain a) z v) := by
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  let w : Fin n → ProfilePoint × ℝ := fun i ↦ (v i, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hslice (t : ℝ) : iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v =
      iteratedFDerivWithin ℝ n g D (z, t) w := by
    let A : ProfilePoint →ᴬ[ℝ] ProfilePoint × ℝ :=
      { toFun := fun y ↦ (y, t)
        linear := LinearMap.inl ℝ ProfilePoint ℝ
        map_vadd' _ _ := by simp
        cont := continuous_id.prodMk continuous_const }
    have hTaylor := ((hg.ftaylorSeriesWithin hD).comp_continuousAffineMap A).mono
      (show profileDomain a ⊆ A ⁻¹' D from fun y hy ↦ ⟨hy, mem_univ t⟩)
    exact (congrArg (fun B : ProfilePoint [×n]→L[ℝ] ℂ ↦ B v)
      (hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
        (uniqueDiffOn_profile_domain a) hz)).symm
  simp only [hslice]
  rw [← contDiffOn_univ]
  have hjet : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n g D) D := fun p hp ↦
    (hg p hp).iteratedFDerivWithin_right hD (by simp) hp
  exact (ContinuousMultilinearMap.apply ℝ _ ℂ w).contDiff.comp_contDiffOn
    (hjet.comp (contDiff_prodMk_right z).contDiffOn (fun t _ ↦ ⟨hz, mem_univ t⟩))

/-- Separate bounds for angular derivatives of evaluated slow within jets suffice
for rapid Fourier extraction. Only angles in one period enter the bounds. -/
theorem rapid_profile_line_wave_coefficients_of_mixed_bounds
    {a : ℝ} {S : Set (ℝ × ℝ)} {p : WaveLattice} (hp : p.1 ≠ 0)
    {g : ProfilePoint × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hper : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ g (z, t)) (2 * Real.pi))
    (hjet : ∀ n j b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ t ∈ Icc 0 (2 * Real.pi),
      ∀ v : Fin n → ProfilePoint,
        profileSlowWeight S b c z *
          ‖iteratedDeriv j (fun θ ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, θ))
            (profileDomain a) z v) t‖ ≤ C * ∏ l, ‖v l‖) :
    RapidProfile a S (fun z ↦ lineWaveCoefficients p (fun t ↦ g (z, t))) := by
  have hoff (r : WaveLattice) (hr : r ∉ range (fun k : ℤ ↦ k • p)) :
      (fun z ↦ lineWaveCoefficients p (fun t ↦ g (z, t)) r) = fun _ ↦ 0 := by
    funext z
    exact line_embedding_apply_of_not_mem_range _ hr
  constructor
  · intro r
    by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
    · obtain ⟨k, rfl⟩ := hr
      simpa only [line_wave_coefficients_apply_zsmul hp] using contDiffOn_line_fourier_coeff hg k
    · rw [hoff r hr]
      exact contDiffOn_const
  intro n j b c
  obtain ⟨C₀, hC₀⟩ := hjet n 0 b c
  obtain ⟨Cⱼ, hCⱼ⟩ := hjet n j b c
  let C := max 0 (max C₀ Cⱼ)
  have hC : 0 ≤ C := le_max_left _ _
  have hp₀ : 0 ≤ latticeWeight p := zero_le_one.trans (one_le_lattice_weight p)
  refine ⟨latticeWeight p ^ j * (2 ^ j * C), fun z hz r ↦ ?_⟩
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    simp only [line_wave_coefficients_apply_zsmul hp]
    let W := profileSlowWeight S b c z
    let K := (1 + |(k : ℝ)|) ^ j * W
    have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight S b c z)
    have hK : 0 < K := by dsimp [K]; positivity
    have hcoeff :
        ‖iteratedFDerivWithin ℝ n
            (fun y ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ g (y, t)) k)
            (profileDomain a) z‖ ≤ (2 ^ j * C) / K := by
      apply opNorm_le_bound (by positivity)
      intro v
      rw [iteratedFDerivWithin_line_fourier_coeff hg n k hz v]
      let H := fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v
      let B := (C * ∏ l, ‖v l‖) / W
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hpH : Function.Periodic H (2 * Real.pi) := fun t ↦
        congrArg (fun A : ProfilePoint [×n]→L[ℝ] ℂ ↦ A v)
          (iteratedFDerivWithin_congr (fun y hy ↦ hper y hy t) hz n)
      have h₀ (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)) : ‖H t‖ ≤ B := by
        apply (le_div_iff₀ hW).2
        rw [mul_comm]
        exact (by simpa only [iteratedDeriv_zero] using hC₀ z hz t ht v :
          W * ‖H t‖ ≤ C₀ * ∏ l, ‖v l‖).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 0 _)) (by positivity))
      have hⱼ (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)) : ‖iteratedDeriv j H t‖ ≤ B := by
        apply (le_div_iff₀ hW).2
        rw [mul_comm]
        exact (hCⱼ z hz t ht v).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 0 _)) (by positivity))
      have hdecay := one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos hpH j
        ((contDiff_slow_jet_on_angle hg n hz v).of_le (by simp)) h₀ hⱼ k
      rw [mul_div_cancel_right₀ _ Real.pi_ne_zero,
        max_eq_right (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))] at hdecay
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hK).2
      change ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖ * K ≤ _
      calc
        _ = ((1 + |(k : ℝ)|) ^ j * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖) * W := by
          dsimp only [K]
          ring
        _ ≤ (2 ^ j * B) * W := mul_le_mul_of_nonneg_right hdecay hW.le
        _ = (2 ^ j * C) * ∏ l, ‖v l‖ := by
          rw [mul_assoc, div_mul_cancel₀ _ hW.ne', ← mul_assoc]
    have hw := lattice_weight_le_of_nsmul_eq_zsmul (M := 1) Nat.one_pos (one_nsmul (k • p))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight _)) hw j) hW.le)
      (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc, mul_assoc, ← mul_assoc ((1 + |(k : ℝ)|) ^ j)]
    exact mul_le_mul_of_nonneg_left
      (by rw [mul_comm K]; exact (le_div_iff₀ hK).mp hcoeff) (pow_nonneg hp₀ _)
  · rw [hoff r hr]
    have hz' : ‖iteratedFDerivWithin ℝ n (fun _ : ProfilePoint ↦ (0 : ℂ))
        (profileDomain a) z‖ = 0 := by
      cases n with
      | zero => simp only [norm_iteratedFDerivWithin_zero, norm_zero]
      | succ n => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n)]; exact norm_zero
    rw [hz', mul_zero]
    exact mul_nonneg (pow_nonneg hp₀ _) (by positivity)

/-- On an integer-turn cover of positive degree, bounds for the angular
derivatives of evaluated slow jets suffice on a period in the original angle.
The cover rescaling costs a factor of `M ^ j` at angular order `j`. -/
theorem rapid_profile_covered_line_coefficients_of_mixed_bounds
    {a : ℝ} {S : Set (ℝ × ℝ)} {p : WaveLattice} (hp : p.1 ≠ 0)
    {M : ℕ} (hM : 0 < M) (φ : ℝ) {Q : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hQ : ContDiffOn ℝ ∞ Q (Ici a ×ˢ univ))
    (hper : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ Q (z.1, z.2, t))
      (2 * Real.pi * (M : ℝ)))
    (hjet : ∀ n j b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a,
      ∀ t ∈ Icc 0 (2 * Real.pi * (M : ℝ)), ∀ v : Fin n → ProfilePoint,
        profileSlowWeight S b c z *
          ‖iteratedDeriv j (fun θ ↦ iteratedFDerivWithin ℝ n
            (fun y : ProfilePoint ↦ (Q (y.1, y.2, θ) : ℂ)) (profileDomain a) z v) t‖ ≤
          C * ∏ l, ‖v l‖) :
    RapidProfile a S (coveredLineCoefficients p M φ Q) := by
  let Qc (x : ProfilePoint × ℝ) : ℂ := Q (x.1.1, x.1.2, x.2)
  let A (x : ProfilePoint × ℝ) := (x.1, (M : ℝ) * x.2 + φ)
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  let T : ℝ := 2 * Real.pi * (M : ℝ)
  have hT : 0 < T := mul_pos Real.two_pi_pos (Nat.cast_pos.mpr hM)
  have hQc : ContDiffOn ℝ ∞ Qc D := by
    let e := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hQ.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun x hx ↦ ⟨hx.1.1, mem_univ _⟩))
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hg : ContDiffOn ℝ ∞ (Qc ∘ A) D :=
    hQc.comp hA.contDiffOn (fun x hx ↦ ⟨hx.1, mem_univ _⟩)
  refine rapid_profile_line_wave_coefficients_of_mixed_bounds hp hg ?_ ?_
  · intro z hz t
    have he : (M : ℝ) * (t + 2 * Real.pi) + φ = (M : ℝ) * t + φ + T := by
      dsimp only [T]
      ring
    change (Q (z.1, z.2, (M : ℝ) * (t + 2 * Real.pi) + φ) : ℂ) =
      (Q (z.1, z.2, (M : ℝ) * t + φ) : ℂ)
    rw [he]
    exact congrArg Complex.ofReal (hper z hz ((M : ℝ) * t + φ))
  · intro n j b c
    obtain ⟨C, hC⟩ := hjet n j b c
    refine ⟨(M : ℝ) ^ j * C, fun z hz t _ v ↦ ?_⟩
    let H (θ : ℝ) := iteratedFDerivWithin ℝ n (fun y ↦ Qc (y, θ)) (profileDomain a) z v
    have hH : ContDiff ℝ ∞ H := contDiff_slow_jet_on_angle hQc n hz v
    have hpH : Function.Periodic H T := fun θ ↦
      congrArg (fun B : ProfilePoint [×n]→L[ℝ] ℂ ↦ B v)
        (iteratedFDerivWithin_congr (fun y hy ↦
          congrArg Complex.ofReal (hper y hy θ)) hz n)
    have hpJ : Function.Periodic (iteratedDeriv j H) T := by
      intro s
      have heq : (fun θ ↦ H (θ + T)) = H := funext hpH
      have hd := iteratedDeriv_comp_add_const j H T
      rw [heq] at hd
      exact (congrFun hd s).symm
    let θ := (M : ℝ) * t + φ
    let u := toIcoMod hT 0 θ
    have hu : u ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT θ)
    have hshift : iteratedDeriv j H θ = iteratedDeriv j H u := by
      have hs := hpJ.zsmul (toIcoDiv hT 0 θ) u
      change iteratedDeriv j H (u + toIcoDiv hT 0 θ • T) = _ at hs
      simpa only [u, toIcoMod_add_toIcoDiv_zsmul] using hs
    change profileSlowWeight S b c z * ‖iteratedDeriv j (fun s ↦ H ((M : ℝ) * s + φ)) t‖ ≤ _
    have hHφ : ContDiff ℝ (j : ℕ∞ω) (fun s ↦ H (s + φ)) :=
      (hH.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    rw [iteratedDeriv_comp_const_smul hHφ (M : ℝ)]
    simp only [iteratedDeriv_comp_add_const, show (M : ℝ) * t + φ = θ from rfl, hshift,
      norm_smul, norm_pow, Real.norm_natCast]
    calc
      _ = (M : ℝ) ^ j * (profileSlowWeight S b c z * ‖iteratedDeriv j H u‖) := by ring
      _ ≤ (M : ℝ) ^ j * (C * ∏ l, ‖v l‖) :=
        mul_le_mul_of_nonneg_left (hC z hz u hu v) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm

/-- Joint within jets in the time, spatial, and angular variables on one period
suffice for rapid Fourier coefficients on a positive integer-turn cover. -/
theorem rapid_profile_covered_line_coefficients_of_joint_bounds
    {a : ℝ} {S : Set (ℝ × ℝ)} {p : WaveLattice} (hp : p.1 ≠ 0)
    {M : ℕ} (hM : 0 < M) (φ : ℝ) {Q : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hQ : ContDiffOn ℝ ∞ Q (Ici a ×ˢ univ))
    (hper : ∀ z ∈ profileDomain a, Function.Periodic (fun t ↦ Q (z.1, z.2, t))
      (2 * Real.pi * (M : ℝ)))
    (hjet : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a,
      ∀ t ∈ Icc 0 (2 * Real.pi * (M : ℝ)),
        profileSlowWeight S b c z *
          ‖iteratedFDerivWithin ℝ n Q (Ici a ×ˢ univ) (z.1, z.2, t)‖ ≤ C) :
    RapidProfile a S (coveredLineCoefficients p M φ Q) := by
  let e := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ
  let g := Q ∘ e
  have he : e ⁻¹' (Ici a ×ˢ univ) = profileDomain a ×ˢ (univ : Set ℝ) := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, and_true, profileDomain]
    rfl
  have hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ) := by
    rw [← he]
    exact hQ.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx ↦ hx)
  apply rapid_profile_covered_line_coefficients_of_contDiffOn hp hM φ hg hper
  intro n b c
  obtain ⟨C, hC⟩ := hjet n b c
  refine ⟨C, fun z hz t ht ↦ ?_⟩
  have hmem : e (z, t) ∈ Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ)) :=
    ⟨hz.1, mem_univ _⟩
  have hn := e.norm_iteratedFDerivWithin_comp_right Q
    ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ) hmem n
  rw [he] at hn
  rw [show g = Q ∘ e from rfl, hn]
  exact hC z hz t ht

/-- A single left extension of the incident slab gives the quarter bound for
every allowed starting time, envelope, mode, spatial label, and later time. -/
theorem exists_incident_line_quarter_slab {N Λ : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) :
    ∃ δ > (0 : ℝ), ∀ κ₀ : ℝ, 1 - δ ≤ κ₀ →
      ∀ lam : ℝ × ℝ → ℝ, (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (i : AngularIndex N) (s : ℝ), s ∈ Ici κ₀ → ∀ y₀,
        |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
          burgIntegral (angularDamping N Λ i) s| ≤ 1 / 4 := by
  have hΛ' : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ'
  have hNpos : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  have hden : 0 < (Λ : ℝ) ^ 2 * (N : ℝ) := mul_pos (pow_pos hΛpos 2) (Nat.cast_pos.mpr hNpos)
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_common_slab hΛ' hN
  refine ⟨δ, hδ, fun κ₀ hκ₀ lam hlam i s hs y₀ ↦ ?_⟩
  apply hquarter i _ (hκ₀.trans hs)
  rw [incidentAmplitude, abs_div, abs_of_pos hden, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760), abs_of_nonneg (hlam y₀).1]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (hlam y₀).2) hden.le

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ) (i : AngularIndex N)
variable {κ₀ φ : ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
  {f : ProfilePoint → WaveLattice → ℂ}

/-- The Eulerian forced wave whose Fourier coefficients are the incident line solution. -/
@[expose] noncomputable def incidentLineWave (κ₀ φ : ℝ) (lam : ℝ × ℝ → ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) : ℝ × (ℝ × ℝ) × ℝ → ℝ :=
  forcedBurgWave (angularDamping N Λ i) (angularTemporal N i) κ₀ (incidentVelocity N Λ i)
    (incidentAmplitude N Λ lam)
    (lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
      (labels.incidentLineSource i f))

/-- The incident solution extracts the forced wave on the primitive cover. -/
theorem incidentLineSolution_eq_covered :
    labels.incidentLineSolution i κ₀ φ lam f =
      coveredLineCoefficients (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
        (labels.incidentLineWave i κ₀ φ lam f) := rfl

/-- Smooth envelopes and rapid input give joint within regularity of the forced
wave, also at the initial time, under strict non-crossing. -/
theorem contDiffOn_incidentLineWave (hlam : ContDiff ℝ ∞ lam) (hf : RapidProfile κ₀ S f)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1) :
    ContDiffOn ℝ ∞ (labels.incidentLineWave i κ₀ φ lam f) (Ici κ₀ ×ˢ univ) := by
  have ha : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  have hg : RapidProfile κ₀ S (labels.incidentLineSource i f) :=
    (labels.rapid_profile_incident_indicator hf i).smul _
  exact contDiffOn_forcedBurgWave_lineForcing ha hg
    (labels.primitive_generator_angular_ne_zero i) (labels.primitive_multiplicity_pos i) hsmall

/-- The forced wave inherits the period of the primitive incident cover. -/
theorem periodic_incidentLineWave (z : ProfilePoint) (hz : z ∈ profileDomain κ₀)
    (hsmall : |angularTemporal N i *
      incidentAmplitude N Λ lam (z.2 - (z.1 - 1) • incidentVelocity N Λ i) *
        burgIntegral (angularDamping N Λ i) z.1| < 1) :
    Function.Periodic (fun t ↦ labels.incidentLineWave i κ₀ φ lam f (z.1, z.2, t))
      (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)) :=
  periodic_forcedBurgWave_lineForcing hz.1 (labels.primitive_multiplicity_pos i) hsmall

/-- The incident solution of any rapid input is rapid when all joint within jets
of its forced wave satisfy weighted bounds on a period of the primitive cover.
The period and smoothness follow from non-crossing and the input regularity. -/
theorem rapid_incidentLineSolution (hlam : ContDiff ℝ ∞ lam) (hf : RapidProfile κ₀ S f)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1)
    (hjet : ∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain κ₀,
      ∀ t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)),
        profileSlowWeight S b c z *
          ‖iteratedFDerivWithin ℝ n (labels.incidentLineWave i κ₀ φ lam f)
            (Ici κ₀ ×ˢ univ) (z.1, z.2, t)‖ ≤ C) :
    RapidProfile κ₀ S (labels.incidentLineSolution i κ₀ φ lam f) := by
  rw [labels.incidentLineSolution_eq_covered i]
  exact rapid_profile_covered_line_coefficients_of_joint_bounds
    (labels.primitive_generator_angular_ne_zero i) (labels.primitive_multiplicity_pos i) φ
    (labels.contDiffOn_incidentLineWave i hlam hf hsmall)
    (fun z hz ↦ labels.periodic_incidentLineWave i z hz (hsmall z.1 hz.1 _)) hjet

/-- The incident line solution is also rapid from separate mixed bounds for the
angle derivatives of evaluated slow within jets of the same forced wave. -/
theorem rapid_incidentLineSolution_of_mixed_bounds
    (hlam : ContDiff ℝ ∞ lam) (hf : RapidProfile κ₀ S f)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1)
    (hjet : ∀ n j b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain κ₀,
      ∀ t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)),
      ∀ v : Fin n → ProfilePoint, profileSlowWeight S b c z *
        ‖iteratedDeriv j (fun θ ↦ iteratedFDerivWithin ℝ n
          (fun y : ProfilePoint ↦ (labels.incidentLineWave i κ₀ φ lam f (y.1, y.2, θ) : ℂ))
          (profileDomain κ₀) z v) t‖ ≤ C * ∏ l, ‖v l‖) :
    RapidProfile κ₀ S (labels.incidentLineSolution i κ₀ φ lam f) := by
  rw [labels.incidentLineSolution_eq_covered i]
  exact rapid_profile_covered_line_coefficients_of_mixed_bounds
    (labels.primitive_generator_angular_ne_zero i) (labels.primitive_multiplicity_pos i) φ
    (labels.contDiffOn_incidentLineWave i hlam hf hsmall)
    (fun z hz ↦ labels.periodic_incidentLineWave i z hz (hsmall z.1 hz.1 _)) hjet

/-- The rapid solution restricted to the closed domain as a bundled slow profile. -/
@[expose] noncomputable def incidentLineSlowProfile
    (hU : RapidProfile κ₀ S (labels.incidentLineSolution i κ₀ φ lam f)) : SlowProfile κ₀ :=
  SlowProfile.ofProfile (labels.incidentLineSolution i κ₀ φ lam f) <|
    LocallyRapidProfile.of_rapid <| by
      refine ⟨hU.1, fun n j b c ↦ ?_⟩
      obtain ⟨C, hC⟩ := hU.2 n j b 0
      exact ⟨C, fun z hz r ↦ by
        simpa only [profileSlowWeight, Metric.infDist_empty, add_zero, one_pow, pow_zero, mul_one]
          using hC z hz r⟩

variable (hU : RapidProfile κ₀ S (labels.incidentLineSolution i κ₀ φ lam f))

/-- Bundling preserves each coefficient of the incident solution. -/
@[simp] theorem incidentLineSlowProfile_apply (z : profileDomain κ₀) (r : WaveLattice) :
    labels.incidentLineSlowProfile i hU z r = labels.incidentLineSolution i κ₀ φ lam f z r :=
  SlowProfile.ofProfile_apply ..

/-- Coercion of a bundled slice to a coefficient family recovers the incident solution. -/
theorem incidentLineSlowProfile_slice (z : profileDomain κ₀) :
    (labels.incidentLineSlowProfile i hU z : WaveLattice → ℂ) =
      labels.incidentLineSolution i κ₀ φ lam f z :=
  funext (labels.incidentLineSlowProfile_apply i hU z)

/-- The bundled incident solution has zero initial data on the whole spatial chart. -/
@[simp] theorem incidentLineSlowProfile_initial (y : ℝ × ℝ) :
    labels.incidentLineSlowProfile i hU ⟨(κ₀, y), le_rfl, mem_univ _⟩ = 0 := by
  apply RapidSeries.ext
  intro r
  rw [labels.incidentLineSlowProfile_apply i hU, labels.incidentLineSolution_initial i]
  rfl

/-- Each bundled slice is conjugate symmetric because it is extracted from a real wave. -/
theorem conj_symmetric_incidentLineSlowProfile (z : profileDomain κ₀) :
    LatticeConjSymmetric (labels.incidentLineSlowProfile i hU z : WaveLattice → ℂ) := by
  rw [labels.incidentLineSlowProfile_slice i hU z]
  obtain ⟨⟨κ, y⟩, _⟩ := z
  exact labels.conj_symmetric_incidentLineSolution i

/-- All bundled coefficients outside the punctured incident line vanish. -/
theorem support_incidentLineSlowProfile (hf : RapidProfile κ₀ S f)
    (hreal : ∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z))
    (z : profileDomain κ₀)
    (hsmall : ∀ s ∈ Icc κ₀ z.val.1, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1) :
    Function.support (labels.incidentLineSlowProfile i hU z : WaveLattice → ℂ) ⊆
      labels.incidentResonances i := by
  rw [labels.incidentLineSlowProfile_slice i hU z]
  obtain ⟨⟨κ, y⟩, hz⟩ := z
  exact labels.support_incidentLineSolution i hf hreal hz.1 hsmall

/-- The bundled directional derivative satisfies the projected residual equation
with the incident mask of the input, including at the initial time. -/
theorem incidentLineSlowProfile_projected_residual (hN : 0 < N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hf : RapidProfile κ₀ S f)
    (hreal : ∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z))
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1)
    (z : profileDomain κ₀) (r : WaveLattice) :
    let b := angularDamping N Λ i
    let v := incidentVelocity N Λ i
    let U := labels.incidentLineSlowProfile i hU
    let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) z.val.1 z.val.2 φ
    (-(b : ℂ)⁻¹) * SlowProfile.directionalDerivation (1, v) U z r -
      U z r + (z.val.1 : ℂ) ^ 2 *
        latticeAxialDerivative labels.d (latticeConv q (U z)) r =
      (labels.incidentResonances i).indicator (f z) r := by
  intro b v U q
  rw [SlowProfile.directionalDerivation_apply_of_eq (1, v) U
    (labels.incidentLineSolution i κ₀ φ lam f)
    (fun x m ↦ (labels.incidentLineSlowProfile_apply i hU x m).symm)]
  change -(b : ℂ)⁻¹ * profileDirectionalDerivative κ₀ (1, v)
      (labels.incidentLineSolution i κ₀ φ lam f) z r -
      labels.incidentLineSlowProfile i hU z r + (z.val.1 : ℂ) ^ 2 *
        latticeAxialDerivative labels.d
          (latticeConv q (labels.incidentLineSlowProfile i hU z)) r = _
  rw [labels.incidentLineSlowProfile_apply i hU, labels.incidentLineSlowProfile_slice i hU,
    profileDirectionalDerivative]
  obtain ⟨⟨κ, y⟩, hz⟩ := z
  exact labels.incidentLineSolution_projected_residual i hN hΛ hlam hf hreal hz.1 hsmall r

end IncidentLabels

/-- On a common incident slab, the one-period joint jet estimates construct a
bundled solution for every primitive incident line. Its coefficients, support,
conjugate symmetry, initial values, and projected residual refer to the same
profile. -/
theorem exists_incidentLineSlowProfile_common_slab {N Λ : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) :
    ∃ δ > (0 : ℝ), ∀ κ₀ : ℝ, 1 - δ ≤ κ₀ →
      ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (labels : IncidentLabels N Λ) (i : AngularIndex N) (φ : ℝ)
        (S : Set (ℝ × ℝ)) (f : ProfilePoint → WaveLattice → ℂ),
        RapidProfile κ₀ S f →
        (∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z)) →
        (∀ n b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain κ₀,
          ∀ t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)),
            profileSlowWeight S b c z *
              ‖iteratedFDerivWithin ℝ n (labels.incidentLineWave i κ₀ φ lam f)
                (Ici κ₀ ×ˢ univ) (z.1, z.2, t)‖ ≤ C) →
        ∃ U : SlowProfile κ₀,
          (∀ z : profileDomain κ₀, (U z : WaveLattice → ℂ) =
            labels.incidentLineSolution i κ₀ φ lam f z) ∧
          (∀ z : profileDomain κ₀, Function.support (U z : WaveLattice → ℂ) ⊆
            labels.incidentResonances i) ∧
          (∀ z : profileDomain κ₀, LatticeConjSymmetric (U z : WaveLattice → ℂ)) ∧
          (∀ y : ℝ × ℝ, U ⟨(κ₀, y), le_rfl, mem_univ _⟩ = 0) ∧
          ∀ (z : profileDomain κ₀) (r : WaveLattice),
            let b := angularDamping N Λ i
            let v := incidentVelocity N Λ i
            let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) z.val.1 z.val.2 φ
            (-(b : ℂ)⁻¹) * SlowProfile.directionalDerivation (1, v) U z r - U z r +
              (z.val.1 : ℂ) ^ 2 * latticeAxialDerivative labels.d (latticeConv q (U z)) r =
              (labels.incidentResonances i).indicator (f z) r := by
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_line_quarter_slab hΛ hN
  refine ⟨δ, hδ, fun κ₀ hκ₀ lam hlam hlamrange labels i φ S f hf hreal hjet ↦ ?_⟩
  have hsmall (s : ℝ) (hs : s ∈ Ici κ₀) (y₀ : ℝ × ℝ) :
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1 :=
    (hquarter κ₀ hκ₀ lam hlamrange i s hs y₀).trans_lt (by norm_num)
  have hU := labels.rapid_incidentLineSolution i hlam hf hsmall hjet
  have hNpos : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  have hΛpos : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  exact ⟨labels.incidentLineSlowProfile i hU,
    labels.incidentLineSlowProfile_slice i hU,
    fun z ↦ labels.support_incidentLineSlowProfile i hU hf hreal z (fun s hs ↦ hsmall s hs.1),
    labels.conj_symmetric_incidentLineSlowProfile i hU,
    labels.incidentLineSlowProfile_initial i hU,
    labels.incidentLineSlowProfile_projected_residual i hU hNpos hΛpos hlam hf hreal hsmall⟩

end NLW
