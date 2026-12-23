module

public import NLW.Angular.InwardPacketMeanSign
public import NLW.Angular.InwardSignHistory

import all NLW.Angular.InwardSignHistory

import all NLW.Angular.InwardIndependentPhaseResidual
import all NLW.Angular.InwardVelocityMargin
import all NLW.Angular.InwardScaledTransfer
import all NLW.Angular.InwardCoreResidual
import NLW.Radial.Principal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity budgets for the selected inward core residual -/

public section

open Set Filter Polynomial
open scoped ContDiff Topology BigOperators

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

noncomputable section

private theorem inward_heat_scale_eighth {ε : ℝ} (hε : 0 < ε) :
    (ε ^ (-1 / 128 : ℝ)) ^ (8 : ℕ) = ε ^ (-1 / 16 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  norm_num

private theorem eventually_inward_core_coefficient_ratio_le_one :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 3 * ε ^ (15 / 16 : ℝ) ≤ 1 := by
  have h := (continuous_const (y := (3 : ℝ))).mul
    (Real.continuous_rpow_const (show (0 : ℝ) ≤ 15 / 16 by norm_num))
  have h₀ : (fun ε : ℝ ↦ 3 * ε ^ (15 / 16 : ℝ)) 0 = 0 := by norm_num
  have h' := h.continuousAt (x := (0 : ℝ))
  change Tendsto (fun ε : ℝ ↦ 3 * ε ^ (15 / 16 : ℝ)) (𝓝 0)
    (𝓝 ((fun ε : ℝ ↦ 3 * ε ^ (15 / 16 : ℝ)) 0)) at h'
  rw [h₀] at h'
  exact (h'.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds zero_lt_one)

/-- Summing reconstructed velocity coefficients on the near-one slab costs at
most one inverse power of the scale for each derivative and one additional
inverse power for the coefficient weight. The loss is independent of the
number of retained terms. -/
theorem norm_iteratedFDerivWithin_inward_velocity_coefficient_sum_le
    {a ε B : ℝ} {d n L : ℕ} {f : ℕ → SlowProfile a}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (hratio : 3 * ε ^ (15 / 16 : ℝ) ≤ 1)
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s)
    (hdom : MapsTo Prod.snd s (profileDomain a))
    {z : InwardIndependentPoint} (hz : z ∈ s) (ht : z.2.1 ∈ Icc (0 : ℝ) 2)
    (hcoef : ∀ j < L, ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (fun w ↦ inwardIndependentPhasePullback a d ε w (f j)) s z‖ ≤
        (B * (1 + inwardIndependentPhaseSlope / ε) ^ i) *
          ((ε ^ (-1 / 128 : ℝ)) ^ (8 : ℕ) * (1 + z.2.1)) ^ (j + 2)) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w ↦
      ∑ j ∈ Finset.range L, ε ^ j * (inwardIndependentPhasePullback a d ε w (f j)).re) s z‖ ≤
        (L : ℝ) * (B * 4 ^ n * 9) * ε ^ (-((n + 1 : ℕ) : ℝ)) := by
  intro i hi
  let T := 1 + inwardIndependentPhaseSlope / ε
  let W := (ε ^ (-1 / 128 : ℝ)) ^ (8 : ℕ) * (1 + z.2.1)
  have hT : T ≤ 4 * ε⁻¹ := by
    unfold T
    simpa only [inwardIndependentPhaseSlope, show (1 + 3 : ℝ) = 4 by norm_num, div_eq_mul_inv]
      using inward_independent_phase_derivative_scale_le hε hε₁
  have hW₀ : 0 ≤ W := mul_nonneg (by positivity) (by linarith only [ht.1])
  have hW : W ≤ 3 * ε ^ (-1 / 16 : ℝ) := by
    unfold W
    rw [inward_heat_scale_eighth hε, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht.2]) (Real.rpow_nonneg hε.le _)
  have hW' : W ^ 2 ≤ 9 * ε⁻¹ := calc
    _ ≤ (3 * ε ^ (-1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hW₀ hW _
    _ = 9 * ε ^ (-1 / 8 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul hε.le]
      norm_num
    _ ≤ 9 * ε⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)) (by norm_num)
  have hTW : ε * W ≤ 1 := calc
    _ ≤ ε * (3 * ε ^ (-1 / 16 : ℝ)) := mul_le_mul_of_nonneg_left hW hε.le
    _ = 3 * ε ^ (15 / 16 : ℝ) := by
      calc
        _ = 3 * (ε ^ (1 : ℝ) * ε ^ (-1 / 16 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hε]; norm_num
    _ ≤ _ := hratio
  have hTn : T ^ i ≤ (4 * ε⁻¹) ^ n :=
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_inward_independent_phase_derivative_scale hε))
      hT _).trans (pow_le_pow_right₀
        ((one_le_inward_independent_phase_derivative_scale hε).trans hT) hi)
  have hre : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm x
  have hsm j := ((f j).contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct
    d hε hε₁ hs hdom).1
  have hder (j : ℕ) :
      ContDiffOn ℝ ∞ (fun w ↦ ε ^ j * (inwardIndependentPhasePullback a d ε w (f j)).re) s :=
    contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn (hsm j))
  rw [iteratedFDerivWithin_fun_sum_apply hs hz
    (fun j _ ↦ ((hder j) z hz).of_le (by simp))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
    B * 4 ^ n * 9 * ε ^ (-((n + 1 : ℕ) : ℝ))) (fun j hj ↦ ?_)).trans_eq ?_)
  · change ‖iteratedFDerivWithin ℝ i ((ε ^ j : ℝ) •
      (Complex.reCLM ∘ fun w ↦ inwardIndependentPhasePullback a d ε w (f j))) s z‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply
      ((Complex.reCLM.contDiff.comp_contDiffOn (hsm j) z hz).of_le (by simp)) hs hz,
      norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)]
    refine (mul_le_mul_of_nonneg_left
      ((Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hsm j z hz) hs hz (by simp)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hre).trans
          (hcoef j (Finset.mem_range.mp hj) i hi))) (pow_nonneg hε.le _)).trans ?_
    change ε ^ j * ((B * T ^ i) * W ^ (j + 2)) ≤ _
    calc
      ε ^ j * ((B * T ^ i) * W ^ (j + 2)) =
          (B * T ^ i) * (W ^ 2 * (ε * W) ^ j) := by
            simp only [pow_add, mul_pow]
            ring
      _ ≤ (B * (4 * ε⁻¹) ^ n) * (9 * ε⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTn hB)
          ((mul_le_of_le_one_right (sq_nonneg W)
            (pow_le_one₀ (mul_nonneg hε.le hW₀) hTW)).trans hW')
          (by positivity) (by positivity)
      _ = B * 4 ^ n * 9 * ε ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hε.le, Real.rpow_natCast, ← inv_pow, mul_pow, pow_succ]
        ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

private theorem inward_taylor_velocity_eq_coefficient_sum
    {a ε ℓ : ℝ} {c : ℕ → ℝ} {N Λ : ℕ} (A : IncidentLabels N Λ)
    {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (r K : ℕ) (k : Fin P.count) (ha : 0 < a) (hε : ε ≠ 0) (L : ℕ) :
    let F := truncateProfile (r + 3) (S.fast () k)
    let H := truncateProfile (r + 1) (fun j ↦ (S.slow () j).chart
      (P.centers k) P.chart_pos P.chart_lt P.chart_inside)
    let Gb := radialPotentialCoeff a c ℓ
    let O := inwardProfileOperators a A.P A.d Λ
    let V := C (kappa a) * profileVelocityPolynomial K O F H Gb
    let G := inwardIndependentPotential K A.d ε F H Gb
    (∀ j ≥ L, V.coeff j = 0) →
    EqOn (fun w ↦ 2 * inwardIndependentDeriv a (0, 1, 0) G w)
      (fun w ↦ w.2.1⁻¹ * (1 + ∑ j ∈ Finset.range L,
        ε ^ j * (inwardIndependentPhasePullback a A.d ε w (V.coeff j)).re))
      (inwardIndependentDomain a) := by
  intro F H Gb O V G hL
  have hzero (i : ℕ) (z : profileDomain a) (w : WaveLattice) (hw : w ≠ 0) :
      H i z w = 0 := by
    unfold H truncateProfile
    split
    · exact inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ _ z hw
    · exact SlowProfile.zero_apply z w
  have hfast (i : ℕ) : O.fast (Gb i + H i) = 0 := by
    ext z w
    change fastDirectionalDerivation A.d 0 1 (Gb i + H i) z w = 0
    rw [fastDirectionalDerivation_apply]
    by_cases hw : w = 0
    · subst w
      simp [latticeCharDerivativeMultiplier, quadValue]
    · simp only [SlowProfile.add_apply, Gb, radialPotentialCoeff_apply, latticeDelta,
        ite_eq_right hw, hzero i z w hw, mul_zero, add_zero]
  intro w hw
  let φ := inwardIndependentPhasePullback a A.d ε w
  let U := profileVelocityPolynomial K O F H Gb
  have hκ : φ (kappa a) = (w.2.1 : ℂ) := by
    rw [show φ (kappa a) = layerProfileReconstruct ⟨w.2, hw.2⟩ A.d w.1
      ((w.2.1 - 1) / ε) (kappa a) from inwardIndependentPhasePullback_apply_of_mem _ _ hw.2 _]
    exact layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hV : profilePolynomial L V.coeff = V := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_profilePolynomial]
    split
    · rfl
    · exact (hL j (by omega)).symm
  have he : (layerPolynomialEval φ ε V).re =
      ∑ j ∈ Finset.range L, ε ^ j * (φ (V.coeff j)).re := by
    conv_lhs => rw [← hV, eval_profilePolynomial_core, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have he' : (layerPolynomialEval φ ε V).re = w.2.1 * (layerPolynomialEval φ ε U).re := by
    change (layerPolynomialEval φ ε (C (kappa a) * U)).re = _
    rw [map_mul, show layerPolynomialEval φ ε (C (kappa a)) = φ (kappa a)
      from eval₂_C _ _, hκ, Complex.re_ofReal_mul]
  have hv := inwardIndependentVelocity_eq ha hε K A.P A.d Λ F H Gb hfast hw
  change 2 * inwardIndependentDeriv a (0, 1, 0) G w = w.2.1⁻¹ * _
  change 2 * inwardIndependentDeriv a (0, 1, 0) G w = w.2.1⁻¹ + inwardIndependentPolynomial A.d ε U w at hv
  rw [hv, inwardIndependentPolynomial_apply _ _ _ hw]
  change w.2.1⁻¹ + (layerPolynomialEval φ ε U).re = _
  rw [← he, he', mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (ha.trans_le hw.2.1).ne', one_mul]

private theorem inward_core_radial_jets {a : ℝ} (ha : 1 / 2 ≤ a) (n : ℕ)
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s)
    (hsub : s ⊆ univ ×ˢ (Icc a 2 ×ˢ univ)) {z : InwardIndependentPoint} (hz : z ∈ s) :
    WithinJetBound s z n 2 (fun w ↦ w.2.1) ∧
      WithinJetBound s z n ((n.factorial : ℝ) * (n.factorial : ℝ) * 2 ^ (n + 1) * 2 ^ n)
        (fun w ↦ w.2.1⁻¹) := by
  have hlin : ‖inwardRadialLinear‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Plane)).trans
        (ContinuousLinearMap.norm_snd_le ℝ Plane ProfilePoint))
  have hκ (w : InwardIndependentPoint) (hw : w ∈ s) : 1 / 2 ≤ w.2.1 :=
    ha.trans (hsub hw).2.1.1
  have hκ₀ (w : InwardIndependentPoint) (hw : w ∈ s) : 0 < w.2.1 :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hκ w hw)
  have hjet : WithinJetBound s z n 2 (fun w ↦ w.2.1) := by
    refine ⟨inwardRadialLinear.contDiff.contDiffOn, fun i _ ↦ ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero, Real.norm_of_nonneg (hκ₀ z hz).le]
      exact (hsub hz).2.1.2
    | succ i =>
      change ‖iteratedFDerivWithin ℝ (i + 1) inwardRadialLinear s z‖ ≤ _
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs inwardRadialLinear.contDiff.contDiffAt hz]
      cases i with
      | zero =>
        rw [Nat.zero_add, norm_iteratedFDeriv_one, inwardRadialLinear.fderiv]
        exact hlin.trans (by norm_num)
      | succ i =>
        rw [← norm_iteratedFDeriv_fderiv]
        have he : fderiv ℝ (inwardRadialLinear : InwardIndependentPoint → ℝ) =
            fun _ ↦ inwardRadialLinear := funext fun _ ↦ inwardRadialLinear.fderiv
        rw [he, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        norm_num
  refine ⟨hjet, hjet.inv_real hs hz (by norm_num) (by norm_num)
    (fun w hw ↦ (hκ₀ w hw).ne') ?_⟩
  rw [abs_of_pos (inv_pos.mpr (hκ₀ z hz))]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa only [inv_eq_one_div] using hκ z hz)


/-- The physical collar velocity is bounded below on a selected stage whenever
the weighted fast and slow bounds of its history hold. -/
theorem InwardSequenceStage.History.exists_physicalVelocity_collar_lower
    {ι : Type*} {a J D d ε α : ι → ℝ} {aStar ℓ : ℝ} {N Λ r : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, InwardSequenceStage.History (fun _ : Unit ↦ P u)
      (fun _ ↦ ε u ^ (-1 / 128 : ℝ)) hN hΛ (fun _ ↦ p u) c ℓ r (S u))
    (ha : ∀ u, 1 / 2 ≤ a u) (hℓ : 0 < ℓ)
    (v : ι → ℝ → ℝ) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hαhalf : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    {Cf Cs : ℝ} (hCf : 0 ≤ Cf) (hCs : 0 ≤ Cs)
    (hfast : ∀ u k j, j ≤ r + 2 → ∀ l ≤ 1, ∀ w ≤ 1, ∀ z : profileDomain (a u),
      profileSlowWeight (tsupport ((P u).envelope k)) 1 0 z *
        ((S u r).fast () k j).jetSeminorm l w z ≤ Cf * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j))
    (hslow : ∀ u j, j ≤ r → ∀ m ≤ 1, ∀ t ≥ a u, ∀ x : UnitSphere,
      |iteratedDerivWithin m (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t| ≤
        Cs * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) / (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2)) :
    ∃ η > (0 : ℝ), ∀ u, ε u < η → ∀ t ∈ Icc (a u) (2 * radialCut (ε u)),
      ∀ (x : UnitSphere) (θ : Plane),
      1 / (2 * t) ≤ (S u r).physicalVelocity (P u) (incidentLabels hN hΛ) r
        (ε u) (radialCut (ε u)) (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u))
        (t, J u • (x : Space), θ) := by
  obtain ⟨B, hB, hmargin⟩ := InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le r
  let C := B * (Cf + Cs)
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (3 / 4 : ℝ) < 1 / 2 := by
    have htend : Tendsto (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_const (y := C)).mul
        (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3 / 4 by norm_num))).continuousAt (x := (0 : ℝ))
      change Tendsto (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) (𝓝 0)
        (𝓝 (C * (0 : ℝ) ^ (3 / 4 : ℝ))) at h
      simpa only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), mul_zero] using h
    exact (htend.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨η, hη, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsmall.and (eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨η, hη, fun u hu t ht x θ ↦ ?_⟩
  let L := ε u ^ 2 * ℓ
  let Gb := inwardRadialPotential (α u) L (v u)
  let Rb := radialRatio (α u) L (v u) (radialXi (α u) L t)
  have ha₀ : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u)
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).trans ht.1)
  have hK : 0 < radialCut (ε u) := Real.rpow_pos_of_pos (hε u) _
  have hL : 0 < L := mul_pos (pow_pos (hε u) _) hℓ
  have hGb : ContDiffOn ℝ ∞ Gb (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) hL (hv u)).mono
      (fun _ hs ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).trans hs))
  have hF k j (hj : j ≤ r + 2) :=
    ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) ha₀ k hj
  have hRb : 2 * derivWithin Gb (Ici (a u)) t = Rb := by
    rw [(hasDerivAt_inwardRadialPotential (hα u) hL (hv u) ht₀).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici (a u) t ht.1)]
    change 2 * (Rb / 2) = Rb
    ring
  let R := (S u r).physicalVelocity (P u) (incidentLabels hN hΛ) r
    (ε u) (radialCut (ε u)) Gb (t, J u • (x : Space), θ)
  have herr : |t * (R - Rb)| ≤ C * ε u ^ (3 / 4 : ℝ) := by
    rw [← hRb]
    exact hmargin (P u) (S u r) (incidentLabels hN hΛ) Gb le_rfl (hε u) (hε₁ u)
      ha₀ hCf hCs hGb hF (hfast u) (hslow u) t ht x θ
  have hp := (htail (show ε u ∈ Ioo 0 η from ⟨hε u, hu⟩)).2
    (α u) (hα u) (hαhalf u) (hround u)
    (abs_log_rounded_radial_scale_sub_inv_le (hα u) (hαhalf u) hL (hround u))
    (v u) (hode u) (hcmp u) t ⟨(ha u).trans ht.1, ht.2.trans (by linarith only [hK])⟩
  have hsm := (htail (show ε u ∈ Ioo 0 η from ⟨hε u, hu⟩)).1.le
  have hlo := (abs_le.mp (herr.trans hsm)).1
  rw [mul_sub] at hlo
  apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
  change 1 ≤ R * (2 * t)
  linarith only [hp.2.1, hlo]


private theorem inward_core_jet_add
    {s : Set InwardIndependentPoint} {z : InwardIndependentPoint} {n : ℕ}
    {B C : ℝ} {f g : InwardIndependentPoint → ℝ} (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    (hf : WithinJetBound s z n B f) (hg : WithinJetBound s z n C g) :
    WithinJetBound s z n (B + C) (fun w ↦ f w + g w) := by
  refine ⟨hf.1.add hg.1, fun i hi ↦ ?_⟩
  rw [fun_iteratedFDerivWithin_add_apply ((hf.1 z hz).of_le (by simp))
    ((hg.1 z hz).of_le (by simp)) hs hz]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)
variable {ε : ι → ℝ} (hheatScale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))

include hist ha hD hJ hD₁ B hB hfast₀ hslow₀ hheatScale in
/-- The near-one Taylor velocity and its radial derivative have a common jet
loss of order plus two, uniformly in the chart. The constant can depend on
the retained depth. -/
theorem History.exists_inward_core_taylor_velocity_jets_le
    (n K r : ℕ) (hr : r ≤ M) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) :
    ∃ C ≥ (1 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (s : Set InwardIndependentPoint), UniqueDiffOn ℝ s →
      s ⊆ univ ×ˢ (Icc (a u) 2 ×ˢ univ) → ∀ z ∈ s,
        let A := incidentLabels hN hΛ
        let F := truncateProfile (r + 3) ((S u r).fast () k)
        let H := truncateProfile (r + 1) (fun j ↦ ((S u r).slow () j).chart
          ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
        let G := inwardIndependentPotential K A.d (ε u) F H (radialPotentialCoeff (a u) c ℓ)
        let R := fun w ↦ 2 * inwardIndependentDeriv (a u) (0, 1, 0) G w
        let Rκ := inwardIndependentDeriv (a u) (0, 1, 0) R
        ∀ i ≤ n,
          ‖iteratedFDerivWithin ℝ i (fun w : InwardIndependentPoint ↦ w.2.1) s z‖ ≤
            C * ε u ^ (-((n + 2 : ℕ) : ℝ)) ∧
          ‖iteratedFDerivWithin ℝ i R s z‖ ≤ C * ε u ^ (-((n + 2 : ℕ) : ℝ)) ∧
          ‖iteratedFDerivWithin ℝ i Rκ s z‖ ≤ C * ε u ^ (-((n + 2 : ℕ) : ℝ)) := by
  have hfast : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    intro l j b
    obtain ⟨C, hC, hf⟩ := hfast₀ l j b 0
    exact ⟨C, hC, fun u k m hm i hi w hw z ↦ by
      simpa only [profileSlowWeight, pow_zero, mul_one] using hf u k m hm i hi w hw z⟩
  obtain ⟨_, L, _, hL, hj⟩ :=
    History.exists_uniform_flat_independent_coefficient_jet_budgets_of_varying_starts
      P hist ha hD hJ hD₁ B hB hfast hslow₀ K
  obtain ⟨_, _, E, hE, hj⟩ := hj (n + 1)
  obtain ⟨η, hη, hratio⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    eventually_inward_core_coefficient_ratio_le_one
  let I := (((n + 1).factorial : ℝ) * (n + 1).factorial * 2 ^ (n + 1 + 1)) * 2 ^ (n + 1)
  let C := 2 ^ (n + 1) * I * (1 + (L : ℝ) * (E * 4 ^ (n + 1) * 9))
  have hC : 0 ≤ C := by dsimp only [C, I]; positivity
  refine ⟨2 + C, by linarith only [hC], η, hη, ?_⟩
  intro u hu k s hs hsrad z hz A F H G R Rκ i hi
  let V := Polynomial.C (kappa (a u)) * profileVelocityPolynomial K
    (inwardProfileOperators (a u) A.P A.d Λ) F H (radialPotentialCoeff (a u) c ℓ)
  let f := fun w : InwardIndependentPoint ↦
    ∑ j ∈ Finset.range L, ε u ^ j * (inwardIndependentPhasePullback (a u) A.d (ε u) w (V.coeff j)).re
  have hsub : s ⊆ inwardIndependentDomain (a u) :=
    fun _ hw ↦ ⟨(hsrad hw).1, (hsrad hw).2.1.1, (hsrad hw).2.2⟩
  have hdom : MapsTo Prod.snd s (profileDomain (a u)) := fun _ hw ↦ (hsub hw).2
  obtain ⟨_, hv, hj⟩ := hj u r hr k (hε u) (hε₁ u) hs hdom
  have hcoef (j : ℕ) (_ : j < L) (i : ℕ) (hi : i ≤ n + 1) := (hj z hz i hi j).2
  let X := ε u ^ (-((n + 2 : ℕ) : ℝ))
  have hX : 1 ≤ X := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hf : WithinJetBound s z (n + 1) ((L : ℝ) * (E * 4 ^ (n + 1) * 9) * X) f := by
    refine ⟨ContDiffOn.sum (fun j _ ↦ contDiffOn_const.mul
      (Complex.reCLM.contDiff.comp_contDiffOn (hv j))), ?_⟩
    exact norm_iteratedFDerivWithin_inward_velocity_coefficient_sum_le
      (hε u) (hε₁ u) hE (hratio ⟨hε u, hu⟩) hs hdom hz
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((ha u).1.trans (hsrad hz).2.1.1),
        (hsrad hz).2.1.2⟩
      (fun j hj i hi ↦ by simpa only [hheatScale u] using hcoef j hj i hi)
  obtain ⟨hrad, hinv⟩ := inward_core_radial_jets (ha u).1 (n + 1) hs hsrad hz
  have hsum := inward_core_jet_add hs hz
    (WithinJetBound.const (1 : ℝ) (show ‖(1 : ℝ)‖ ≤ 1 by simp)) hf
  have hprod := hinv.mul_real hsum hs hz
  have hR := (inward_taylor_velocity_eq_coefficient_sum A (P u) (S u r) r K k
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1) (hε u).ne' L (hL u r hr k))
  have hR' : EqOn R (fun w ↦ w.2.1⁻¹ * (1 + f w)) s := hR.mono hsub
  have hRj : WithinJetBound s z (n + 1) (C * X) R := by
    refine ⟨hprod.1.congr hR', fun j hj ↦ ?_⟩
    rw [iteratedFDerivWithin_congr hR' hz j]
    refine (hprod.2 j hj).trans ?_
    dsimp only [C]
    rw [mul_assoc (2 ^ (n + 1) * I)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hX]) (by positivity)
  have he : ‖((0, 1, 0) : InwardIndependentPoint)‖ = 1 := by simp [Prod.norm_def]
  have hg : ContDiffOn ℝ ∞ G (inwardIndependentDomain (a u)) := by
    unfold G inwardIndependentPotential
    exact (contDiffOn_const.mul (Real.contDiffOn_log.comp inwardRadialLinear.contDiff.contDiffOn
      (fun w (hw : w ∈ inwardIndependentDomain (a u)) ↦
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).1.trans hw.2.1)).ne'))).add
      (contDiffOn_inwardIndependentPolynomial _ _ _)
  have hRs : ContDiffOn ℝ ∞ R (inwardIndependentDomain (a u)) :=
    contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hg _)
  have hder : EqOn Rκ (fun w ↦ fderivWithin ℝ R s w (0, 1, 0)) s := fun w hw ↦
    congrArg (fun L : InwardIndependentPoint →L[ℝ] ℝ ↦ L (0, 1, 0))
      (fderivWithin_subset hsub (hs w hw) (hRs.differentiableOn (by simp) w (hsub hw))).symm
  have hRκ : ‖iteratedFDerivWithin ℝ i Rκ s z‖ ≤ C * X := by
    rw [iteratedFDerivWithin_congr hder hz i]
    have h := norm_iteratedFDerivWithin_clm_apply_const
      (c := ((0, 1, 0) : InwardIndependentPoint))
      (hRj.1.fderivWithin hs (m := ∞) (by simp) z hz) hs hz (n := i) (by simp)
    rw [norm_iteratedFDerivWithin_fderivWithin hs hz, he, one_mul] at h
    exact h.trans (hRj.2 (i + 1) (by omega))
  refine ⟨(hrad.2 i (by omega)).trans ?_, (hRj.2 i (by omega)).trans ?_, hRκ.trans ?_⟩
  · exact (le_add_of_nonneg_right hC).trans
      (le_mul_of_one_le_right (by positivity) hX)
  all_goals exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

end InwardSequenceStage


/-- On the packet core, the radial derivative of the blended representative
is the physical velocity at the corresponding spherical point. -/
theorem InwardSequenceStage.inwardPacketInitialVelocity_eq_physicalVelocity_core
    {a aStar J D d ε K : ℝ} {N Λ r : ℕ} {Gb GbExt : ℝ → ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (hD : 0 < D) (hDJ : 4 * D < J)
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hExt : ContDiff ℝ ∞ GbExt)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : Plane × ℝ × Space → ℝ} (hV : ContDiff ℝ ∞ V)
    (hext : EqOn V (fun w ↦ S.physicalPotential P A r ε K Gb (w.2.1, J • w.2.2, w.1))
      (univ ×ˢ (Ici a ×ˢ univ)))
    (k : Fin P.count) (y : UnitSphere) (hy : dist y (P.centers k) ≤ 3 * D / J)
    {t : ℝ} (ht : a ≤ t) (θ : Plane) :
    let x := frameProjection (P.centers k) (J • (y : Space))
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    inwardPacketInitialVelocity (P.centers k) J D ρ GbExt V (t, (θ, x)) =
      S.physicalVelocity P A r ε K Gb (t, J • (y : Space), θ - ρ • x) := by
  intro x ρ
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hframe : frameChart (P.centers k) J x = J • (y : Space) :=
    frameChart_frameProjection_of_mem_inward_taper P k y
      (hy.trans (div_le_div_of_nonneg_right (by linarith only [hD]) hJ.le))
  have hy' : dist (J • (y : Space)) (J • (P.centers k : Space)) ≤ 3 * D := by
    change dist (sphereDilation hJ y) (sphereDilation hJ (P.centers k)) ≤ 3 * D
    rw [dist_sphereDilation, mul_comm J]
    exact (le_div_iff₀ hJ).mp hy
  have hx : frameChartPlanarNorm x ≤ 3 * D := by
    have h := frameChart_planarNorm_le_chord (P.centers k) J x
    rw [hframe, ← dist_eq_norm] at h
    exact h.trans hy'
  let φ := θ - ρ • x
  have hline : HasDerivAt (fun s : ℝ ↦ (φ, s, (y : Space)))
      ((0, 1, 0) : Plane × ℝ × Space) t :=
    (hasDerivAt_const t φ).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y : Space)))
  have hd := ((hV.differentiable (by simp) (φ, t, (y : Space))).hasFDerivAt.comp_hasDerivAt
    t hline).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a t ht)
  rw [inwardPacketInitialVelocity_eq hD hDJ _ _ hExt hV]
  change (1 - inwardSpatialTaper D x) * (2 * deriv GbExt t) +
    inwardSpatialTaper D x * (2 * fderiv ℝ V (φ, t, J⁻¹ • frameChart (P.centers k) J x) (0, 1, 0)) = _
  rw [inwardSpatialTaper_eq_one hD hx, sub_self, zero_mul, zero_add, one_mul, hframe,
    inv_smul_smul₀ hJ.ne', InwardSequenceStage.physicalVelocity,
    inwardGraphRadial_eq_derivWithin (S.contDiffOn_physicalPotential P A r ε K hGb hF) ht]
  exact congrArg (2 * ·) (hd.symm.trans (derivWithin_congr
    (fun s hs ↦ hext (show (φ, s, (y : Space)) ∈ univ ×ˢ (Ici a ×ˢ univ)
      from ⟨mem_univ _, hs, mem_univ _⟩))
    (hext ⟨mem_univ φ, ht, mem_univ _⟩)))


namespace InwardSequenceStage

open Polynomial

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in

/-- The exact packet core, with the velocity margins and polynomial loss
derived from the history, has cubic-height mean residual of order epsilon
after division by epsilon squared. The required Taylor depth depends on the
derivative order via the fixed loss `n + 2`. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_cubic_residual_mean_le
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (Dh : ℝ) (hDh : 0 ≤ Dh)
    (hdepth : 3 + ((n + 2 : ℕ) : ℝ) * (2 * n + 1 : ℕ) ≤ ((m + 1 : ℕ) : ℝ))
    (hr : inwardCoreResidualStage n 3 ≤ 2 * m - 2) (hrM : 2 * m - 2 = M)
    (v : ι → ℝ → ℝ) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
        ∀ {s : Set InwardIndependentPoint}, IsOpen s →
        s ⊆ univ ×ˢ (Icc (a u) 2 ×ˢ univ) →
        (∀ w ∈ s, w.2.1 ≤ radialCut (ε u) / 4 ∧
          ∃ y' : UnitSphere, dist y' ((P u).centers k) ≤ 3 * D u / J u ∧
            w.2.2 = frameProjection ((P u).centers k) (J u • (y' : Space))) →
        ∀ {V : Plane × ℝ × Space → ℝ} {GbExt : ℝ → ℝ} {Q : Phase → ℝ} {c₀ : ℝ},
          ContDiff ℝ ∞ V → ContDiff ℝ ∞ GbExt → ContDiff ℝ ∞ Q →
          let A := incidentLabels hN hΛ
          let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
          EqOn V (fun w ↦ (S u M).physicalPotential (P u) A M (ε u) (radialCut (ε u))
            Gb (w.2.1, J u • w.2.2, w.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) →
          let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
          let G := inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ GbExt V
          let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (D u) ρ GbExt V
          ContDiff ℝ ∞ (inwardInitialCorrector (ε u) c₀ N Λ R Q) →
          (∀ z, R (inwardInitialHeight (ε u) c₀ N Λ R Q z, z) ≠ 0) →
          let x := frameProjection ((P u).centers k) (J u • (y : Space))
          let height (θ w : Plane) := (inwardInitialHeight (ε u) c₀ N Λ R Q (θ, w), (θ, w))
          (∀ θ : Plane, (θ, (height θ x).1, x) ∈ s) →
          (∀ (θ : Plane) (i : ℕ), 1 ≤ i → i ≤ n →
            ‖iteratedFDeriv ℝ i (height θ) x‖ ≤ Dh ^ i) →
          ‖iteratedFDeriv ℝ n (fun w ↦ angularMean (fun θ ↦
            inwardInitialFlatModelResidual (ε u) ℓ N Λ G R (height θ w)) / ε u ^ 2) x‖ ≤ C * ε u := by
  subst M
  let r := 2 * m - 2
  let loss : ℝ := (n + 2 : ℕ)
  have hloss : 0 ≤ loss := by dsimp only [loss]; positivity
  have hscale (u : ι) : D₁ u = ε u ^ (-1 / 128 : ℝ) := by rw [hheatScale u, neg_div]
  have hh := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀
  obtain ⟨E, hE, hf, hs⟩ := hh 1 1 1 0
  obtain ⟨η₀, hη₀, hphysical⟩ := History.exists_physicalVelocity_collar_lower P
    (fun u ↦ by rw [← hscale u]; exact hist u) (fun u ↦ (ha u).1) hℓ
    v hε hε₁ hα hα₁ hround hv hode hcmp hE hE
    (fun u k j hj l hl w hw z ↦ by
      simpa only [hscale u] using hf r le_rfl u k j hj l hl w hw z)
    (fun u j hj l hl t ht y ↦ by
      simpa only [hscale u, scaledSphereWord, List.length_nil, add_zero, pow_one] using
        hs r le_rfl u j hj l [] (by simpa only [List.length_nil, add_zero] using hl) t ht y)
  obtain ⟨E₁, hE₁, η₁, hη₁, htaylor⟩ :=
    History.exists_inward_core_taylor_velocity_jets_le
      P hist ha hD hJ hD₁ B hB hfast₀ hslow₀ hscale n (2 * (m + 1)) r le_rfl hε hε₁
  obtain ⟨E₂, hE₂, hrad⟩ := eventually_inward_independent_radial_velocity_difference_le hc hrec hℓ
    (m + 1) n 1 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, E₂ * e ≤ 1 / 8 := by
    have h := ((continuous_const (y := E₂)).mul (continuous_id : Continuous (id : ℝ → ℝ))).continuousAt
      (x := (0 : ℝ))
    have h' : Tendsto (fun e : ℝ ↦ E₂ * e) (𝓝 0) (𝓝 0) := by
      change Tendsto (fun e : ℝ ↦ E₂ * e) (𝓝 0) (𝓝 (E₂ * 0)) at h
      simpa only [mul_zero] using h
    exact (h'.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨η₂, hη₂, hrad⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hrad.and hsmall)
  obtain ⟨C, hC, η₃, hη₃, hres⟩ :=
    History.exists_norm_iteratedFDeriv_inward_cubic_residual_mean_le
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius hm n loss (E₁ + E₂) 8 Dh hDh
      (hE₁.trans (le_add_of_nonneg_right hE₂)) (by norm_num) hloss hdepth hr le_rfl
      v hε hα hα₁ hround hv hode hcmp
  refine ⟨C, hC, min η₀ (min η₁ (min η₂ η₃)),
    lt_min hη₀ (lt_min hη₁ (lt_min hη₂ hη₃)), ?_⟩
  intro u hu k y hy s hs hsrad hcore V GbExt Q c₀ hV hExt hQ A Gb hrep ρ G R hH hU x height hmem hh
  have hu₀ := hu.trans_le (min_le_left _ _)
  have hu' := hu.trans_le (min_le_right _ _)
  have hu₁ := hu'.trans_le (min_le_left _ _)
  have hu'' := hu'.trans_le (min_le_right _ _)
  have hu₂ := hu''.trans_le (min_le_left _ _)
  have hu₃ := hu''.trans_le (min_le_right _ _)
  have ha₀ : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hL : 0 < ε u ^ 2 * ℓ := mul_pos (pow_pos (hε u) _) hℓ
  have hK : 0 < radialCut (ε u) := Real.rpow_pos_of_pos (hε u) _
  have hcut : 1 ≤ radialCut (ε u) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
  have hD₀ : 0 < D u := zero_lt_one.trans_le (hD u)
  have hDJ : 4 * D u < J u := (by linarith only [hD₀] : 4 * D u < 12 * D u).trans_le (hJ u)
  have hG := contDiff_inwardPacketInitialPotential hD₀ hDJ ((P u).centers k) ρ hExt hV
  have hR := contDiff_inwardPacketInitialVelocity hD₀ hDJ ((P u).centers k) ρ hExt hV
  have hGb := contDiffOn_inwardRadialPotential (hα u) hL (hv u)
  have hF (k' : Fin (P u).count) (j : ℕ) (hj : j ≤ r + 2) :=
    ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) ha₀.le k' hj
  let F := truncateProfile (r + 3) ((S u r).fast () k)
  let H := truncateProfile (r + 1) (fun j ↦ ((S u r).slow () j).chart
    ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
  let C₀ := inwardIndependentPolynomial A.d (ε u)
    (X ^ 2 * profilePolynomial (2 * (m + 1)) (fun j ↦ H j + F j))
  let Gt := inwardIndependentPotential (2 * (m + 1)) A.d (ε u) F H (radialPotentialCoeff (a u) c ℓ)
  let Δ := fun t ↦ Gb t - inwardRadialTaylorPotential c ℓ (ε u) (m + 1) t
  let g := fun w : InwardIndependentPoint ↦ Gt w + Δ w.2.1
  let er : InwardIndependentPoint := (0, 1, 0)
  let R₀ := fun w ↦ 2 * inwardIndependentDeriv (a u) er g w
  let R₁ := fun w ↦ 2 * inwardIndependentDeriv (a u) er Gt w
  have hsub : s ⊆ inwardIndependentDomain (a u) :=
    fun _ hw ↦ ⟨(hsrad hw).1, (hsrad hw).2.1.1, (hsrad hw).2.2⟩
  have hchart : EqOn (fun w : InwardIndependentPoint ↦ Gb w.2.1 + C₀ w)
      (G ∘ independentToInitial) s := by
    intro w hw
    obtain ⟨ht, y', hy', hx'⟩ := hcore w hw
    have he := inwardPacketInitialPotential_eq_independent_core (GbExt := GbExt) (P u) A (S u r)
      (r := r) (j := 2 * (m + 1)) (by dsimp only [r]; omega) hD₀ hK hrep k y' hy'
      ⟨w.2.1, (hsrad hw).2.1.1⟩ ht w.1
    dsimp only at he
    rw [← hx'] at he
    exact he.symm
  have hGt : ContDiffOn ℝ ∞ Gt (inwardIndependentDomain (a u)) := by
    unfold Gt inwardIndependentPotential
    exact (contDiffOn_const.mul (Real.contDiffOn_log.comp inwardRadialLinear.contDiff.contDiffOn
      (fun w (hw : w ∈ inwardIndependentDomain (a u)) ↦ (ha₀.trans_le hw.2.1).ne'))).add (contDiffOn_inwardIndependentPolynomial _ _ _)
  have hΔ : ContDiffOn ℝ ∞ Δ (Ioi 0) := hGb.sub
    (fun _ ht ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ (ε u) (m + 1) ht).contDiffWithinAt)
  have hmapped : MapsTo inwardRadialLinear (inwardIndependentDomain (a u)) (Ioi 0) :=
    fun _ hw ↦ ha₀.trans_le hw.2.1
  have hg := hGt.add (hΔ.comp inwardRadialLinear.contDiff.contDiffOn hmapped)
  have hGe : EqOn g (G ∘ independentToInitial) s := by
    intro w hw
    have h := inwardIndependentPotential_radialTaylor_eq hc ℓ (ε u) (m + 1) A.d F H w (hsub hw)
    change Gt w = inwardRadialTaylorPotential c ℓ (ε u) (m + 1) w.2.1 + C₀ w at h
    change Gt w + Δ w.2.1 = _
    rw [h, ← hchart hw]
    unfold Δ
    ring
  have hlow (w : InwardIndependentPoint) (hw : w ∈ s) : (1 / 4 : ℝ) ≤ R₀ w := by
    obtain ⟨_, y', hy', hx'⟩ := hcore w hw
    have ht := (hsrad hw).2.1
    have he := independentDeriv_eq_fderiv_of_eqOn hs.uniqueDiffOn hsub hG hg hGe w hw er
    have hv' : R₀ w = R (w.2.1, (w.1, w.2.2)) := congrArg (2 * ·) he
    rw [hv', hx']
    unfold R ρ
    rw [inwardPacketInitialVelocity_eq_physicalVelocity_core
      (P u) A (S u r) hD₀ hDJ (hGb.mono (fun _ ht ↦ ha₀.trans_le ht)) hExt hF hV hrep k y' hy' ht.1 w.1]
    have ht₀ : 0 < w.2.1 := ha₀.trans_le ht.1
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * w.2.1)
      (by linarith only [ht.2] : 2 * w.2.1 ≤ 4)).trans
      (hphysical u hu₀ w.2.1 ⟨ht.1, ht.2.trans (by linarith only [hcut])⟩ y' _)
  have herror (w : InwardIndependentPoint) (hw : w ∈ s) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun w ↦ R₀ w - R₁ w) s w‖ ≤ E₂ * ε u := by
    have hdiff := (inwardIndependentVelocity_radial_add_sub ha₀ hGt hΔ).1
    rw [iteratedFDerivWithin_congr (hdiff.mono hsub) hw i, ← iteratedDeriv_one]
    have hsm : ContDiffOn ℝ ∞ (fun w : InwardIndependentPoint ↦ 2 * iteratedDeriv 1 Δ w.2.1)
        (inwardIndependentDomain (a u)) := by
      rw [iteratedDeriv_one]
      exact contDiffOn_const.mul ((hΔ.deriv_of_isOpen isOpen_Ioi (by simp)).comp
        inwardRadialLinear.contDiff.contDiffOn hmapped)
    rw [iteratedFDerivWithin_subset hsub hs.uniqueDiffOn (uniqueDiffOn_inwardIndependentDomain _)
      (hsm.of_le (by simp)) hw]
    have h := (hrad (show ε u ∈ Ioo 0 η₂ from ⟨hε u, hu₂⟩)).1
      (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u) (a u) (ha u).1
      w ⟨(hsub hw).2.1, (hsrad hw).2.1.2.trans (by linarith only [hcut])⟩ i hi 1 (by decide)
    simpa only [Real.rpow_one] using h
  refine hres u hu₃ k y hy hs hsrad hG hR hQ hH (fun _ ↦ rfl) hU hchart ?_ hmem ?_ hh
  · intro w hw
    have he := herror w hw 0 (Nat.zero_le n)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at he
    have hsm := (hrad (show ε u ∈ Ioo 0 η₂ from ⟨hε u, hu₂⟩)).2
    have hlo := hlow w hw
    have he' := (abs_le.mp (he.trans hsm)).2
    constructor <;> norm_num <;> linarith only [hlo, he']
  · intro θ i hi
    let z : InwardIndependentPoint := (θ, (height θ x).1, x)
    have hz : z ∈ s := hmem θ
    have hb := htaylor u hu₁ k s hs.uniqueDiffOn hsrad z hz i hi
    let T := ε u ^ (-loss)
    have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (neg_nonpos.mpr hloss)
    have hB' : E₁ * T ≤ (E₁ + E₂) * T :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE₂) (zero_le_one.trans hT)
    refine ⟨hb.1.trans hB', ?_, hb.2.1.trans hB', hb.2.2.trans hB'⟩
    have hsm₀ : ContDiffOn ℝ ∞ R₀ s :=
      (contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hg er)).mono hsub
    have hsm₁ : ContDiffOn ℝ ∞ R₁ s :=
      (contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hGt er)).mono hsub
    have he : EqOn R₀ (fun w ↦ (R₀ w - R₁ w) + R₁ w) s := fun w _ ↦ (sub_add_cancel _ _).symm
    change ‖iteratedFDerivWithin ℝ i R₀ s z‖ ≤ _
    rw [iteratedFDerivWithin_congr he hz i, fun_iteratedFDerivWithin_add_apply
      (((hsm₀.sub hsm₁) z hz).of_le (by simp)) ((hsm₁ z hz).of_le (by simp)) hs.uniqueDiffOn hz]
    refine (norm_add_le _ _).trans ((add_le_add (herror z hz i hi) hb.2.1).trans ?_)
    have h := mul_le_mul_of_nonneg_left ((hε₁ u).trans hT) hE₂
    change E₂ * ε u + E₁ * T ≤ (E₁ + E₂) * T
    rw [add_mul, add_comm (E₁ * T)]
    exact add_le_add h le_rfl

end InwardSequenceStage

/-- The leading-sign packet selection gives the same finite history for the
physical extension, exterior remainder, and cubic core residual. The depth
is chosen after fixing the derivative-order loss, and the selection retains
the envelope jets and the two-sided radial comparison. -/
theorem exists_inward_sign_history_with_cubic_residual (n : ℕ) (accuracy : ℝ) :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage n accuracy ≤ r ∧ 1 ≤ m ∧ accuracy + 1 ≤ (m : ℝ) ∧
          3 + ((n + 2 : ℕ) : ℝ) * (2 * n + 1 : ℕ) ≤ ((m + 1 : ℕ) : ℝ) ∧
          c 0 = 1 ∧ c 1 = 2 ∧
          (∀ j : ℕ, 0 < j →
            (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
          let I := Ioo (0 : ℝ) ε₀
          let ε : I → ℝ := Subtype.val
          let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
          let D := fun u => ε u ^ (-1 / 256 : ℝ)
          let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
          let K := fun u => radialCut (ε u)
          let L := fun u => ε u ^ 2 * ℓ
          ∃ exponent : I → ℕ,
            let α := fun u => 2 / ((exponent u : ℝ) - 1)
            let J := fun u => nullSphereRadius (α u * L u)
            (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
              |(exponent u : ℝ) - (1 + 2 * L u * Real.exp (1 / ε u))| ≤ 1 ∧
              0 < α u ∧ |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 ∧
              ε u ≤ 1 ∧ d ≤ D u ∧ 120 * D u ≤ D₁ u ∧ D₁ u ≤ J u ∧
              a u ∈ Ico (1 / 2 : ℝ) 1 ∧ 4 ≤ K u) ∧
            ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
              (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
              (H₀ : ∀ u, InwardSmoothBackground (a u))
              (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
              (v : I → ℝ → ℝ)
              (hD : ∀ u, 1 ≤ D u)
              (ha₀ : ∀ u, 0 ≤ a u)
              (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
                |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
                  burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
              (∀ u, History (fun _ : Unit => P u) (fun _ => D₁ u)
                hN₀ hΛ (fun _ => p u) c ℓ r (S u)) ∧
              (∀ u,
                let V := fun k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
                  (P u).chart_pos (P u).chart_lt (P u).chart_inside
                let F := fun k => (p u k).firstInwardInput
                let Gb := radialPotentialCoeff (a u) c ℓ
                let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
                ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
                  let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                    (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
                    (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
                      ((P u).envelope_compact k) (hquarter u k) (ha₀ u) (hR k))
                  S u 0 = initial (fun _ : Unit => P u) (fun _ => p u)
                    (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ u)) ∧
              (∀ u k, resonantModes A.P A.d Λ
                (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
              (∀ u s, s ≤ r → (S u s).slow () 0 = H₀ u) ∧
              (∀ u,
                let source := globalFirstHeatSource N Λ (P u).centers (P u).envelope
                  (P u).radius_ge_one (hD u)
                inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 source (H₀ u) ∧
                  SolvesInwardSphericalHeat (J u) source (H₀ u)) ∧
              (∀ u s, s ≤ r → SolvesInwardSphericalHeat (J u)
                (inwardStepHeatSource (P u) A c ℓ 2 ((S u s).fast ()) ((S u s).slow ()))
                ((S u s).slow () 0)) ∧
              (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
                (∀ q ≤ r, ∀ u k i, i ≤ q + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
                  profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                    ((S u q).fast () k i).jetSeminorm l w z ≤ C * D₁ u ^ (8 * i)) ∧
                (∀ q ≤ r, ∀ u i, i ≤ q → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
                  ∀ t ≥ a u, ∀ y : UnitSphere,
                    |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
                      (fun t' => ((S u q).slow () i).value (t', x)) (Ici (a u)) t) y| ≤
                      C * D₁ u ^ (8 * i + 2) / (1 + t / D₁ u ^ 2) ^ b)) ∧
              (∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
                ∀ u q, q ≤ r → ∀ k (z : profileDomain (a u)),
                  (kappaDerivation (a u) (((S u q).slow () 0).chart ((P u).centers k)
                    (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
                  (z.val.1 ≤ 2 → ((S u q).fast () k 1).jetSeminorm n j z ≤ Cfast)) ∧
              (∀ j, ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ r →
                ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ j → ∀ y : UnitSphere,
                  |scaledSphereWord (J u) w (fun z : UnitSphere =>
                    (P u).correction z - (J u ^ 2)⁻¹ * sphereLaplacian (fun x : UnitSphere =>
                      ((S u s).slow () 0).value (1, x)) z) y| ≤ C * ε u ^ (1 / 256 : ℝ)) ∧
              (∀ u k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
                let x := frameProjection ((P u).centers k) (J u • (y : Space))
                let lam := (P u).envelope k
                2 * ℓ + angularEnvelopeFunctional N Λ (lam x) + (P u).correction y / 2 -
                  (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
                    fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
                  -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2) ∧
              (∀ u, ContDiff ℝ ∞ (v u) ∧ Function.Odd (v u) ∧ v u 0 = 0 ∧
                deriv (v u) 0 = 2 * (1 - α u) / 3 ∧
                ∀ t, t ≠ 0 → HasDerivAt (v u) (radialField (α u) t (v u t)) t) ∧
              (∀ u,
                let Gb := inwardRadialPotential (α u) (L u) (v u)
                let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici (a u) ×ˢ univ)
                let f := fun z : (ℝ × ℝ) × ℝ × Space => (S u r).physicalPotential (P u) A r
                  (ε u) (K u) Gb (z.2.1, J u • z.2.2, z.1)
                ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧ EqOn V f s ∧
                  (∀ j : ℕ, EqOn (iteratedFDeriv ℝ j V) (iteratedFDerivWithin ℝ j f s) s) ∧
                  (∀ t x θ₂, Function.Periodic (fun θ₁ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  (∀ t x θ₁, Function.Periodic (fun θ₂ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  ∀ (Ω : ℝ × ℝ) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                    phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)) =
                      (S u r).physicalVelocity (P u) A r (ε u) (K u) Gb
                        (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
              (∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), η ≤ ε₀ ∧ ∀ u, ε u < η →
                ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * K u), ∀ y : UnitSphere,
                  (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
                  let Gb := inwardRadialPotential (α u) (L u) (v u)
                  ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space =>
                    exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (K u) Gb
                      z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
                    (Icc (a u) (2 * K u) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ accuracy) ∧
              (∃ C : ℕ → ℝ, ∀ u k j x, ‖iteratedFDeriv ℝ j ((P u).envelope k) x‖ ≤ C j) ∧
              (∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
              ∀ Dh ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
                ∀ k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
                  ∀ {s : Set InwardIndependentPoint}, IsOpen s →
                  s ⊆ univ ×ˢ (Icc (a u) 2 ×ˢ univ) →
                  (∀ w ∈ s, w.2.1 ≤ radialCut (ε u) / 4 ∧
                    ∃ y' : UnitSphere, dist y' ((P u).centers k) ≤ 3 * D u / J u ∧
                      w.2.2 = frameProjection ((P u).centers k) (J u • (y' : Space))) →
                  ∀ {V : Plane × ℝ × Space → ℝ} {GbExt : ℝ → ℝ} {Q : Phase → ℝ} {c₀ : ℝ},
                    ContDiff ℝ ∞ V → ContDiff ℝ ∞ GbExt → ContDiff ℝ ∞ Q →
                    let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
                    EqOn V (fun w ↦ (S u r).physicalPotential (P u) A r (ε u) (radialCut (ε u))
                      Gb (w.2.1, J u • w.2.2, w.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) →
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let G := inwardPacketInitialPotential ((P u).centers k) (J u) (D u) ρ GbExt V
                    let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (D u) ρ GbExt V
                    ContDiff ℝ ∞ (inwardInitialCorrector (ε u) c₀ N Λ R Q) →
                    (∀ z, R (inwardInitialHeight (ε u) c₀ N Λ R Q z, z) ≠ 0) →
                    let x := frameProjection ((P u).centers k) (J u • (y : Space))
                    let height (θ w : Plane) := (inwardInitialHeight (ε u) c₀ N Λ R Q (θ, w), (θ, w))
                    (∀ θ : Plane, (θ, (height θ x).1, x) ∈ s) →
                    (∀ (θ : Plane) (i : ℕ), 1 ≤ i → i ≤ n →
                      ‖iteratedFDeriv ℝ i (height θ) x‖ ≤ Dh ^ i) →
                    ‖iteratedFDeriv ℝ n (fun w ↦ angularMean (fun θ ↦
                      inwardInitialFlatModelResidual (ε u) ℓ N Λ G R (height θ w)) / ε u ^ 2) x‖ ≤ C * ε u := by
  classical
  obtain ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hBC, hpackets⟩ :=
    exists_inward_packets_with_uniform_leading_margin
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hΛlarge
  have hΛ := hΛ₀.trans hΛlarge
  refine ⟨hΛ, ?_⟩
  intro d hd hN₀ A ℓ
  have hN₁ : 1 ≤ N := Nat.one_le_of_lt hN₀
  have hC (j : ℕ) := (hBC j).2
  have hℓ : 0 < ℓ := by
    have hΛpos : 0 < Λ := zero_lt_four.trans_le hΛ
    dsimp only [ℓ]
    positivity
  let depth : ℝ := 3 + ((n + 2 : ℕ) : ℝ) * (2 * n + 1 : ℕ)
  let stage := max (inwardCoreResidualStage n accuracy) (inwardCoreResidualStage n 3)
  obtain ⟨m, hm⟩ := exists_nat_ge (max ((stage : ℝ) + 1) (max (accuracy + 1) depth))
  have hstage : stage + 1 ≤ m := by
    exact_mod_cast ((le_max_left ((stage : ℝ) + 1) (max (accuracy + 1) depth)).trans hm)
  have hm₁ : 1 ≤ m := by omega
  have hmA : accuracy + 1 ≤ (m : ℝ) :=
    (le_max_left (accuracy + 1) depth).trans
      ((le_max_right ((stage : ℝ) + 1) (max (accuracy + 1) depth)).trans hm)
  have hdepth : depth ≤ ((m + 1 : ℕ) : ℝ) := calc
    depth ≤ max (accuracy + 1) depth := le_max_right _ _
    _ ≤ (m : ℝ) := (le_max_right ((stage : ℝ) + 1) _).trans hm
    _ ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  let r := 2 * m - 2
  have hrStage : stage ≤ r := by dsimp only [r]; omega
  have hr : inwardCoreResidualStage n accuracy ≤ r := (le_max_left _ _).trans hrStage
  have hrCore : inwardCoreResidualStage n 3 ≤ r := (le_max_right _ _).trans hrStage
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  obtain ⟨δ, hδ, hscale⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_exists_odd_inward_envelope_scales hℓ hd)
  let I₁ := Ioo (0 : ℝ) δ
  have hs (u : I₁) := hscale u.property
  choose e heod hefive henear herest using fun u : I₁ => (hs u).2.2.2.2.2.2
  let D₀ : I₁ → ℝ := fun u => u.val ^ (-1 / 256 : ℝ)
  let D₁₀ : I₁ → ℝ := fun u => u.val ^ (-1 / 128 : ℝ)
  let J₀ : I₁ → ℝ := fun u => nullSphereRadius ((2 / ((e u : ℝ) - 1)) * (u.val ^ 2 * ℓ))
  have hdD (u : I₁) : d ≤ D₀ u := (hs u).2.2.2.1
  have hDD₁ (u : I₁) : 120 * D₀ u ≤ D₁₀ u := (hs u).2.2.2.2.2.1
  have hD₁J (u : I₁) : D₁₀ u ≤ J₀ u := (herest u).2.2
  have hg (u : I₁) := inward_packet_history_scale_bounds hd (hdD u) (hDD₁ u) (hD₁J u)
  choose Q henv hcorr hlead using fun u : I₁ =>
    hpackets hN₁ hΛlarge hd (hdD u) ((hDD₁ u).trans (hD₁J u))
  obtain ⟨a₀, ha₀, hhist⟩ := exists_weighted_inward_packet_history_adjusted
    hN hΛ Q B C hC c r hd (fun u => (hg u).1) (fun u => (hg u).2.1)
    (fun u => (hg u).2.2) henv hcorr
  obtain ⟨b, hb, _, hinc⟩ :=
    exists_uniform_weighted_packet_incident_jets_varying_start hN hΛ Q C hC henv
  obtain ⟨aDiag, haDiag, hdiagOnSlab⟩ := exists_inward_adjusted_step_start hN hΛ
  obtain ⟨aInit, haInit, hinitial⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  let aMin := max a₀ (max b (max aDiag aInit))
  have haMin : aMin < 1 := max_lt ha₀.2 (max_lt hb.2 (max_lt haDiag.2 haInit.2))
  obtain ⟨δ', hδ', hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale haMin)
  let ε₀ := min δ δ'
  have hε₀ : 0 < ε₀ := lt_min hδ hδ'
  refine ⟨m, c, ε₀, hε₀, hℓ, hr, hm₁, hmA, hdepth, hc₀, hc₁, hrec, ?_⟩
  intro I ε a D D₁ K L
  let i (u : I) : I₁ := ⟨ε u, u.property.1, u.property.2.trans_le (min_le_left _ _)⟩
  have hlate (u : I) : a u ∈ Ico aMin 1 ∧ 4 ≤ K u := by
    have h : (1 - ε u ^ (1 / 8 : ℝ)) ∈ Ico aMin 1 ∧ 4 ≤ ε u ^ (-(1 / 32 : ℝ)) :=
      hstart ⟨u.property.1, u.property.2.trans_le (min_le_right _ _)⟩
    simpa only [a, K, radialCut, neg_div] using h
  have haStart (u : I) : a u ∈ Icc a₀ 1 :=
    ⟨(le_max_left _ _).trans (hlate u).1.1, (hlate u).1.2.le⟩
  have ha (u : I) : a u ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨ha₀.1.trans (haStart u).1, (haStart u).2⟩
  choose pp H T hist₀ hzero₀ hheat₀ _ hnonneg hq hR hseed₀ _ _
    using fun u : I => hhist (a u) (haStart u)
  refine ⟨fun u => e (i u), ?_⟩
  intro α J
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hs (i u)).2.1
  have hα (u : I) : 0 < α u := (herest (i u)).1
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (herest (i u)).2.1
  refine ⟨fun u => ⟨heod (i u), hefive (i u), henear (i u), hα u, hround u,
    hε₁ u, hdD (i u), hDD₁ (i u), hD₁J (i u), ⟨(ha u).1, (hlate u).1.2⟩, (hlate u).2⟩, ?_⟩
  let P (u : I) := Q (i u)
  let p (u : I) := pp u (i u)
  let H₀ (u : I) := H u (i u)
  let S (u : I) (s : ℕ) := (T u s).reindex (fun _ : Unit => i u)
  have hist (u : I) := (hist₀ u).reindex (fun _ : Unit => i u)
  have hzero (u : I) (s : ℕ) (hs : s ≤ r) : (S u s).slow () 0 = H₀ u :=
    hzero₀ u s hs (i u)
  have hheat (u : I) := hheat₀ u (i u)
  have hD (u : I) := (hg (i u)).1
  have hJ (u : I) := (hg (i u)).2.1
  have hD₁ (u : I) := (hg (i u)).2.2
  have hquarter (u : I) := hq u (i u)
  have hseed (u : I) (k : Fin (P u).count) := hR u (i u) k
  have hstage₀ (u : I) :=
    (congrArg (fun U => U.reindex (fun _ : Unit => i u)) (hseed₀ u)).trans
      (reindex_initial Q _ _ _ _ _)
  have hdiag (u : I) (j : I₁) (k : Fin (Q j).count) :=
    (hdiagOnSlab (a := a u)
      ((le_max_left aDiag aInit).trans ((le_max_right b _).trans
        ((le_max_right a₀ _).trans (hlate u).1.1)))
      ((Q j).envelope k) ((Q j).envelope_smooth k) ((Q j).envelope_range k)).1
  have hstepHeat (u : I) (s : ℕ) (hs : s ≤ r) :=
    (hist₀ u).first_heat_equation Q (fun j => (hg j).1)
      (fun j => by rw [hzero₀ u 0 (Nat.zero_le r) j]; exact (hheat₀ u j).2)
      (hdiag u) hs (i u)
  have hforcing (u : I) (k : Fin (P u).count) :
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0 := by
    have hstart' : a u ∈ Ico aInit 1 :=
      ⟨(le_max_right aDiag aInit).trans ((le_max_right b _).trans
        ((le_max_right a₀ _).trans (hlate u).1.1)), (hlate u).1.2⟩
    obtain ⟨q, hq⟩ := (hinitial (a u) hstart' ((P u).envelope k)
      ((P u).envelope_smooth k) ((P u).envelope_range k)
      (fun j => ⟨C j, hC j, henv (i u) k j⟩)).2
    have he : (p u k).qIn = q.qIn := by
      apply SlowProfile.ext
      intro z w
      rw [(p u k).qIn_apply, q.qIn_apply]
    rwa [(p u k).F0_eq, he, ← q.F0_eq]
  obtain ⟨T₁, T₂, _, hT₁, hT₂, _, hfirst⟩ :=
    exists_uniform_inward_first_heat_jets_of_packet_data hN₀ hΛ B C hC
  have hbheat := hfirst P (fun u => ⟨hnonneg u, (ha u).2⟩) hd hD hJ hD₁
    (fun u => henv (i u)) (fun u => hcorr (i u)) H₀ (fun u => (hheat u).1)
  have hfast₀ := exists_uniform_weighted_fast_jets_of_varying_seed
    P p H₀ (S₀ := fun u => S u 0) ha hnonneg hD₁ C (fun u => henv (i u)) hquarter
    (fun u => ⟨hseed u, hstage₀ u⟩)
    (fun n j b' s => by
      obtain ⟨E, hE, hh⟩ := hinc n j b' s
      exact ⟨E, hE, fun u k z => (hh (fun _ => a u)
        (fun _ => (le_max_left b _).trans ((le_max_right a₀ _).trans (hlate u).1.1))
        (pp u) (i u) k z).2⟩)
    (fun n j b => ⟨T₂ n b, hT₂ n b, fun u k z => hbheat.2.1 n j b u k z⟩)
  have hslow₀ (n b : ℕ) : ∃ E ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
          (fun t' => ((S u 0).slow () 0).value (t', x)) (Ici (a u)) t) y| ≤
          E * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b := by
    refine ⟨T₁ n b, hT₁ n b, fun u l w hw t ht y => ?_⟩
    rw [hzero u 0 (Nat.zero_le r)]
    have ht₀ := (hnonneg u).trans ht
    refine (hbheat.1 n b u l w hw t ht y).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (hT₁ n b)) (by positivity))
    split
    · exact le_rfl
    · exact one_le_pow₀ (hD₁ u)
  have hbounds := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ C (fun u => henv (i u)) (fun u k => tsupport ((P u).envelope k))
    hfast₀ hslow₀
  have hsharp := exists_uniform_first_jets_of_varying_starts hN₀ hΛ c ℓ
    P ha hnonneg hD hJ p H₀ S hist C hC (fun u => henv (i u)) hquarter
    (fun u => ⟨hseed u, hstage₀ u⟩)
    (fun n m => T₁ ((m + 1) + n) 0) (fun n m => hT₁ ((m + 1) + n) 0)
    (fun u n m w hw t ht y => by
      simpa only [Nat.add_one_ne_zero, ite_false, mul_one, pow_zero, div_one] using
        hbheat.1 ((m + 1) + n) 0 u (m + 1) w (Nat.add_le_add_left hw (m + 1)) t ht y)
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (e (i u) : ℝ) := Nat.cast_lt.mpr (hefive (i u))
    have hden : 0 < (e (i u) : ℝ) - 1 := by linarith only [hfive]
    exact (div_lt_iff₀ hden).2 (by linarith only [hfive])
  choose v hv ho hz hd₀ hf hvb using fun u : I =>
    exists_regular_radial_slope (hα u) ((hαhalf u).trans (by norm_num))
  let Gb (u : I) := inwardRadialPotential (α u) (L u) (v u)
  obtain ⟨W, hW, hword⟩ := exists_inward_selected_heatTrace_word_bound hN₁ hΛ B C hC
  refine ⟨P, p, H₀, S, v, hD, hnonneg, hquarter, hist,
    (fun u => ⟨hseed u, hstage₀ u⟩), hforcing, hzero, hheat, hstepHeat, hbounds, hsharp,
    ?_, (fun u => hlead (i u)), (fun u => ⟨hv u, ho u, hz u, hd₀ u, hf u⟩), ?_, ?_,
    ⟨C, fun u => henv (i u)⟩, (fun u t ht => (hvb u t ht).2.2.2.2.2), ?_⟩
  · intro j
    refine ⟨W j, hW j, fun u s hs w hw y => ?_⟩
    rw [hzero u s hs]
    exact hword (hε u) (hε₁ u) hd (hDD₁ (i u)) (hD₁J (i u)) (P u) (hD u)
      (henv (i u)) (hcorr (i u)) (H₀ u) (hheat u).1 j w hw y
  · intro u
    have hGb : ContDiffOn ℝ ∞ (Gb u) (Ici (a u)) :=
      (contDiffOn_inwardRadialPotential (hα u) (mul_pos (pow_pos (hε u) _) hℓ) (hv u)).mono
        (fun _ hs => (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).1.trans hs))
    exact (S u r).exists_contDiff_physicalPotential_phase_extension (P u) A r (ε u)
      (K u) hGb (fun k j hj =>
        ((hist u).bounds r le_rfl).rapid_sphere_fast (P u) (S u r) (hnonneg u) k hj)
  · obtain ⟨Cs, hCs, η, hη, hslow⟩ := exists_exteriorSlowModelRhsWithin_mixedJet_le
      hc₀ hrec hℓ hm₁ n accuracy hmA P hN₀ hΛ p S v ha
      (fun u => (hD₁ u).trans (hD₁J (i u))) hε hε₁ hα hαhalf hround hv
      (fun u t ht => by
        obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb u t ht
        exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩)
      (fun u t ht => (hvb u t ht).2.2.2.2.2) hist
      (fun u => hstepHeat u r le_rfl)
      (fun q b => by
        obtain ⟨E, hE, _, hh⟩ := hbounds q 0 b 0
        exact ⟨E, hE, hh r le_rfl⟩)
    exact ⟨Cs, hCs, min ε₀ η, lt_min hε₀ hη, min_le_left _ _,
      fun u hu => hslow u (hu.trans_le (min_le_right _ _))⟩
  · intro Dh hDh
    exact History.exists_norm_iteratedFDerivWithin_inward_cubic_residual_mean_le
      (d := fun _ => d) P hist ha hc₀ hrec hforcing hquarter hD hJ hD₁ H₀
      (fun u => ⟨hseed u, hstage₀ u⟩) (fun u => (hheat u).2)
      (fun u k => hdiag u (i u) k) C (fun u => henv (i u)) hfast₀ hslow₀
      hℓ (fun u => by
        change ε u ^ (-1 / 256 : ℝ) = ε u ^ (-(1 / 256 : ℝ))
        rw [neg_div]) (fun u => by
        change ε u ^ (-1 / 128 : ℝ) = ε u ^ (-(1 / 128 : ℝ))
        rw [neg_div]) (fun _ => rfl)
      hm₁ n Dh hDh hdepth hrCore rfl v hε hε₁ hα hαhalf hround hv
      (fun u t ht => by
        obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb u t ht
        exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩)
      (fun u t ht => (hvb u t ht).2.2.2.2.2)

end

end NLW
