module

public import NLW.Angular.BackgroundProfile
public import NLW.Angular.HeatIntrinsic
public import NLW.Angular.ResonantDefect
public import NLW.Angular.RoundDefect

import NLW.Angular.FrameBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The joint inward residual on a packet core -/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

noncomputable section

/-- The joint Fourier mode of the cutoff pullback of a complex ambient potential. -/
@[expose] def inwardChartBackground {a J B C : ℝ} (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (G : ℝ × Space → ℂ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))) : SlowProfile a :=
  zeroMode (inwardChartSlowPotential p J hB hBC G)
    (contDiffOn_inwardChartSlowPotential p hB hBC hCJ hG)

/-- Complexifying a real ambient potential recovers the real background profile. -/
theorem inwardChartBackground_ofReal {a J B C : ℝ} (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (G : ℝ × Space → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))) :
    inwardChartBackground p hB hBC hCJ (fun z ↦ (G z : ℂ))
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hG) =
      inwardBackgroundProfile p hB hBC hCJ G hG :=
  (inwardBackgroundProfile_eq_zeroMode p hB hBC hCJ hG).symm

private theorem isOpen_frameChartPlanarBall (B : ℝ) :
    IsOpen {w : ℝ × ℝ | frameChartPlanarNorm w < B} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hplane : Continuous (fun w : ℝ × ℝ ↦ (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2))) :=
    e.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  exact isOpen_lt hplane.norm continuous_const

private theorem inwardChartHeatOperator_congr_on_planar_open {a : ℝ}
    {f g : ProfilePoint → ℂ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (heq : EqOn f g (Ici a ×ˢ O)) (z : profileDomain a) (hz : z.val.2 ∈ O) :
    inwardChartHeatOperator f z = inwardChartHeatOperator g z := by
  have htime : derivWithin (fun t ↦ f (t, z.val.2)) (Ici a) z.val.1 =
      derivWithin (fun t ↦ g (t, z.val.2)) (Ici a) z.val.1 :=
    derivWithin_congr (fun t ht ↦ heq ⟨ht, hz⟩) (heq ⟨z.property.1, hz⟩)
  have hnear (w : ProfilePoint) (hw : w ∈ Ici a ×ˢ O) :
      Ici a ×ˢ O ∈ 𝓝[profileDomain a] w := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hO.preimage continuous_snd).mem_nhds hw.2)] with v hv hvO
    exact ⟨hv.1, hvO⟩
  have hfirst (v : ProfilePoint) :
      (fun w ↦ fderivWithin ℝ f (profileDomain a) w v) =ᶠ[𝓝[profileDomain a] z.val]
        (fun w ↦ fderivWithin ℝ g (profileDomain a) w v) := by
    filter_upwards [hnear z.val ⟨z.property.1, hz⟩] with w hw
    have hfg : f =ᶠ[𝓝[profileDomain a] w] g := eventually_of_mem (hnear w hw) heq
    rw [hfg.fderivWithin_eq_of_mem ⟨hw.1, mem_univ _⟩]
  unfold inwardChartHeatOperator
  rw [htime, (hfirst (0, 1, 0)).fderivWithin_eq_of_mem z.property,
    (hfirst (0, 0, 1)).fderivWithin_eq_of_mem z.property]

/-- On the open inner disk the cutoff and the representative have the same
flat heat operator as the uncut pullback, including at the base time. -/
theorem inwardChartHeatOperator_background_on_core {a J B C : ℝ} (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (G : ℝ × Space → ℂ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (z : profileDomain a) (hz : frameChartPlanarNorm z.val.2 < B) :
    inwardChartHeatOperator (fun w ↦ (inwardChartBackground p hB hBC hCJ G hG).representative w 0) z =
      inwardChartHeatOperator (fun w ↦ G (w.1, J⁻¹ • frameChart p J w.2)) z := by
  refine inwardChartHeatOperator_congr_on_planar_open (isOpen_frameChartPlanarBall B)
    (fun w hw ↦ ?_) z hz
  rw [(inwardChartBackground p hB hBC hCJ G hG).representative_apply
      ⟨w, hw.1, mem_univ _⟩ 0, inwardChartBackground, zeroMode_apply, inwardChartSlowPotential]
  have hbump : inwardPlanarBump hB hBC !₂[w.2.1, w.2.2] = 1 :=
    (inwardPlanarBump hB hBC).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right]
          exact (show frameChartPlanarNorm w.2 < B from hw.2).le)
  simp only [hbump, latticeDelta, ite_true, Complex.ofReal_one, one_mul, mul_one]

private theorem frameProjection_planarNorm_le_chord {J : ℝ} {p y : UnitSphere}
    (hJ : 0 < J) (hy : J * dist y p < J) :
    frameChartPlanarNorm (frameProjection p (J • (y : Space))) ≤ J * dist y p := by
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have h := frameChart_planarNorm_le_chord p J (frameProjection p (J • (y : Space)))
  rw [frameChart_frameProjection hhem, ← dist_eq_norm] at h
  exact h.trans_eq (dist_sphereDilation hJ y p)

/-- The joint residual of the actual axial, resonant, and principal updates
is twice the joint heat source minus twice the cutoff chart heat operator.
The value is independent of the inserted transport velocity. -/
theorem inward_joint_residual_after_update {a : ℝ} {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0)
    (U : SlowProfile a) (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
    let F' := inwardResonantSuccessor P d Λ hP hd ℓ i Fa H Gb U
    profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb z 0 =
      2 * (inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z -
        inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z) := by
  intro D Gb Fa F'
  have hearly (j : ℕ) (hj : j < i - 1) : F' j = F j := by
    change inwardResonantSuccessor P d Λ hP hd ℓ i Fa H Gb U j = F j
    rw [inwardResonantSuccessor_of_ne hP hd ℓ Fa H Gb U (by omega) hj.ne]
    exact Function.update_of_ne hj.ne _ _
  rw [inward_residual_joint_eq_heat_defect P d Λ ℓ hc hrec F' H hi
    (fun j hj w ↦ hearly j hj ▸ hF j hj w) z,
    inward_joint_heat_source_eq_of_earlier_potentials P d Λ Gb hearly (fun _ _ ↦ rfl) z]

/-- A uniform ambient jet bound on the doubled round correction in the
closed half-radius disk. The ambient function is on the unit-scale space,
so each chart derivative also gains a factor of the inverse sphere radius. -/
theorem exists_norm_two_smul_roundHeatDefect_frameChart_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (p : UnitSphere) {J : ℝ}, 0 < J → ∀ w : ℝ × ℝ, frameChartPlanarNorm w ≤ J / 2 →
        ∀ {g : Space → ℂ}, ContDiff ℝ ∞ g → ∀ {M : ℝ},
          (∀ j ≤ 2, ‖iteratedFDeriv ℝ j g (J⁻¹ • frameChart p J w)‖ ≤ M) →
          ‖(2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ))
            (fun q ↦ g (J⁻¹ • frameChart p J q)) w‖ ≤ K * M / J ^ 2 := by
  obtain ⟨K₁, hK₁, hj₁⟩ := exists_norm_iteratedFDeriv_comp_frameChart_le_scaled (F := ℂ) 1
  obtain ⟨K₂, hK₂, hj₂⟩ := exists_norm_iteratedFDeriv_comp_frameChart_le_scaled (F := ℂ) 2
  refine ⟨(K₂ + 2 * K₁) / 2, by positivity, ?_⟩
  intro p J hJ w hw g hg M hMbound
  have hM := (norm_nonneg _).trans (hMbound 0 (by decide))
  let f : Space → ℂ := fun x ↦ g (J⁻¹ • x)
  let V : ℝ × ℝ → ℂ := f ∘ frameChart p J
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.const_smul _)
  have hjet (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j f (frameChart p J w)‖ ≤ M * (J⁻¹) ^ j := by
    dsimp only [f]
    rw [iteratedFDeriv_comp_const_smul _ (hg.of_le (by simp)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hJ.le) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMbound j hj) (pow_nonneg (inv_nonneg.mpr hJ.le) _)
  have h₁ : ‖fderiv ℝ V w‖ ≤ K₁ * M * J⁻¹ := by
    simpa only [V, norm_iteratedFDeriv_one, pow_one] using
      hj₁ p hJ le_rfl w hw (hf.of_le (by simp)) (fun j hj ↦ hjet j (hj.trans (by decide)))
  have h₂ : ‖iteratedFDeriv ℝ 2 V w‖ ≤ K₂ * M * (J⁻¹) ^ 2 :=
    hj₂ p hJ le_rfl w hw (hf.of_le (by simp)) hjet
  have hwJ : ‖w‖ ≤ J := by
    rw [Prod.norm_def]
    exact (max_le
      (PiLp.norm_apply_le (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 0)
      (PiLp.norm_apply_le (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 1)).trans
      (hw.trans (by linarith only [hJ]))
  have hs : J⁻¹ * ‖w‖ ≤ 1 := by
    simpa only [inv_mul_cancel₀ hJ.ne'] using mul_le_mul_of_nonneg_left hwJ (inv_nonneg.mpr hJ.le)
  have hgterm : ‖fderiv ℝ V w‖ * ‖w‖ ≤ K₁ * M := by
    calc
      _ ≤ (K₁ * M * J⁻¹) * ‖w‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      _ = (K₁ * M) * (J⁻¹ * ‖w‖) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hK₁ hM) hs
  have hhterm : ‖iteratedFDeriv ℝ 2 V w‖ * ‖w‖ ^ 2 ≤ K₂ * M := by
    calc
      _ ≤ (K₂ * M * (J⁻¹) ^ 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      _ = (K₂ * M) * (J⁻¹ * ‖w‖) ^ 2 := by ring
      _ ≤ _ := by
        have hsq := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hJ.le) (norm_nonneg w)) hs 2
        exact mul_le_of_le_one_right (mul_nonneg hK₂ hM) (by simpa only [one_pow] using hsq)
  change ‖(2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ)) V w‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    roundHeatDefect, ContinuousLinearMap.id_apply,
    show 1 / (4 * J ^ 2) = (1 / 4 : ℝ) * (J ^ 2)⁻¹ by
      rw [div_mul_eq_div_div, div_eq_mul_inv (1 / 4 : ℝ)], ← smul_smul]
  calc
    _ ≤ 2 * ((1 / 4) * (J ^ 2)⁻¹ *
          (‖iteratedFDeriv ℝ 2 V w‖ * ‖w‖ ^ 2 + 2 * (‖fderiv ℝ V w‖ * ‖w‖))) :=
      mul_le_mul_of_nonneg_left (norm_frame_chart_heat_correction_le J V w) (by norm_num)
    _ ≤ 2 * ((1 / 4) * (J ^ 2)⁻¹ * (K₂ * M + 2 * (K₁ * M))) := by
      gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The doubled correction at a projected point is controlled by the
ambient spatial jets at that sphere point. The bound is uniform in the
center and the radius whenever the physical chord is within half the radius. -/
theorem exists_norm_two_smul_roundHeatDefect_at_projection_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (p y : UnitSphere) {J : ℝ}, 0 < J → dist y p ≤ 1 / 2 →
        ∀ {g : Space → ℂ}, ContDiff ℝ ∞ g → ∀ {M : ℝ},
          (∀ j ≤ 2, ‖iteratedFDeriv ℝ j g (y : Space)‖ ≤ M) →
          ‖(2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ))
            (fun q ↦ g (J⁻¹ • frameChart p J q)) (frameProjection p (J • (y : Space)))‖
              ≤ K * M / J ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_two_smul_roundHeatDefect_frameChart_le
  refine ⟨K, hK, ?_⟩
  intro p y J hJ hy g hg M hM
  have hhalf : J * dist y p ≤ J / 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hy hJ.le
  have hshort : J * dist y p < J := hhalf.trans_lt (div_lt_self hJ (by norm_num))
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have hframe : J⁻¹ • frameChart p J (frameProjection p (J • (y : Space))) = (y : Space) := by
    rw [frameChart_frameProjection hhem, inv_smul_smul₀ hJ.ne']
  apply hbound p hJ _ ((frameProjection_planarNorm_le_chord hJ hshort).trans hhalf) hg
  rwa [hframe]

/-- At any point of the projection disk, the doubled correction is bounded
by the ambient spatial jet through order two at the lifted point, with
the local derivatives of the normalized frame lift in the constant. -/
theorem norm_two_smul_roundHeatDefect_frameChart_le {J M : ℝ} (p : UnitSphere) {w : ℝ × ℝ}
    (hw : w ∈ frameChartDisk J) {g : Space → ℂ} (hg : ContDiff ℝ ∞ g) :
    let L := fun q ↦ J⁻¹ • frameChart p J q
    let A := 1 + ‖iteratedFDeriv ℝ 1 L w‖ + ‖iteratedFDeriv ℝ 2 L w‖
    (∀ j ≤ 2, ‖iteratedFDeriv ℝ j g (L w)‖ ≤ M) →
      ‖(2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (g ∘ L) w‖ ≤
        M * (A ^ 2 * ‖w‖ ^ 2 + A * ‖w‖) / J ^ 2 := by
  intro L A hM
  have hA : 1 ≤ A := by
    dsimp only [A]
    linarith only [norm_nonneg (iteratedFDeriv ℝ 1 L w), norm_nonneg (iteratedFDeriv ℝ 2 L w)]
  have hL : ContDiffOn ℝ ∞ L (frameChartDisk J) :=
    (contDiffOn_frameChart p J).const_smul _
  have hO : IsOpen (frameChartDisk J) := isOpen_frameChartPlanarBall J
  have hbound (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (g ∘ L) w‖ ≤ (n.factorial : ℝ) * M * A ^ n := by
    rw [← iteratedFDerivWithin_of_isOpen n hO hw]
    refine norm_iteratedFDerivWithin_comp_le hg.contDiffOn hL (by simp)
      uniqueDiffOn_univ hO.uniqueDiffOn (mapsTo_univ _ _) hw ?_ ?_
    · intro j hj
      simpa only [iteratedFDerivWithin_univ] using hM j (hj.trans hn)
    · intro j hj hjn
      rw [iteratedFDerivWithin_of_isOpen j hO hw]
      have hj₂ : j ≤ 2 := hjn.trans hn
      have hnorm : ‖iteratedFDeriv ℝ j L w‖ ≤ A := by
        have hcases : j = 1 ∨ j = 2 := by omega
        rcases hcases with rfl | rfl <;> dsimp only [A] <;>
          linarith only [norm_nonneg (iteratedFDeriv ℝ 1 L w), norm_nonneg (iteratedFDeriv ℝ 2 L w)]
      exact hnorm.trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hj)
  have h₁ : ‖fderiv ℝ (g ∘ L) w‖ ≤ M * A := by
    simpa only [norm_iteratedFDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      using hbound 1 (by decide)
  have h₂ : ‖iteratedFDeriv ℝ 2 (g ∘ L) w‖ ≤ 2 * M * A ^ 2 := by
    simpa only [show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat] using hbound 2 le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    roundHeatDefect, ContinuousLinearMap.id_apply,
    show 1 / (4 * J ^ 2) = (1 / 4 : ℝ) * (J ^ 2)⁻¹ by
      rw [div_mul_eq_div_div, div_eq_mul_inv (1 / 4 : ℝ)], ← smul_smul]
  calc
    _ ≤ 2 * ((1 / 4) * (J ^ 2)⁻¹ *
          (‖iteratedFDeriv ℝ 2 (g ∘ L) w‖ * ‖w‖ ^ 2 + 2 * (‖fderiv ℝ (g ∘ L) w‖ * ‖w‖))) :=
      mul_le_mul_of_nonneg_left (norm_frame_chart_heat_correction_le J (g ∘ L) w) (by norm_num)
    _ ≤ 2 * ((1 / 4) * (J ^ 2)⁻¹ * (2 * M * A ^ 2 * ‖w‖ ^ 2 + 2 * (M * A * ‖w‖))) := by
      gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The pointwise bound uses the spatial ambient jet at the spherical
point itself throughout the physical chord region strictly inside the radius. -/
theorem norm_two_smul_roundHeatDefect_at_projection_le {J M : ℝ} (p y : UnitSphere)
    (hJ : 0 < J) (hy : J * dist y p < J) {g : Space → ℂ} (hg : ContDiff ℝ ∞ g)
    (hM : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g (y : Space)‖ ≤ M) :
    let w := frameProjection p (J • (y : Space))
    let L := fun q ↦ J⁻¹ • frameChart p J q
    let A := 1 + ‖iteratedFDeriv ℝ 1 L w‖ + ‖iteratedFDeriv ℝ 2 L w‖
    ‖(2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (g ∘ L) w‖ ≤
      M * (A ^ 2 * ‖w‖ ^ 2 + A * ‖w‖) / J ^ 2 := by
  intro w L A
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ]
  have hw : w ∈ frameChartDisk J := frameProjection_mem_disk hhem
  apply norm_two_smul_roundHeatDefect_frameChart_le p hw hg
  change ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g (L w)‖ ≤ M
  have hframe : L w = (y : Space) := by
    change J⁻¹ • frameChart p J w = _
    rw [frameChart_frameProjection hhem, inv_smul_smul₀ hJ.ne']
  rwa [hframe]

/-- For the actual spherical heat inverse, installing its cutoff at order
i - 2 and performing the inward update leaves twice the round correction
with a plus sign in the joint residual at each projected packet core point. -/
theorem inward_packet_heat_joint_residual {ι : Type*} [Fintype ι] {a J b s r R B C : ℝ}
    {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hsb : s ≤ b)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (hrB : J * r < B) (hsep : Pairwise fun k l ↦ r + R ≤ dist (p k) (p l))
    {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ k j, j < i - 1 → ∀ z : profileDomain a, F k j z 0 = 0)
    (hre : HasScaledSphereSourceDecay J a s (fun t x ↦
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t x).re))
    (him : HasScaledSphereSourceDecay J a s (fun t x ↦
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t x).im)) :
    let Gsphere := complexAngularHeatInverse J b a
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i)
    ∃ (G : ℝ × Space → ℂ) (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))),
      (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = Gsphere t y) ∧
      ∀ (t : Ici a) (k : ι) (y : UnitSphere), dist y (p k) ≤ r → ∀ U : SlowProfile a,
        let w := frameProjection (p k) (J • (y : Space))
        let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
        let D := inwardProfileOperators a P d Λ
        let Gb := radialPotentialCoeff a c ℓ
        let H₀ := fun j ↦ inwardChartBackground (p k) hB hBC hCJ (H j) (hH j)
        let H' := Function.update H₀ (i - 2) (inwardChartBackground (p k) hB hBC hCJ G hG)
        let Fa := inwardAxialPotentialUpdate P d Λ i (F k) H' Gb
        let F' := inwardResonantSuccessor P d Λ hP hd ℓ i Fa H' Gb U
        let V := fun q ↦ G (t, J⁻¹ • frameChart (p k) J q)
        profileResidualCoeff D (kappa a) (ell a ℓ) i F' H' Gb z 0 =
          (2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ)) V w := by
  obtain ⟨_, G, hG, htrace, hcore⟩ :=
    inward_packet_heat_solution_intrinsic P d Λ c ℓ H hH F p hJ ha hb hs hsb
      hr hrR hB hBC hCJ hrB.le hsep i hre him
  refine ⟨G, hG, htrace, ?_⟩
  intro t k y hy U w z D Gb H₀ H' Fa F' V
  have hyB : J * dist y (p k) < B := (mul_le_mul_of_nonneg_left hy hJ.le).trans_lt hrB
  have hwB : frameChartPlanarNorm w < B :=
    (frameProjection_planarNorm_le_chord hJ (hyB.trans (hBC.trans hCJ))).trans_lt hyB
  have hc' := (hcore t k y hy).2
  have hsource := inward_joint_heat_source_eq_of_earlier_potentials P d Λ
    (F := F k) (F' := F k) (H := H') (H' := H₀) Gb (fun _ _ ↦ rfl)
    (fun j hj ↦ Function.update_of_ne hj.ne _ _) z
  have hcurrent : H' (i - 2) = inwardChartBackground (p k) hB hBC hCJ G hG :=
    Function.update_self _ _ _
  change profileResidualCoeff D (kappa a) (ell a ℓ) i
    (inwardResonantSuccessor P d Λ hP hd ℓ i (inwardAxialPotentialUpdate P d Λ i (F k) H' Gb)
      H' Gb U) H' Gb z 0 = _
  rw [inward_joint_residual_after_update hP hd ℓ hc hrec (F k) H' hi (hF k) U z,
    hsource, hcurrent, inwardChartHeatOperator_background_on_core _ _ _ _ _ _ z hwB]
  change inwardChartHeatOperator (fun x ↦ G (x.1, J⁻¹ • frameChart (p k) J x.2)) z =
    inwardJointHeatSource i (profileVelocity D (F k) H₀ Gb) (profileVelocity D 0 0 Gb) z -
      (1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
        (iteratedFDeriv ℝ 2 V w ![w, w] + (2 : ℝ) • fderiv ℝ V w w)) at hc'
  rw [hc', sub_sub_cancel, roundHeatDefect, ContinuousLinearMap.id_apply, smul_smul]
  rw [show (1 / 4 : ℝ) * (J ^ 2)⁻¹ = 1 / (4 * J ^ 2) by
    rw [div_mul_eq_div_div, div_eq_mul_inv (1 / 4 : ℝ)]]
  simp only [Complex.real_smul, Complex.ofReal_ofNat]

end

end NLW
