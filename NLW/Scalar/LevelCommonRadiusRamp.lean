module

public import NLW.Scalar.LevelRampSymbolConstruction
public import NLW.Scalar.LevelTestBudget

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical ramp commutators at the common cutoff radius -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The time-ramp commutator on the unactivated test formed with the given low kernel. -/
@[expose] def physicalLevelKernelRampCommutator
    (A R : ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (V : ST → ℝ) (b : ℝ) (kernel : ST × Space → ℝ) (w : ST → ℝ) : ST → ℝ :=
  let q := w - physicalLevelKernelTest kernel w
  physicalLevelOperator B g V b (fun z ↦ levelRamp A R z.1 * q z) -
    fun z ↦ levelRamp A R z.1 * physicalLevelOperator B g V b q z

/-- The scheduled low kernel gives the physical midpoint ramp commutator at the same radius. -/
theorem physicalLevelKernelRampCommutator_levelPhysicalCutoffKernels
    (r A R : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (lo hi : ℕ → ℝ) (i : ℕ) (B : Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ) (w : ST → ℝ) :
    physicalLevelKernelRampCommutator A R B g V b (levelPhysicalCutoffKernels r H g lo hi i) w =
      physicalLevelRampCommutator r A R H g (lo i) (hi i) B V b w := rfl

private theorem exists_norm_levelScheduleMetric_direction_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : Fin 3 → Fin 3 → ST → ℝ},
      (∀ j k, ContDiff ℝ ∞ (g j k)) → ∀ {a : ℝ} {x e : Space} {D : ℝ}, 0 ≤ D →
      (∀ j k, |deriv (fun t : ℝ ↦ g j k (a, x + t • e)) 0| ≤ D) →
      ‖fderiv ℝ (levelScheduleMetric g a) x e‖ ≤ C * D := by
  let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  refine ⟨‖L‖, L.opNorm_nonneg, ?_⟩
  intro g hg a x e D hD hcoeff
  let B := levelScheduleMetric g a
  let z : ℝ → Space := fun t ↦ x + t • e
  let v := fun j k ↦ deriv (fun t ↦ g j k (a, z t)) 0
  have hv : ‖v‖ ≤ D := (pi_norm_le_iff_of_nonneg hD).2 fun j ↦
    (pi_norm_le_iff_of_nonneg hD).2 fun k ↦ hcoeff j k
  have hz : ContDiff ℝ ∞ z := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hjet : HasDerivAt (fun t ↦ fun j k ↦ g j k (a, z t)) v 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    apply hasDerivAt_pi.mpr
    intro k
    exact (((hg j k).comp (contDiff_const.prodMk hz)).differentiable (by simp) 0).hasDerivAt
  have hB : ContDiff ℝ ∞ B := by
    change ContDiff ℝ ∞ (L ∘ fun y ↦ fun j k ↦ g j k (a, y))
    exact L.contDiff.comp (contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦
      (hg j k).comp (contDiff_const.prodMk contDiff_id))
  have hline : HasDerivAt z e 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hz₀ : z 0 = x := (congrArg (fun y : Space ↦ x + y) (zero_smul ℝ e)).trans (add_zero x)
  have h₁ : HasDerivAt (B ∘ z) (L v) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hjet
  have h₂ : HasDerivAt (B ∘ z) (fderiv ℝ B x e) 0 :=
    ((hB.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline hz₀.symm
  change ‖fderiv ℝ B x e‖ ≤ ‖L‖ * D
  rw [← h₂.deriv, h₁.deriv]
  exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv L.opNorm_nonneg)

/-- At the prescribed common radius, each transition has an integrated squared
ramp bound for both neighboring weights. The coefficient is fixed before the
activation times and the ramp indicator localizes the squared density. -/
theorem exists_weighted_level_physical_ramp_bound
    (i : ℕ) {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {c Cb M Djet δ D Dβ r radius outerRadius : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K i) (hwid : 0 < width i)
    (hsep : 1 ≤ K i / (2 * Cb)) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hDjet : 1 ≤ Djet) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) (hr : 0 < r) (hmargin : radius + r < outerRadius) :
    ∃ Cstage : ℝ, 0 ≤ Cstage ∧
    ∀ {A t : ℕ → ℝ}, (∀ l, 1 ≤ A l) → (∀ l, 0 < t l) →
      (∀ l, A l + t l + 10 ≤ A (l + 1) - Real.sqrt (A (l + 1))) →
      ∀ (hstart : Tendsto (fun l ↦ A l - Real.sqrt (A l)) atTop atTop),
      ∀ {j : ℕ}, j = i ∨ j = i + 1 →
      ∀ {h γ a₀ b : ℝ} {T : Set ℝ} {x₀ : Space},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ → IsCompact T →
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ} {U : ST → ℂ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l) →
      (∀ a x y, x ∉ S → y ∉ S → ∀ k l, g k l (a, x) = g k l (a, y)) →
      (∀ k, ContDiff ℝ ∞ (B k)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let H := sourceScheduleScale h δ
      let R := Real.sqrt (A i)
      let N := delayedLevelCount A hstart
      let E := Icc (A i - R) (A i)
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let Wt := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) Cb (H a) (W a) (Wt a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) Cb (H a) (fun ξ ↦ U (a, ξ))
      let F := smoothLevel γ (δ / 32) A t j
      let P := physicalLevelKernelRampCommutator (A i) R B g V b
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width) i) w
      let G := fun z : ST ↦ Real.exp (-F z.1) • (P z : ℂ)
      (∀ a ∈ E, a₀ < a →
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ a ∈ E, a₀ < a →
        let metric := levelScheduleMetric g
        let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ metric s x) a
        (∀ x, ContDiff ℝ 2 (fun s ↦ metric s x)) ∧
        (∀ x ξ, levelMetricSq (metric a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧
        ContDiff ℝ ∞ jet ∧
        (∀ k ≤ 2 * (i + 1 + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet ^ k * Djet / Real.sqrt (H a) ^ k)) →
      (∀ᵐ a ∂volume.restrict (Ioi a₀), a ∈ E →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) Cb (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) Cb (H a) ξ • Wt a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 (volume.restrict (Ioi a₀)) → MemLp Y 2 (volume.restrict (Ioi a₀)) →
      tsupport P ⊆ T ×ˢ Metric.ball x₀ outerRadius ∧
      MemLp G 2 (sourceTailMeasure a₀) ∧
      lpNorm G 2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a, E.indicator (fun a ↦
          Cstage * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) *
            (X a ^ 2 + Y a ^ 2)) a ∂volume.restrict (Ioi a₀) := by
  have hCb₁ : 1 ≤ Cb := by linarith only [hCb, hM]
  have hKp := zero_lt_one.trans_le hK
  have ht := levelTransition_bounds hKp hwid
  have hlo := (half_pos hKp).le.trans ht.1.le
  have hhi := ht.2.1.trans ht.2.2.1
  obtain ⟨L, _, hmetric_direction⟩ := exists_norm_levelScheduleMetric_direction_le
  let D' := max Djet (L * D)
  have hDD' : Djet ≤ D' := le_max_left _ _
  obtain ⟨Mstage, hMstage, hsymbol⟩ := exists_level_ramp_symbol_data (δ := δ)
    hS hc hK hwid (by omega : 4 ≤ 2 * (i + 1 + 13)) hM hcM hCb (hDjet.trans hDD')
  obtain ⟨Cstage, hCstage, hestimate⟩ := weighted_level_midpoint_ramp_spacetime i hS
    (isCompact_levelScaledFrequencySet K width c i) hKp hCb₁ hsep hr hlo hhi hc hD hDβ hMstage
  obtain ⟨xExterior, hxExterior⟩ := (ne_univ_iff_exists_notMem S).mp hS.ne_univ
  refine ⟨Cstage, hCstage, ?_⟩
  intro A t hA htp hgap hstart j hj h γ a₀ b T x₀ hh hh₁ ha₀ hT
    g B V w U hg hell hext hB hV hw hwc hws H R N E J K' Δ W Wt X Y F P G
    hcoeff hmetric hweights hX hY
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hEll (a : ℝ) (x ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [levelScheduleMetric_sq]
    exact hell (a, x) ξ
  obtain ⟨_, hsupport⟩ := physicalLevelRampCommutator_test (A := A i) (R := R) (b := b)
    hr hT hHs hHp hg hc hell hlo hhi hB hV hw hwc hws
  refine ⟨hsupport.trans (Set.prod_mono_right (Metric.closedBall_subset_ball hmargin)), ?_⟩
  rw [integral_indicator measurableSet_Icc]
  refine hestimate hA htp hgap hstart hj hh hh₁ hδ ha₀ hT hg hell hB hV hw hwc hws
    hcoeff ?_ hweights hX hY
  intro a ha hlate
  have han : 0 ≤ a := ha₀.trans hlate.le
  have hsmall : H a ≤ 1 :=
    (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) han))).trans
      (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  obtain ⟨htime, hupp, hb, hjet⟩ := hmetric a ha hlate
  have hfirst (k : Fin 3) (x : Space) :
      ‖fderiv ℝ (levelScheduleMetric g a) x (levelRampSpatialDirection k)‖ ≤ D' :=
    (hmetric_direction hg hD (fun j l ↦ (hcoeff a ha hlate).2.2.2.1 k j l x)).trans
      (le_max_right _ _)
  have hjet' (k : ℕ) (hk : k ≤ 2 * (i + 1 + 13)) (x : Space) :
      ‖iteratedFDeriv ℝ k (fun x (l : Fin 3) ↦
        iteratedDeriv (l : ℕ) (fun s ↦ levelScheduleMetric g s x) a) x‖ ≤
        D' ^ k * D' / Real.sqrt (H a) ^ k :=
    (hjet k hk x).trans (div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hDjet) hDD' _) hDD'
        (zero_le_one.trans hDjet) (pow_nonneg (zero_le_one.trans (hDjet.trans hDD')) _))
      (pow_nonneg (Real.sqrt_nonneg _) _))
  obtain ⟨hp, hpd, hgrad⟩ := hsymbol g hg h a hh hsmall xExterior (fun a x hx ↦ hext a x xExterior hx hxExterior) htime
    (hEll a) hupp hb hjet' hfirst
  exact ⟨_, _, hp, hpd, hgrad⟩

private theorem lpNorm_two_sub_sq_of_pointwise_disjoint
    {μ : Measure ST} {f g : ST → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hzero : ∀ z, f z = 0 ∨ g z = 0) :
    lpNorm (f - g) 2 μ ^ 2 = lpNorm f 2 μ ^ 2 + lpNorm g 2 μ ^ 2 := by
  have hnorm {u : ST → ℂ} (hu : MemLp u 2 μ) :
      lpNorm u 2 μ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hu.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm (hf.sub hg), hnorm hf, hnorm hg, ← integral_add
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)]
  apply integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  rcases hzero z with hz | hz
  · simp [hz]
  · simp [hz]

/-- All ramp constants can be fixed together before the starts. The exact
cutoff-difference split uses the common kernels, and its ramp part is bounded
in squared norm by the integral of the delayed stage error. -/
theorem exists_physical_level_cutoffDifference_ramp_budget
    {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {c Cb M Djet δ D Dβ r radius outerRadius : ℝ}
    (hc : 0 < c) (hK : ∀ i, 1 ≤ K i) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 1 ≤ K i / (2 * Cb)) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hDjet : 1 ≤ Djet) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) (hr : 0 < r) (hmargin : radius + r < outerRadius) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
    ∀ {budget : ℕ → ℝ}, (∀ i, C i ≤ budget i) →
    ∀ {A t : ℕ → ℝ}, (∀ l, 1 ≤ A l) → (∀ l, 0 < t l) →
      (∀ l, A l + t l + 10 ≤ A (l + 1) - Real.sqrt (A (l + 1))) →
      ∀ (hstart : Tendsto (fun l ↦ A l - Real.sqrt (A l)) atTop atTop),
      ∀ {h γ a₀ b : ℝ} {T : Set ℝ} {x₀ : Space},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ → IsCompact T →
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ} {U : ST → ℂ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l) →
      (∀ a x y, x ∉ S → y ∉ S → ∀ k l, g k l (a, x) = g k l (a, y)) →
      (∀ k, ContDiff ℝ ∞ (B k)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let H := sourceScheduleScale h δ
      let R := fun i ↦ Real.sqrt (A i)
      let N := delayedLevelCount A hstart
      let E := fun i ↦ Icc (A i - R i) (A i)
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let Wt := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) Cb (H a) (W a) (Wt a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) Cb (H a) (fun ξ ↦ U (a, ξ))
      let μ := (volume : Measure ℝ).restrict (Ioi a₀)
      let ρ := fun a ↦ X a ^ 2 + Y a ^ 2
      let error := fun a ↦ delayedLevelError A budget h δ (N a) a * ρ a
      let lo := levelTransitionLo K width
      let hi := levelTransitionHi K width
      let kernels := levelPhysicalCutoffKernels r H g lo hi
      let P := physicalLevelOperator B g V b
      let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
      let ramp := fun i ↦ physicalLevelKernelRampCommutator (A i) (R i) B g V b (kernels i) w
      let gap := fun i (z : ST) ↦ levelRamp (A i) (R i) z.1 *
        (P (Q i w) z - Q i (P w) z)
      (∀ i, ∀ a ∈ E i, a₀ < a →
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ i, ∀ a ∈ E i, a₀ < a →
        let metric := levelScheduleMetric g
        let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ metric s x) a
        (∀ x, ContDiff ℝ 2 (fun s ↦ metric s x)) ∧
        (∀ x ξ, levelMetricSq (metric a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧
        ContDiff ℝ ∞ jet ∧
        (∀ k ≤ 2 * (i + 1 + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet ^ k * Djet / Real.sqrt (H a) ^ k)) →
      (∀ i, ∀ᵐ a ∂μ, a ∈ E i →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) Cb (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) Cb (H a) ξ • Wt a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 μ → MemLp Y 2 μ →
      (∀ i, tsupport (ramp i) ⊆ T ×ˢ Metric.ball x₀ outerRadius) ∧
      ∀ j : ℕ,
        let active := {a | max j 1 ≤ N a}
        let cutoff := physicalLevelCutoffDifference r H g lo hi A j
        let rampPart := (if j = 0 then 0 else ramp (j - 1)) - ramp j
        let gapPart := (if j = 0 then 0 else gap (j - 1)) - gap j
        let G := fun z : ST ↦ Real.exp (-smoothLevel γ (δ / 32) A t j z.1) •
          (rampPart z : ℂ)
        IntegrableOn error active μ →
        P (cutoff w) - cutoff (P w) = rampPart + gapPart ∧
          MemLp G 2 (sourceTailMeasure a₀) ∧
          lpNorm G 2 (sourceTailMeasure a₀) ^ 2 ≤ ∫ a in active, error a ∂μ := by
  choose C hC hestimate using fun i ↦ exists_weighted_level_physical_ramp_bound i hS
    hc (hK i) (hwid i) (hsep i) hM hcM hCb hDjet hδ hD hDβ hr hmargin
  refine ⟨C, hC, ?_⟩
  intro budget hbudget A t hA ht hgap hstart h γ a₀ b T x₀ hh hh₁ ha₀ hT
    g B V w U hg hell hext hB hV hw hwc hws H R N E J K' Δ W Wt X Y μ ρ error lo hi
    kernels P Q ramp gap hcoeff hmetric hweights hX hY
  have hramp (i j : ℕ) (hj : j = i ∨ j = i + 1) :=
    hestimate i hA ht hgap hstart hj hh hh₁ ha₀ hT hg hell hext hB hV hw hwc hws
      (hcoeff i) (hmetric i) (hweights i) hX hY
  refine ⟨fun i ↦ (hramp i i (Or.inl rfl)).1, ?_⟩
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (zero_lt_one.trans_le (hK i))).le.trans
      (levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i := by
    obtain ⟨_, h₁, h₂, _⟩ := levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)
    exact h₁.trans h₂
  have hScale : ∀ᵐ a ∂μ, H a ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi a₀) measurableSet_Ioi]
      with a ha
    have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha'))).trans
      (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  have hbudget₀ (i : ℕ) : 0 ≤ budget i := (hC i).trans (hbudget i)
  have herr₀ (a : ℝ) : 0 ≤ error a := by
    have h₁ := mul_nonneg (hbudget₀ (N a - 1))
      (Real.rpow_nonneg (hHp a).le (1 / 4 : ℝ))
    have h₂ := div_nonneg (mul_nonneg (hbudget₀ (N a - 1))
      (Real.sqrt_nonneg (levelDelayLog h δ a))) (sq_nonneg (Real.sqrt (A (N a - 1))))
    unfold error delayedLevelError
    split_ifs
    · exact mul_nonneg (add_nonneg h₁ h₂) (by positivity : 0 ≤ X a ^ 2 + Y a ^ 2)
    · exact mul_nonneg (add_nonneg h₁ le_rfl) (by positivity : 0 ≤ X a ^ 2 + Y a ^ 2)
  intro j active cutoff rampPart gapPart G herror
  have hsplit : P (cutoff w) - cutoff (P w) =
      (if j = 0 then 0 else ramp (j - 1) + gap (j - 1)) - (ramp j + gap j) :=
    physical_level_cutoffDifference_commutator_split hr hT hHs hHp hg hc hell hB hV
      hw hwc hws hlo hhi j
  refine ⟨hsplit.trans ?_, ?_⟩
  · funext z
    by_cases hj : j = 0
    · simp only [hj, ite_true, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, rampPart, gapPart]
      ring
    · simp only [hj, ite_false, Pi.sub_apply, Pi.add_apply, rampPart, gapPart]
      ring
  let F := smoothLevel γ (δ / 32) A t j
  let weighted := fun i (z : ST) ↦ Real.exp (-F z.1) • (ramp i z : ℂ)
  let ν := sourceTailMeasure a₀
  have hindicator (i : ℕ) : Integrable ((E i).indicator error) (μ.restrict active) :=
    Integrable.indicator herror measurableSet_Icc
  have hbound (i : ℕ) (hj : j = i ∨ j = i + 1) :
      MemLp (weighted i) 2 ν ∧ lpNorm (weighted i) 2 ν ^ 2 ≤
        ∫ a in active, (E i).indicator error a ∂μ := by
    obtain ⟨_, hm, hn⟩ := hramp i j hj
    refine ⟨hm, ?_⟩
    rw [integral_indicator measurableSet_Icc] at hn
    refine hn.trans ?_
    have hρ (a : ℝ) : 0 ≤ (E i).indicator ρ a := by
      by_cases ha : a ∈ E i
      · rw [indicator_of_mem ha]
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · rw [indicator_of_notMem ha]
    have hmul (a : ℝ) : (E i).indicator error a =
        delayedLevelError A budget h δ (N a) a * (E i).indicator ρ a :=
      indicator_mul_right _ _ _
    have hcut_integrable : IntegrableOn
        (fun a ↦ delayedLevelError A budget h δ (N a) a * (E i).indicator ρ a) active μ :=
      (hindicator i).congr (Eventually.of_forall hmul)
    have hb := level_test_ramp_integral_le_of_budget (μ := μ) (ρ := (E i).indicator ρ)
      hh (hC i) (hbudget i) (zero_lt_one.trans_le (hA i)) ht hgap hstart hj hbudget₀ hScale
      (Eventually.of_forall hρ) hcut_integrable
    refine le_trans ?_ (hb.trans_eq (integral_congr_ae
      (Eventually.of_forall fun a ↦ (hmul a).symm)))
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro a ha
    change C i * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) * ρ a =
      C i * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) * (E i).indicator ρ a
    rw [indicator_of_mem (show a ∈ E i from ha)]
  obtain ⟨hright, hrightN⟩ := hbound j (Or.inl rfl)
  by_cases hj : j = 0
  · have heq : G = -weighted j := by
      funext z
      simp only [G, rampPart, hj, ite_true, zero_sub, Pi.neg_apply, Complex.ofReal_neg,
        smul_neg, weighted, F]
    rw [heq, lpNorm_neg]
    refine ⟨hright.neg, hrightN.trans ?_⟩
    apply integral_mono (hindicator j) herror
    intro a
    by_cases ha : a ∈ E j
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha]
      exact herr₀ a
  · have hjs : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
    obtain ⟨hleft, hleftN⟩ := hbound (j - 1) (Or.inr hjs.symm)
    have heq : G = weighted (j - 1) - weighted j := by
      funext z
      simp only [G, rampPart, hj, ite_false, Pi.sub_apply, Complex.ofReal_sub,
        smul_sub, weighted, F]
    have hdisj : Disjoint (E (j - 1)) (E j) := by
      have hsep' := hgap (j - 1)
      rw [hjs] at hsep'
      have hlt : A (j - 1) < A j - R j := by
        dsimp only [R]
        linarith only [hsep', ht (j - 1)]
      exact Set.disjoint_left.mpr fun _ ha hb ↦ (hlt.trans_le hb.1).not_ge ha.2
    have hz (i : ℕ) (z : ST) (hz' : z.1 ∉ E i) : weighted i z = 0 := by
      have hz'' : z.1 ≤ A i - R i ∨ A i ≤ z.1 := by
        rcases not_and_or.mp hz' with hl | hh
        · exact Or.inl (lt_of_not_ge hl).le
        · exact Or.inr (lt_of_not_ge hh).le
      have hzero := physicalLevelRampCommutator_eq_zero_of_outside (r := r) (b := b)
        (V := V) hHs hHp hg hc hell (hlo i) (hhi i) hB hw hwc
        (Real.sqrt_pos.2 (zero_lt_one.trans_le (hA i))) hz'' z.2
      change Real.exp (-F z.1) • (ramp i z : ℂ) = 0
      have hzero' : ramp i z = 0 := hzero
      rw [hzero', Complex.ofReal_zero, smul_zero]
    have hzero (z : ST) : weighted (j - 1) z = 0 ∨ weighted j z = 0 := by
      by_cases ha : z.1 ∈ E (j - 1)
      · exact Or.inr (hz j z (fun hb ↦ Set.disjoint_left.mp hdisj ha hb))
      · exact Or.inl (hz (j - 1) z ha)
    rw [heq, lpNorm_two_sub_sq_of_pointwise_disjoint hleft hright hzero]
    refine ⟨hleft.sub hright, (add_le_add hleftN hrightN).trans ?_⟩
    rw [← integral_add (hindicator (j - 1)) (hindicator j)]
    apply integral_mono ((hindicator (j - 1)).add (hindicator j)) herror
    intro a
    change (E (j - 1)).indicator error a + (E j).indicator error a ≤ error a
    by_cases ha : a ∈ E (j - 1)
    · rw [indicator_of_mem ha, indicator_of_notMem (fun hb ↦ Set.disjoint_left.mp hdisj ha hb),
        add_zero]
    · rw [indicator_of_notMem ha, zero_add]
      by_cases hb : a ∈ E j
      · rw [indicator_of_mem hb]
      · rw [indicator_of_notMem hb]
        exact herr₀ a

end NLW
