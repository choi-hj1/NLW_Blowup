module

public import NLW.Radial.PrincipalSmallDescent
public import NLW.Radial.PrincipalSmallUnit
public import NLW.Radial.PrincipalSmallCayley
public import NLW.Radial.JoinedLinearDefsAverage

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The averages of the joined operator on smooth functions

Appendix B.1. An average on `L²` over measure-preserving maps is given almost everywhere by the
integral of the values. Hence the average `Π_τ` of the joined operator on smooth periodic functions
which vanish for large `|x|` is the product of the averages on `L²` for which the pairings are
estimated.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

section General

variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X] {ν : Measure K} [SFinite ν]
  {μ : Measure X} [SFinite μ]

/-- The integral of a family in `L²` is given by the integrals of the values. -/
theorem small_integral_toLp {V : K → Lp ℝ 2 μ} (hV : Integrable V ν) {F : K → X → ℝ}
    (hF : Measurable (Function.uncurry F)) (h : ∀ k, V k =ᵐ[μ] F k)
    (hG : MemLp (fun x => ∫ k, F k x ∂ν) 2 μ) : ∫ k, V k ∂ν = hG.toLp _ := by
  refine ext_inner_left ℝ fun w => ?_
  have hw : Measurable w := (Lp.stronglyMeasurable w).measurable
  have hinner (k : K) : ⟪w, V k⟫_ℝ = ∫ x, F k x * w x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h k] with x hx
    rw [hx]
    rfl
  have hint : Integrable (Function.uncurry fun k x => F k x * w x) (ν.prod μ) := by
    have hm : Measurable (Function.uncurry fun k x => F k x * w x) :=
      hF.mul (hw.comp measurable_snd)
    have hLp (k : K) : MemLp (F k) 2 μ := (memLp_congr_ae (h k)).1 (Lp.memLp (V k))
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun k => (hLp k).integrable_mul (Lp.memLp w), ?_⟩
    refine Integrable.mono' (hV.norm.mul_const ‖w‖)
      (hm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    have hn : ‖(hLp k).norm.toLp _‖ = ‖V k‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (hLp k).aestronglyMeasurable, ← eLpNorm_congr_ae (h k),
        Lp.norm_def]
    have hn' : ‖(Lp.memLp w).norm.toLp _‖ = ‖w‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp w).aestronglyMeasurable, Lp.norm_def]
    have h₁ := abs_real_inner_le_norm ((hLp k).norm.toLp _) ((Lp.memLp w).norm.toLp _)
    rw [hn, hn', L2.inner_def] at h₁
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq (congrArg _ (integral_congr_ae ?_))) h₁
    filter_upwards [(hLp k).norm.coeFn_toLp, (Lp.memLp w).norm.coeFn_toLp] with x h₂ h₃
    rw [h₂, h₃]
    simp [Function.uncurry, mul_comm]
  have h₁ : ⟪w, ∫ k, V k ∂ν⟫_ℝ = ∫ k, ⟪w, V k⟫_ℝ ∂ν :=
    ((innerSL ℝ w).integral_comp_comm hV).symm
  rw [h₁, L2.inner_def]
  simp only [hinner]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx, integral_mul_const]
  rfl

end General

section Flow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [SecondCountableTopology X]
  [SFinite μ]

/-- The average along a flow of a continuous function is given by the integral of its values. -/
theorem SmallPointFlow.average_toLp (φ : SmallPointFlow X μ) (k : AcousticAverageProfile) (τ : ℝ)
    {f g : X → ℝ} (hc : Continuous f) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ x, g x = ∫ r in (-1 : ℝ)..1, k.toFun r * f (φ.map (τ * r) x)) :
    φ.lpFlow.average k τ (hf.toLp f) = hg.toLp g := by
  have he : g = fun x => ∫ r in Ioc (-1 : ℝ) 1, k.toFun r * f (φ.map (τ * r) x) := by
    funext x
    rw [h, intervalIntegral.integral_of_le (by norm_num)]
  subst he
  rw [AcousticTranslationFlow.average_apply, intervalIntegral.integral_of_le (by norm_num)]
  refine small_integral_toLp ?_ ?_ (fun r => ?_) hg
  · exact ((k.contDiff.continuous.smul (φ.lpFlow.continuous_act.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  · exact ((k.contDiff.continuous.comp continuous_fst).mul (hc.comp (φ.continuous_map.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)))).measurable
  · filter_upwards [Lp.coeFn_smul (k.toFun r) (φ.lpFlow.act (τ * r) (hf.toLp f)),
      φ.lpFlow_toLp (τ * r) hf] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

end Flow

section Values

variable {S : ℝ} {g : Smooth}

theorem SmallInside.memLp_one (hg : SmallInside g) (S : ℝ) :
    MemLp (smallLineFun g) 2 (smallLineMeasure S) := by
  simpa only [one_mul] using hg.memLp (S := S) (r := fun _ => 1) continuous_const

theorem smallAverage_eq_interval (e : Outer) (τ : ℝ) (g : Smooth) (z : Outer) :
    (joinedSmoothAverage e τ g : Outer → ℝ) z =
      ∫ r in (-1 : ℝ)..1, smallShellProfile.toFun r * (g : Outer → ℝ) (z + (τ * r) • e) := by
  rw [joinedSmoothAverage_eq_integral]
  refine (intervalIntegral.integral_eq_integral_of_support_subset fun r hr => ?_).symm
  exact Ioo_subset_Ioc_self (smallShellProfile.support_subset fun h => hr (by
    change smallShellProfile.toFun r * _ = 0
    rw [h, zero_mul]))

theorem SmallInside.average (hg : SmallInside g) (e : Outer) (τ : ℝ) :
    SmallInside (joinedSmoothAverage e τ g) := by
  obtain ⟨R, hR⟩ := hg.2
  refine ⟨average_mem_smallPeriodic e τ hg.1, R + |τ| * |e.1|, fun z hz => ?_⟩
  rw [joinedSmoothAverage_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun k => hR _ ?_)
  change R < |z.1 + τ * (k : ℝ) * e.1|
  have h₁ : |τ * (k : ℝ) * e.1| ≤ |τ| * |e.1| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 k.2))
      (abs_nonneg _)
  have h₂ := abs_sub_abs_le_abs_sub z.1 (-(τ * (k : ℝ) * e.1))
  rw [abs_neg, sub_neg_eq_add] at h₂
  linarith only [hz, h₁, h₂]

theorem SmallInside.rotationAverage (hg : SmallInside g) (S τ : ℝ) :
    SmallInside (joinedLinearRotationAverage S τ g) := by
  obtain ⟨R, hR⟩ := hg.2
  refine ⟨fun i z => ?_, R, fun z hz => ?_⟩
  · rw [joinedLinearRotationAverage, smallRotationAverage_apply, smallRotationAverage_apply]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    refine Eq.trans (congrArg (g : Outer → ℝ) ?_) (hg.1 i _)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change joinedLinearCayley _ _ (z.2.2 + 0) = joinedLinearCayley _ _ z.2.2 + 0
    rw [add_zero, add_zero]
  · rw [joinedLinearRotationAverage, smallRotationAverage_apply]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun w => hR _ hz)

theorem SmallInside.outerAverage (hg : SmallInside g) (S τ : ℝ) :
    SmallInside (joinedLinearOuterAverage S τ g) :=
  (((hg.rotationAverage S τ).average _ τ).average _ τ).average _ τ

private theorem average_radial (hg : SmallInside g) (τ : ℝ) :
    (smallOuterFlow S 0 none).lpFlow.average smallShellProfile τ ((hg.memLp_one S).toLp _) =
      ((hg.average joinedRadialUnit τ).memLp_one S).toLp _ :=
  (smallOuterFlow S 0 none).average_toLp _ τ (continuous_smallLineFun hg.1) _ _ fun z => by
    rw [smallLineFun_apply, smallAverage_eq_interval]
    refine intervalIntegral.integral_congr fun r _ => congrArg _ (congrArg (g : Outer → ℝ) ?_)
    simp [joinedRadialUnit, smallOuterFlow_radial]

private theorem average_torus (hg : SmallInside g) (τ : ℝ) (i : Fin 2) :
    (smallUnitFlow S (Sum.inl i)).lpFlow.average smallShellProfile τ ((hg.memLp_one S).toLp _) =
      ((hg.average (smallTorusUnit i) τ).memLp_one S).toLp _ :=
  (smallUnitFlow S (Sum.inl i)).average_toLp _ τ (continuous_smallLineFun hg.1) _ _ fun z => by
    rw [smallLineFun_apply, smallAverage_eq_interval]
    refine intervalIntegral.integral_congr fun r _ => congrArg _ ?_
    refine Eq.trans (congrArg (g : Outer → ℝ) ?_)
      (joinedLinearDescent_shift hg.1 (smallTorusVelocity i) z.1 (τ * r) z.2.1 z.2.2).symm
    fin_cases i <;> simp [smallTorusUnit, smallTorusVelocity]

private theorem average_rotation (hS : 0 < S) {τ : ℝ} (hτ : |τ| ≤ 1) (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley hS τ).mass
    smallRotationMean S 0 τ (smallCayleyLaw hS τ) ((hg.memLp_one S).toLp _) =
      ((hg.rotationAverage S τ).memLp_one S).toLp _ := by
  have := (smallRotationLaw_cayley hS τ).mass
  have hmap : Continuous fun p : SmallVector × SmallLine =>
      (smallAuxFlow S 0 (some p.1)).map τ p.2 :=
    (continuous_fst.comp continuous_snd).prodMk ((continuous_fst.comp
      (continuous_snd.comp continuous_snd)).prodMk ((continuous_smallExp.comp
        ((((continuous_subtypeVal.comp continuous_fst).const_smul (S⁻¹ * τ))).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp
            (continuous_snd.comp continuous_snd))))).subtype_mk _))
  have hv := continuous_smallCayleyVector hS τ
  have hval (z : SmallLine) : smallLineFun (joinedLinearRotationAverage S τ g) z =
      ∫ v, smallLineFun g ((smallAuxFlow S 0 (some v)).map τ z) ∂smallCayleyLaw hS τ := by
    have hc : Continuous fun v => smallLineFun g ((smallAuxFlow S 0 (some v)).map τ z) :=
      (continuous_smallLineFun hg.1).comp (hmap.comp (continuous_id.prodMk continuous_const))
    rw [smallCayleyLaw, integral_map hv.aemeasurable hc.aestronglyMeasurable, smallLineFun_apply,
      joinedLinearRotationAverage, smallRotationAverage_apply]
    refine integral_congr_ae (Eventually.of_forall fun w => congrArg (g : Outer → ℝ) ?_)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change joinedLinearCayley (joinedLinearWidth τ / (5 * S)) w z.2.2 = _
    rw [joinedLinearWidth_eq hτ]
    exact joinedLinearCayley_eq_flow hS τ w z.2.2
  have hG : MemLp (fun z => ∫ v, smallLineFun g ((smallAuxFlow S 0 (some v)).map τ z)
      ∂smallCayleyLaw hS τ) 2 (smallLineMeasure S) :=
    ((hg.rotationAverage S τ).memLp_one S).ae_eq (Eventually.of_forall hval)
  have h := small_integral_toLp (ν := smallCayleyLaw hS τ)
    (V := fun v => smallRotationMember S 0 τ v ((hg.memLp_one S).toLp _))
    ((continuous_smallRotationMember S 0 τ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (F := fun v z => smallLineFun g ((smallAuxFlow S 0 (some v)).map τ z))
    ((continuous_smallLineFun hg.1).comp hmap).measurable
    (fun v => (smallAuxFlow S 0 (some v)).lpFlow_toLp τ (hg.memLp_one S)) hG
  exact h.trans (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => (hval z).symm))

/-- The product of the averages on `L²` along `∂ₓ`, the unit directions of the torus and the
rotations is the average `Π_τ` of the joined operator, on smooth functions which are
periodic in the angles and vanish for large `|x|`, for `S > 0` and `|τ| ≤ 1`. -/
theorem smallUnitAverage_toLp (hS : 0 < S) {τ : ℝ} (hτ : |τ| ≤ 1) (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley hS τ).mass
    smallUnitAverage smallShellProfile S τ (smallCayleyLaw hS τ) ((hg.memLp_one S).toLp _) =
      ((hg.outerAverage S τ).memLp_one S).toLp _ := by
  have := (smallRotationLaw_cayley hS τ).mass
  have h₀ := hg.rotationAverage S τ
  have h₁ := h₀.average (smallTorusUnit 1) τ
  change (smallOuterFlow S 0 none).lpFlow.average smallShellProfile τ
    ((smallUnitFlow S (Sum.inl 0)).lpFlow.average smallShellProfile τ
      ((smallUnitFlow S (Sum.inl 1)).lpFlow.average smallShellProfile τ
        (smallRotationMean S 0 τ (smallCayleyLaw hS τ) ((hg.memLp_one S).toLp _)))) = _
  rw [average_rotation hS hτ hg, average_torus h₀ τ 1, average_torus h₁ τ 0,
    average_radial (h₁.average (smallTorusUnit 0) τ) τ]
  rfl

variable {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)

/-- On fields multiplied by `√ρ` the average of the joined operator is the weighted average. -/
theorem smallUnitWeighted_toLp (hS : 0 < S) {τ : ℝ} (hτ : |τ| ≤ 1) (hg : SmallInside g)
    {h : MemLp (fun z : SmallLine => Real.sqrt (ρ z.2.2) * smallLineFun g z) 2 (smallLineMeasure S)}
    {h' : MemLp (fun z : SmallLine => Real.sqrt (ρ z.2.2) *
      smallLineFun (joinedLinearOuterAverage S τ g) z) 2 (smallLineMeasure S)} :
    haveI := (smallRotationLaw_cayley hS τ).mass
    smallUnitWeighted smallShellProfile S τ (smallCayleyLaw hS τ) hρ hpos (h.toLp _) =
      h'.toLp _ := by
  have := (smallRotationLaw_cayley hS τ).mass
  have h₁ : smallWeightInv S hρ hpos (h.toLp _) = (hg.memLp_one S).toLp _ := by
    apply Lp.ext
    filter_upwards [smallWeightInv_ae hρ hpos (h.toLp _), h.coeFn_toLp,
      (hg.memLp_one S).coeFn_toLp] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃, inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hpos _)).ne']
  change smallWeightMul S hρ hpos (smallUnitAverage smallShellProfile S τ (smallCayleyLaw hS τ)
    (smallWeightInv S hρ hpos (h.toLp _))) = _
  rw [h₁, smallUnitAverage_toLp hS hτ hg]
  apply Lp.ext
  filter_upwards [smallWeightMul_ae hρ hpos (((hg.outerAverage S τ).memLp_one S).toLp _),
    h'.coeFn_toLp, ((hg.outerAverage S τ).memLp_one S).coeFn_toLp] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Values

end NLW
