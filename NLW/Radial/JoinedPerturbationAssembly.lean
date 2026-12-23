module

public import NLW.Radial.JoinedAnnularJets
public import NLW.Radial.JoinedRegularizationCompact

import all NLW.Radial.JoinedEnergyClosure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Assembly of fixed-width perturbations across the joined interface -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace NLW

local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

/-- The measure in physical coordinates with the outer radial Jacobian. -/
@[expose] noncomputable def joinedAnnularJacobianMeasure (ε α L R a b : ℝ) :
    Measure Annulus :=
  ((volume.restrict (Icc a b)).withDensity
    (fun ξ ↦ ENNReal.ofReal (2 * radialKappa α L ξ / ε))).prod
    (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure)

/-- The outer measure on the image of the physical annulus. -/
@[expose] noncomputable def joinedAnnularOuterMeasure (ε α L R a b : ℝ) :
    Measure Annulus :=
  (volume.restrict (radialOuterCoordinate ε α L id '' Icc a b)).prod
    (ENNReal.ofReal (R ^ 2) • outerTransverseMeasure)

/-- The inverse change of variables uses the inverse radial clock and subtracts
the torus phase evaluated at the recovered physical radius. -/
@[expose] noncomputable def joinedAnnularChartInv
    (ε α L : ℝ) (Ω : ℝ × ℝ) (H : ℝ → ℝ) (z : Annulus) : Annulus :=
  let ξ := Real.log (1 / (α * L * (1 + ε * z.1))) / 2
  (ξ, z.2.1 - outerPhaseShift (ε⁻¹ • Ω) (H ξ), z.2.2)

/-- The inverse chart is a left inverse throughout the physical radial chart. -/
theorem joinedAnnularChartInv_leftInverse {ε α L : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hL : 0 < L) (Ω : ℝ × ℝ) (H : ℝ → ℝ) :
    LeftInverse (joinedAnnularChartInv ε α L Ω H) (joinedAnnularChart ε α L Ω H) := by
  intro z
  have hk : 1 + ε * radialOuterCoordinate ε α L id z.1 = radialKappa α L z.1 := by
    rw [radialOuterCoordinate, id_eq]
    field_simp
    ring
  have hr : Real.log (1 / (α * L * radialKappa α L z.1)) / 2 = z.1 := by
    have he : α * L * radialKappa α L z.1 = Real.exp (-2 * z.1) := by
      rw [radialKappa, mul_div_cancel₀ _ (mul_pos hα hL).ne']
    rw [he, one_div, ← Real.exp_neg, Real.log_exp]
    ring
  simp only [joinedAnnularChartInv, joinedAnnularChart, hk, hr,
    add_sub_cancel_right]

/-- The inverse chart is measurable on the ambient coordinate space. -/
theorem measurable_joinedAnnularChartInv (ε α L : ℝ) (Ω : ℝ × ℝ) {H : ℝ → ℝ}
    (hH : Continuous H) : Measurable (joinedAnnularChartInv ε α L Ω H) := by
  have hξ : Measurable (fun z : Annulus ↦ Real.log (1 / (α * L * (1 + ε * z.1))) / 2) := by
    exact (Real.measurable_log.comp (measurable_const.div
      (measurable_const.mul (measurable_const.add (measurable_const.mul measurable_fst))))).div_const _
  have hp : Continuous (fun t ↦ outerPhaseShift (ε⁻¹ • Ω) (H t)) := by
    unfold outerPhaseShift
    exact ((AddCircle.continuous_mk' 1).comp (hH.const_mul _)).prodMk
      ((AddCircle.continuous_mk' 1).comp (hH.const_mul _))
  exact hξ.prodMk (((measurable_fst.comp measurable_snd).sub (hp.measurable.comp hξ)).prodMk
    (measurable_snd.comp measurable_snd))

/-- The inverse pushes the outer measure to the physical measure with radial Jacobian. -/
theorem measurePreserving_joinedAnnularChartInv
    {ε α L R a b : ℝ} (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H) :
    MeasurePreserving (joinedAnnularChartInv ε α L Ω H)
      (joinedAnnularOuterMeasure ε α L R a b) (joinedAnnularJacobianMeasure ε α L R a b) := by
  have h := (measurePreserving_joinedAnnularChart (R := R) (a := a) (b := b) hε hα hL Ω hH)
  have hm := measurable_joinedAnnularChartInv ε α L Ω hH
  refine ⟨hm, ?_⟩
  rw [joinedAnnularOuterMeasure, ← h.map_eq, Measure.map_map hm h.measurable]
  change Measure.map ((joinedAnnularChartInv ε α L Ω H) ∘ (joinedAnnularChart ε α L Ω H))
    (joinedAnnularJacobianMeasure ε α L R a b) = _
  have he : (joinedAnnularChartInv ε α L Ω H) ∘ (joinedAnnularChart ε α L Ω H) = id :=
    funext (joinedAnnularChartInv_leftInverse hε.ne' hα hL Ω H)
  rw [he, Measure.map_id]

/-- Bounded transport of a physical energy slot to the outer annulus. -/
noncomputable def joinedAnnularInversePullback
    {ε α L R a b C : ℝ} (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H)
    (hC : joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b) :
    Lp ℝ 2 (joinedAnnularBallMeasure a b) →L[ℝ]
      Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_joinedAnnularChartInv hε hα hL Ω hH)
    ).toContinuousLinearMap.comp (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hC)

/-- The transported representative is the original representative at the inverse chart. -/
theorem coeFn_joinedAnnularInversePullback
    {ε α L R a b C : ℝ} (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (Ω : ℝ × ℝ) {H : ℝ → ℝ} (hH : Continuous H)
    (hC : joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b)
    (u : Lp ℝ 2 (joinedAnnularBallMeasure a b)) :
    joinedAnnularInversePullback hε hα hL Ω hH hC u =ᵐ[joinedAnnularOuterMeasure ε α L R a b]
      u ∘ joinedAnnularChartInv ε α L Ω H := by
  have hm := measurePreserving_joinedAnnularChartInv (R := R) (a := a) (b := b) hε hα hL Ω hH
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hC u))

/-- Both measures on a closed annulus away from the center are comparable
in the reverse direction as well. -/
theorem exists_joinedAnnularJacobianMeasure_le
    {ε α L R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b := by
  let J := fun ξ ↦ R ^ 2 * (2 * radialKappa α L ξ / ε)
  have hJ : Continuous J := by
    unfold J radialKappa
    fun_prop
  let ratio := fun ξ ↦ J ξ / Real.sinh ξ ^ 2
  have hs (ξ : ℝ) (hξ : ξ ∈ Icc a b) : 0 < Real.sinh ξ ^ 2 :=
    sq_pos_of_pos (Real.sinh_pos_iff.mpr (ha.trans_le hξ.1))
  have hc : ContinuousOn ratio (Icc a b) :=
    hJ.continuousOn.div (Real.continuous_sinh.pow 2).continuousOn fun ξ hξ ↦ (hs ξ hξ).ne'
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  let C := max 0 (ratio ξ₀)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, ?_⟩
  have hbase : Continuous (fun ξ ↦ 2 * radialKappa α L ξ / ε) := by
    unfold radialKappa
    fun_prop
  rw [joinedAnnularJacobianMeasure, Measure.prod_smul_right, joinedAnnularBallMeasure,
    ← Measure.prod_smul_left, ← Measure.prod_smul_left, ← withDensity_smul _
      hbase.measurable.ennreal_ofReal]
  have hsinh : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (Real.sinh ξ ^ 2)) :=
    (Real.continuous_sinh.pow 2).measurable.ennreal_ofReal
  rw [← withDensity_smul _ hsinh]
  apply Measure.prod_mono _ le_rfl
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with ξ hξ
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (sq_nonneg R),
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hs ξ hξ)).mp
    ((hmax hξ).trans (le_max_right _ _)))

/-- Extend a restricted slot by zero across the complement of its domain. -/
noncomputable def joinedSlotZeroExtend {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) :
    Lp ℝ 2 (μ.restrict s) →L[ℝ] Lp ℝ 2 μ := by
  let h (u : Lp ℝ 2 (μ.restrict s)) : MemLp (s.indicator u) 2 μ :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp u)
  let A : Lp ℝ 2 (μ.restrict s) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u ↦ (h u).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(h (u + v)).coeFn_toLp, Lp.coeFn_add ((h u).toLp _) ((h v).toLp _),
          (h u).coeFn_toLp, (h v).coeFn_toLp,
          (ae_restrict_iff' hs).1 (Lp.coeFn_add u v)] with x ha hb hu hv hx
        rw [ha, hb]
        change s.indicator (⇑(u + v)) x = ((h u).toLp _) x + ((h v).toLp _) x
        rw [hu, hv]
        by_cases hxs : x ∈ s
        · simpa only [indicator_of_mem hxs] using (show (u + v : Lp ℝ 2 (μ.restrict s)) x = u x + v x from hx hxs)
        · simp only [indicator_of_notMem hxs, add_zero]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(h (c • u)).coeFn_toLp, Lp.coeFn_smul c ((h u).toLp _),
          (h u).coeFn_toLp, (ae_restrict_iff' hs).1 (Lp.coeFn_smul c u)] with x ha hb hu hx
        rw [ha, RingHom.id_apply, hb]
        change s.indicator (⇑(c • u)) x = c • ((h u).toLp _) x
        rw [hu]
        by_cases hxs : x ∈ s
        · simpa only [indicator_of_mem hxs, Pi.smul_apply] using hx hxs
        · simp only [indicator_of_notMem hxs, smul_zero] }
  refine A.mkContinuous 1 fun u ↦ ?_
  change ‖(h u).toLp _‖ ≤ 1 * ‖u‖
  rw [one_mul, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    Lp.norm_def]

/-- The zero extension has the indicator of the original slot as representative. -/
theorem coeFn_joinedSlotZeroExtend {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 (μ.restrict s)) :
    joinedSlotZeroExtend hs u =ᵐ[μ] s.indicator u := by
  rw [joinedSlotZeroExtend]
  exact ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp u)).coeFn_toLp

/-- Paste the native and transferred pieces of a slot on an extended chart. -/
@[expose] noncomputable def joinedSlotPaste {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (localSlot : Lp ℝ 2 (μ.restrict s)) (transferred : Lp ℝ 2 (μ.restrict sᶜ)) :
    Lp ℝ 2 μ :=
  joinedSlotZeroExtend hs localSlot + joinedSlotZeroExtend hs.compl transferred

/-- A pasted slot reads the native or transported representative on the
appropriate side of the seam. -/
theorem coeFn_joinedSlotPaste {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (u : Lp ℝ 2 (μ.restrict s)) (v : Lp ℝ 2 (μ.restrict sᶜ)) :
    joinedSlotPaste hs u v =ᵐ[μ] fun x ↦ s.indicator u x + sᶜ.indicator v x := by
  classical
  filter_upwards [Lp.coeFn_add (joinedSlotZeroExtend hs u) (joinedSlotZeroExtend hs.compl v),
    coeFn_joinedSlotZeroExtend hs u, coeFn_joinedSlotZeroExtend hs.compl v] with x hx hu hv
  change ((joinedSlotZeroExtend hs u + joinedSlotZeroExtend hs.compl v : Lp ℝ 2 μ) : X → ℝ) x = _
  rw [hx]
  change joinedSlotZeroExtend hs u x + joinedSlotZeroExtend hs.compl v x = _
  rw [hu, hv]

/-- Restrict an ambient extended slot to the compact input subtype of a kernel. -/
noncomputable def joinedSlotOnSubtype {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.comap (Subtype.val : s → X)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_subtypeVal (μa := μ) hs)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using Measure.restrict_le_self))

/-- On the kernel input subtype the restricted slot has the ambient representative. -/
theorem coeFn_joinedSlotOnSubtype {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 μ) :
    joinedSlotOnSubtype μ hs u =ᵐ[μ.comap (Subtype.val : s → X)] u ∘ Subtype.val := by
  let hr : μ.restrict s ≤ (1 : ℝ≥0∞) • μ := by simpa using Measure.restrict_le_self
  have hm := measurePreserving_subtypeVal (μa := μ) hs
  exact (Lp.coeFn_compMeasurePreserving (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hr u) hm).trans
    (hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hr u))

/-- A compact kernel input subtype inherits finiteness from its ambient chart measure. -/
theorem isFiniteMeasure_joinedSlotSubtype {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    IsFiniteMeasure (μ.comap (Subtype.val : s → X)) := by
  have hm := measurePreserving_subtypeVal (μa := μ) hs
  let _ : IsFiniteMeasure ((μ.comap (Subtype.val : s → X)).map Subtype.val) := by
    rw [hm.map_eq]
    infer_instance
  exact Measure.isFiniteMeasure_of_map hm.measurable.aemeasurable

section RadialSlots

variable {ε α L R a b C : ℝ} {Ω : ℝ × ℝ} {H H' : ℝ → ℝ}

/-- Pull the shell radial and scaled time slots to the ball and combine
them by the radial chain rule for the shifted torus argument. -/
noncomputable def joinedAnnularRadialToBall (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hH : Continuous H) (hH' : Continuous H')
    (hC : joinedAnnularBallMeasure a b ≤
      ENNReal.ofReal C • joinedAnnularJacobianMeasure ε α L R a b)
    (U T : Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b)) :
    Lp ℝ 2 (joinedAnnularBallMeasure a b) :=
  joinedAnnularRadialMultiplier
    (q := fun ξ ↦ -(2 * radialKappa α L ξ / ε)) (by unfold radialKappa; fun_prop)
    (joinedAnnularPullback hε hα hL Ω hH hC U) +
  joinedAnnularRadialMultiplier hH' (joinedAnnularPullback hε hα hL Ω hH hC T)

/-- The radial slot on the physical extension includes the derivative
of the torus translation. -/
theorem coeFn_joinedAnnularRadialToBall (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hH : Continuous H) (hH' : Continuous H')
    (hC : joinedAnnularBallMeasure a b ≤
      ENNReal.ofReal C • joinedAnnularJacobianMeasure ε α L R a b)
    (U T : Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b)) :
    joinedAnnularRadialToBall (Ω := Ω) hε hα hL hH hH' hC U T =ᵐ[joinedAnnularBallMeasure a b]
      fun z ↦ -(2 * radialKappa α L z.1 / ε) * U (joinedAnnularChart ε α L Ω H z) +
        H' z.1 * T (joinedAnnularChart ε α L Ω H z) := by
  rw [joinedAnnularRadialToBall]
  let P := joinedAnnularPullback (E := ℝ) hε hα hL Ω hH hC
  have hj : Continuous (fun ξ ↦ -(2 * radialKappa α L ξ / ε)) := by
    unfold radialKappa
    fun_prop
  filter_upwards [Lp.coeFn_add (joinedAnnularRadialMultiplier hj (P U))
    (joinedAnnularRadialMultiplier hH' (P T)),
    coeFn_joinedAnnularRadialMultiplier hj (P U), coeFn_joinedAnnularRadialMultiplier hH' (P T),
    coeFn_joinedAnnularPullback hε hα hL Ω hH hC U,
    coeFn_joinedAnnularPullback hε hα hL Ω hH hC T] with z hadd hu ht hU hT
  change P U z = _ at hU
  change P T z = _ at hT
  rw [hadd]
  change joinedAnnularRadialMultiplier hj (P U) z +
    joinedAnnularRadialMultiplier hH' (P T) z = _
  rw [hu, ht, hU, hT]
  rfl

/-- Recover the shell radial derivative from the ball radial and scaled
time slots, then transport it by the inverse chart. -/
noncomputable def joinedAnnularRadialToShell (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hH : Continuous H) (hH' : Continuous H')
    (hC : joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b)
    (U T : Lp ℝ 2 (joinedAnnularBallMeasure a b)) :
    Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b) :=
  joinedAnnularInversePullback hε hα hL Ω hH hC
    (joinedAnnularRadialMultiplier (q := fun ξ ↦ (-(2 * radialKappa α L ξ / ε))⁻¹)
      (by
        apply Continuous.inv₀
        · unfold radialKappa; fun_prop
        · exact fun ξ ↦ neg_ne_zero.mpr
            (div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε).ne')
      (U - joinedAnnularRadialMultiplier hH' T))

/-- The inverse radial chain rule recovers the original outer radial jet. -/
theorem joinedAnnular_inverse_radial_chain {ξ V U T : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (h : V = -(2 * radialKappa α L ξ / ε) * U + H' ξ * T) :
    (-(2 * radialKappa α L ξ / ε))⁻¹ * (V - H' ξ * T) = U := by
  have hz : -(2 * radialKappa α L ξ / ε) ≠ 0 :=
    neg_ne_zero.mpr (div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε).ne'
  rw [h, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- The shell radial extension reads the inverse-chain-rule combination of
the physical radial and time derivatives at the inverse-chart point. -/
theorem coeFn_joinedAnnularRadialToShell (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hH : Continuous H) (hH' : Continuous H')
    (hC : joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b)
    (U T : Lp ℝ 2 (joinedAnnularBallMeasure a b)) :
    joinedAnnularRadialToShell (Ω := Ω) hε hα hL hH hH' hC U T
      =ᵐ[joinedAnnularOuterMeasure ε α L R a b] fun z ↦
        let w := joinedAnnularChartInv ε α L Ω H z
        (-(2 * radialKappa α L w.1 / ε))⁻¹ * (U w - H' w.1 * T w) := by
  have hj : Continuous (fun ξ ↦ (-(2 * radialKappa α L ξ / ε))⁻¹) := by
    apply Continuous.inv₀
    · unfold radialKappa; fun_prop
    · exact fun ξ ↦ neg_ne_zero.mpr
        (div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε).ne'
  let v := U - joinedAnnularRadialMultiplier hH' T
  have hv : joinedAnnularRadialMultiplier hj v =ᵐ[joinedAnnularBallMeasure a b] fun w ↦
      (-(2 * radialKappa α L w.1 / ε))⁻¹ * (U w - H' w.1 * T w) := by
    filter_upwards [coeFn_joinedAnnularRadialMultiplier hj v,
      Lp.coeFn_sub U (joinedAnnularRadialMultiplier hH' T),
      coeFn_joinedAnnularRadialMultiplier hH' T] with w hw hsub hT
    rw [hw]
    change _ * v w = _
    change v w = U w - joinedAnnularRadialMultiplier hH' T w at hsub
    rw [hsub, hT]
    rfl
  have hm := measurePreserving_joinedAnnularChartInv (R := R) (a := a) (b := b) hε hα hL Ω hH
  rw [joinedAnnularRadialToShell]
  exact (coeFn_joinedAnnularInversePullback hε hα hL Ω hH hC _).trans
    (hm.quasiMeasurePreserving.ae_eq_comp ((Measure.absolutelyContinuous_of_le_smul hC).ae_eq hv))

/-- Bounded radial transport to the physical extension, acting on any
energy space carrying the two shell slots. -/
noncomputable def joinedAnnularRadialToBallMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hH : Continuous H) (hH' : Continuous H')
    (hC : joinedAnnularBallMeasure a b ≤
      ENNReal.ofReal C • joinedAnnularJacobianMeasure ε α L R a b)
    (U T : E →L[ℝ] Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b)) :
    E →L[ℝ] Lp ℝ 2 (joinedAnnularBallMeasure a b) :=
  (joinedAnnularRadialMultiplier (q := fun ξ ↦ -(2 * radialKappa α L ξ / ε))
      (by unfold radialKappa; fun_prop)).comp
      ((joinedAnnularPullback hε hα hL Ω hH hC).comp U) +
    (joinedAnnularRadialMultiplier hH').comp ((joinedAnnularPullback hε hα hL Ω hH hC).comp T)

/-- Bounded radial transport to the shell extension, acting on any
energy space carrying the two physical slots. -/
noncomputable def joinedAnnularRadialToShellMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hH : Continuous H) (hH' : Continuous H')
    (hC : joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b)
    (U T : E →L[ℝ] Lp ℝ 2 (joinedAnnularBallMeasure a b)) :
    E →L[ℝ] Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b) :=
  (joinedAnnularInversePullback hε hα hL Ω hH hC).comp
    ((joinedAnnularRadialMultiplier (q := fun ξ ↦ (-(2 * radialKappa α L ξ / ε))⁻¹)
      (by
        apply Continuous.inv₀
        · unfold radialKappa; fun_prop
        · exact fun ξ ↦ neg_ne_zero.mpr
            (div_pos (mul_pos (by norm_num) (radial_kappa_pos hα hL)) hε).ne')).comp
      (U - (joinedAnnularRadialMultiplier hH').comp T))

end RadialSlots

section Partitions

variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable [TopologicalSpace Z]
variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]

/-- A sandwich on a full extended chart, viewed as a family of source
functionals. Its coefficient includes the radial partition. -/
noncomputable def joinedExtendedSandwich (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) : C(Z, E →L[ℝ] ℝ) := by
  let M := (ContinuousMap.toLp 2 ν ℝ).comp
    ((ContinuousLinearMap.mul ℝ C(Y, ℝ) c).comp
      ((joinedKernelOperator (joinedKernelFamily μ inner)).comp slot))
  exact ⟨fun z ↦ (joinedKernelFamily ν outer z).comp M,
    (joinedKernelFamily ν outer).continuous.clm_comp_const M⟩

/-- Restriction of an extended sandwich is the chart term with the
restricted exterior kernel. -/
theorem joinedExtendedSandwich_apply_restrict {W : Type*} [TopologicalSpace W] [CompactSpace W]
    (j : C(W, Z)) (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ)) (inner : C(Y × X, ℝ))
    (slot : E →L[ℝ] Lp ℝ 2 μ) (u : E) (w : W) :
    joinedExtendedSandwich μ ν outer c inner slot (j w) u =
      joinedAveragedChartTerm μ ν
        (outer.comp ⟨fun p ↦ (j p.1, p.2), (j.continuous.comp continuous_fst).prodMk
          continuous_snd⟩) c inner slot u w := by
  simp only [joinedExtendedSandwich, joinedAveragedChartTerm, ContinuousLinearMap.comp_apply,
    joinedKernelOperator_apply, ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply]
  rw [joinedKernelFamily_apply, joinedKernelFamily_apply]
  rfl

/-- The extended sandwich evaluates to the two kernel integrals on the
extended input chart, including when the output chart is noncompact. -/
theorem joinedExtendedSandwich_apply (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) (u : E) (z : Z) :
    joinedExtendedSandwich μ ν outer c inner slot z u =
      ∫ y, outer (z, y) * (c y * ∫ x, inner (y, x) * slot u x ∂μ) ∂ν := by
  let j : C(Unit, Z) := ⟨fun _ ↦ z, continuous_const⟩
  change joinedExtendedSandwich μ ν outer c inner slot (j ()) u = _
  rw [joinedExtendedSandwich_apply_restrict μ ν j outer c inner slot u (),
    joinedAveragedChartTerm_apply]
  rfl

end Partitions

section SourceAssembly

variable {E Zb Zx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace Zb] [TopologicalSpace Zx]
variable {R a xc S : ℝ}
variable (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))

/-- Source transfer from native ball normalization to native shell normalization. -/
@[expose] noncomputable def joinedAcousticSourceScale (ε d κ : ℝ) : ℝ :=
  d * ε ^ 2 / (4 * κ)

/-- The scale used in the assembly converts the two normalized acoustic residuals. -/
theorem joinedAcousticSourceScale_eq_of_residual {α ε κ d B O : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (hκ : κ ≠ 0) (h : B = (2 * α * κ) * O) :
    d * ε * O = joinedAcousticSourceScale ε d κ * (B / (α * ε / 2)) :=
  acoustic_overlap_source_factor hα hε hκ h

/-- Restrict the sum of both extended sources to the native ball.
The shell contribution is first expressed in ball normalization. -/
@[expose] noncomputable def joinedBallPerturbationFamily
    (B : C(Zb, E →L[ℝ] ℝ)) (O : C(Zx, E →L[ℝ] ℝ))
    (bb : C(BallForcingDomain R, Zb)) (bx : C(BallForcingDomain R, Zx))
    (invScale : C(BallForcingDomain R, ℝ)) : C(BallForcingDomain R, E →L[ℝ] ℝ) :=
  B.comp bb + ⟨fun z ↦ invScale z • O (bx z),
    invScale.continuous.smul (O.continuous.comp bx.continuous)⟩

/-- Restrict the sum of both extended sources to the native shell.
The ball contribution is first expressed in shell normalization. -/
@[expose] noncomputable def joinedShellPerturbationFamily
    (B : C(Zb, E →L[ℝ] ℝ)) (O : C(Zx, E →L[ℝ] ℝ))
    (xb : C(ShellForcingDomain a xc, Zb)) (xx : C(ShellForcingDomain a xc, Zx))
    (scale : C(ShellForcingDomain a xc, ℝ)) : C(ShellForcingDomain a xc, E →L[ℝ] ℝ) :=
  ⟨fun z ↦ scale z • B (xb z), scale.continuous.smul (B.continuous.comp xb.continuous)⟩ +
    O.comp xx

/-- Where the two output points have the same extended chart coordinates,
the native restrictions are the same source in the two normalizations. -/
theorem joinedPerturbationFamily_overlap
    (B : C(Zb, E →L[ℝ] ℝ)) (O : C(Zx, E →L[ℝ] ℝ))
    (bb : C(BallForcingDomain R, Zb)) (bx : C(BallForcingDomain R, Zx))
    (xb : C(ShellForcingDomain a xc, Zb)) (xx : C(ShellForcingDomain a xc, Zx))
    (invScale : C(BallForcingDomain R, ℝ)) (scale : C(ShellForcingDomain a xc, ℝ))
    (b : BallForcingDomain R) (x : ShellForcingDomain a xc)
    (hb : bb b = xb x) (hx : bx b = xx x) (hd : scale x * invScale b = 1) (u : E) :
    joinedShellPerturbationFamily B O xb xx scale x u =
      scale x * joinedBallPerturbationFamily B O bb bx invScale b u := by
  change scale x * B (xb x) u + O (xx x) u =
    scale x * (B (bb b) u + invScale b * O (bx b) u)
  rw [hb, hx, mul_add, ← mul_assoc, hd, one_mul]

/-- The perturbation obtained by transferring the sums of the extended
sandwiches into the native joined source space. -/
noncomputable def joinedFixedWidthPerturbation
    (B : C(Zb, E →L[ℝ] ℝ)) (O : C(Zx, E →L[ℝ] ℝ))
    (bb : C(BallForcingDomain R, Zb)) (bx : C(BallForcingDomain R, Zx))
    (xb : C(ShellForcingDomain a xc, Zb)) (xx : C(ShellForcingDomain a xc, Zx))
    (invScale : C(BallForcingDomain R, ℝ)) (scale : C(ShellForcingDomain a xc, ℝ)) :
    E →L[ℝ] JoinedL2Source R a xc S ρb ρx :=
  (joinedContinuousSourceMap (S := S) ρb ρx).comp
    ((joinedKernelOperator (joinedBallPerturbationFamily B O bb bx invScale)).prod
      (joinedKernelOperator (joinedShellPerturbationFamily B O xb xx scale)))

/-- In the joined source norm the transferred perturbation is compact. -/
theorem isCompactOperator_joinedFixedWidthPerturbation
    (B : C(Zb, E →L[ℝ] ℝ)) (O : C(Zx, E →L[ℝ] ℝ))
    (bb : C(BallForcingDomain R, Zb)) (bx : C(BallForcingDomain R, Zx))
    (xb : C(ShellForcingDomain a xc, Zb)) (xx : C(ShellForcingDomain a xc, Zx))
    (invScale : C(BallForcingDomain R, ℝ)) (scale : C(ShellForcingDomain a xc, ℝ)) :
    IsCompactOperator (joinedFixedWidthPerturbation (S := S) ρb ρx B O bb bx xb xx invScale scale) := by
  rw [joinedFixedWidthPerturbation]
  exact isCompactOperator_joinedContinuousKernelSource ρb ρx _ _

end SourceAssembly

section EnergySlots

variable {B Q J K : Type*} [Fintype J] [Fintype K]
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (D : Submodule ℝ (JoinedEnergyData B Q J K))

/-- The ball field or first derivative slot, restricted to the joined
Dirichlet subspace supplied by the energy construction. -/
noncomputable def joinedBallEnergySlot (j : Option J) : D →L[ℝ] B :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option J ↦ B) j).comp
    ((WithLp.fstL 2 ℝ _ _).comp D.subtypeL)

/-- The shell field or first derivative slot, restricted to the joined
Dirichlet subspace supplied by the energy construction. -/
noncomputable def joinedShellEnergySlot (j : Option K) : D →L[ℝ] Q :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option K ↦ Q) j).comp
    ((WithLp.sndL 2 ℝ _ _).comp D.subtypeL)

/-- Combine native and transported bounded slots on an extended chart.
This also accepts the transported radial slot after applying its chain rule. -/
noncomputable def joinedPasteEnergySlot {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (native : D →L[ℝ] Lp ℝ 2 (μ.restrict s))
    (crossing : D →L[ℝ] Lp ℝ 2 (μ.restrict sᶜ)) : D →L[ℝ] Lp ℝ 2 μ :=
  (joinedSlotZeroExtend hs).comp native + (joinedSlotZeroExtend hs.compl).comp crossing

/-- Extend one ball slot using the shell slot transported to the part
of the extended ball chart outside the native ball. -/
noncomputable def joinedExtendBallEnergySlot
    {ε α L R a b C : ℝ} {Ω : ℝ × ℝ} {H : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hH : Continuous H)
    (hC : joinedAnnularBallMeasure a b ≤
      ENNReal.ofReal C • joinedAnnularJacobianMeasure ε α L R a b)
    {μ : Measure Annulus} {s : Set Annulus} (hs : MeasurableSet s)
    (hμ : μ.restrict sᶜ = joinedAnnularBallMeasure a b)
    (j : Option J) (k : Option K) (ball : B →L[ℝ] Lp ℝ 2 (μ.restrict s))
    (shell : Q →L[ℝ] Lp ℝ 2 (joinedAnnularOuterMeasure ε α L R a b)) :
    D →L[ℝ] Lp ℝ 2 μ := by
  let move : Q →L[ℝ] Lp ℝ 2 (μ.restrict sᶜ) := by
    rw [hμ]
    exact (joinedAnnularPullback hε hα hL Ω hH hC).comp shell
  exact joinedPasteEnergySlot D hs (ball.comp (joinedBallEnergySlot D j))
    (move.comp (joinedShellEnergySlot D k))

/-- Extend one shell slot using the ball slot transported to the part
of the extended shell chart beyond the native shell. -/
noncomputable def joinedExtendShellEnergySlot
    {ε α L R a b C : ℝ} {Ω : ℝ × ℝ} {H : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hH : Continuous H)
    (hC : joinedAnnularJacobianMeasure ε α L R a b ≤
      ENNReal.ofReal C • joinedAnnularBallMeasure a b)
    {μ : Measure Annulus} {s : Set Annulus} (hs : MeasurableSet s)
    (hμ : μ.restrict sᶜ = joinedAnnularOuterMeasure ε α L R a b)
    (j : Option J) (k : Option K) (ball : B →L[ℝ] Lp ℝ 2 (joinedAnnularBallMeasure a b))
    (shell : Q →L[ℝ] Lp ℝ 2 (μ.restrict s)) : D →L[ℝ] Lp ℝ 2 μ := by
  let move : B →L[ℝ] Lp ℝ 2 (μ.restrict sᶜ) := by
    rw [hμ]
    exact (joinedAnnularInversePullback hε hα hL Ω hH hC).comp ball
  exact joinedPasteEnergySlot D hs (shell.comp (joinedShellEnergySlot D k))
    (move.comp (joinedBallEnergySlot D j))

end EnergySlots

section Derivatives

variable {X B H I J K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [Fintype J] [Fintype K]
variable [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {μ : Measure X} [IsLocallyFiniteMeasure μ] {ball Ω : Set X} {a b : ℝ}

/-- Integration by parts in the actual joined energy graph moves the
derivative onto a kernel supported in the common chart. The identity
also holds for kernels whose support crosses the seam. -/
theorem joinedInnerKernel_parts_on_dirichletEnergy
    (hab : a < b) (radial : K)
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ]
      JoinedPhysicalEnergyData μ ball I) (direction : I → X)
    (u : joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction)
    (j : I) (φ : JoinedPhysicalTest Ω) :
    joinedPhysicalPairing (some j) (memLp_joinedPhysicalTest φ) (chart u) =
      -joinedPhysicalPairing none
        (((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
          : Continuous (fun z ↦ fderiv ℝ φ.val z (direction j))).memLp_of_hasCompactSupport
          (φ.property.2.1.fderiv_apply (𝕜 := ℝ) (direction j))) (chart u) := by
  have he := ((mem_joinedChartDirichletEnergy hab radial Ω chart direction
    (u : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K)).1 u.property).1 j φ
  unfold joinedPhysicalDerivativeTest at he
  apply eq_neg_of_add_eq_zero_right
  exact he

end Derivatives

section OuterDerivative

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]

/-- In the exterior radial divergence term the output of the full sandwich
is differentiated before restriction. -/
theorem hasDerivAt_joinedExtendedSandwich (outer outerX : C(ℝ × Y, ℝ))
    (P₁ : C(Y, ℝ)) (inner : C(Y × X, ℝ)) (U : E →L[ℝ] Lp ℝ 2 μ)
    (hd : ∀ x y, HasDerivAt (fun t ↦ outer (t, y)) (outerX (x, y)) x) (u : E) (x : ℝ) :
    HasDerivAt (fun t ↦ joinedExtendedSandwich μ ν outer P₁ inner U t u)
      (joinedExtendedSandwich μ ν outerX P₁ inner U x u) x := by
  simp_rw [joinedExtendedSandwich_apply]
  exact hasDerivAt_joinedAveragedRadialTerm μ ν outer outerX P₁ inner (U u) hd x

end OuterDerivative

/-- A radial slice of the inner average of a differentiated slot can be
evaluated by differentiating the input variable of the kernel. The compact
support condition on the radius removes both exterior boundary terms. -/
theorem integral_joinedInnerRadialKernel_parts {a b : ℝ} {k k' U U' : ℝ → ℝ}
    (hk : ∀ x, HasDerivAt k (k' x) x) (hU : ∀ x, HasDerivAt U (U' x) x)
    (hk' : Continuous k') (hU' : Continuous U') (hka : k a = 0) (hkb : k b = 0) :
    (∫ x in a..b, k x * U' x) = -(∫ x in a..b, k' x * U x) := by
  have hc : Continuous k := continuous_iff_continuousAt.mpr fun x ↦ (hk x).continuousAt
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc.continuousOn
    hUc.continuousOn (fun x _ ↦ hk x) (fun x _ ↦ hU x) (hk'.intervalIntegrable a b)
    (hU'.intervalIntegrable a b), hka, hkb, zero_mul, zero_mul, sub_zero, zero_sub]

section FiniteAssembly

variable {E Xb Yb Xx Yx Zb Zx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace Xb] [CompactSpace Xb] [MeasurableSpace Xb] [BorelSpace Xb]
variable [TopologicalSpace Yb] [CompactSpace Yb] [MeasurableSpace Yb] [BorelSpace Yb]
variable [TopologicalSpace Xx] [CompactSpace Xx] [MeasurableSpace Xx] [BorelSpace Xx]
variable [TopologicalSpace Yx] [CompactSpace Yx] [MeasurableSpace Yx] [BorelSpace Yx]
variable [TopologicalSpace Zb] [TopologicalSpace Zx]
variable (μb : Measure Xb) [IsFiniteMeasure μb] (νb : Measure Yb) [IsFiniteMeasure νb]
variable (μx : Measure Xx) [IsFiniteMeasure μx] (νx : Measure Yx) [IsFiniteMeasure νx]

/-- Data of one field, first derivative, or integrated second derivative
contribution to the regularized error. -/
structure JoinedSandwichData (E X Y Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (μ : Measure X) where
  /-- Exterior kernel on the extended output chart. -/
  outer : C(Z × Y, ℝ)
  /-- Coefficient in the intermediate chart. -/
  coeff : C(Y, ℝ)
  /-- Inner kernel, including any derivative moved to it. -/
  inner : C(Y × X, ℝ)
  /-- Bounded map reading the relevant extended energy slot. -/
  slot : E →L[ℝ] Lp ℝ 2 μ

/-- Apply the radial partition in the intermediate chart, between the two averages. -/
noncomputable def joinedPartitionedSandwich {X Y Z : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (χ : C(Y, ℝ)) (d : JoinedSandwichData E X Y Z μ) : C(Z, E →L[ℝ] ℝ) :=
  joinedExtendedSandwich μ ν d.outer (χ * d.coeff) d.inner d.slot

/-- The partitioned term restricted to any compact output set is one
averaged chart term, with the partition multiplying the coefficient. -/
theorem joinedPartitionedSandwich_apply_restrict {X Y Z W : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [CompactSpace W]
    {μ : Measure X} [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (χ : C(Y, ℝ)) (d : JoinedSandwichData E X Y Z μ) (j : C(W, Z)) (u : E) (w : W) :
    joinedPartitionedSandwich ν χ d (j w) u =
      joinedAveragedChartTerm μ ν
        (d.outer.comp ⟨fun p ↦ (j p.1, p.2), (j.continuous.comp continuous_fst).prodMk
          continuous_snd⟩) (χ * d.coeff) d.inner d.slot u w := by
  rw [joinedPartitionedSandwich, joinedExtendedSandwich_apply_restrict]

/-- Restricting the assembled error evaluates the finite sum of its
averaged chart terms. The summands were formed on the extended chart. -/
theorem joinedPartitionedSandwich_sum_apply_restrict {ι X Y Z W : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [CompactSpace W]
    {μ : Measure X} [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (χ : C(Y, ℝ)) (s : Finset ι) (d : ι → JoinedSandwichData E X Y Z μ)
    (j : C(W, Z)) (u : E) (w : W) :
    (∑ i ∈ s, joinedPartitionedSandwich ν χ (d i)) (j w) u =
      ∑ i ∈ s, joinedAveragedChartTerm μ ν
        ((d i).outer.comp ⟨fun p ↦ (j p.1, p.2), (j.continuous.comp continuous_fst).prodMk
          continuous_snd⟩) (χ * (d i).coeff) (d i).inner (d i).slot u w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_apply]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_apply]
    rw [joinedPartitionedSandwich_apply_restrict, ih]

/-- Before restriction the ball source is the sum of the physical-coordinate
sandwiches, with the complementary radial partition on their coefficients. -/
noncomputable def joinedPartitionedBallFamily {ι : Type*}
    (K : ℝ) (κ : C(Yb, ℝ)) (s : Finset ι) (d : ι → JoinedSandwichData E Xb Yb Zb μb) :
    C(Zb, E →L[ℝ] ℝ) :=
  ∑ i ∈ s, joinedPartitionedSandwich νb
    ⟨fun y ↦ 1 - joinedShellErrorCutoff K (κ y),
      continuous_const.sub ((contDiff_joinedShellErrorCutoff K).continuous.comp κ.continuous)⟩ (d i)

/-- Before restriction the shell source is the shell error sum plus the
radial divergence with its derivative on the exterior kernel. -/
noncomputable def joinedPartitionedShellFamily {ι : Type*}
    (K : ℝ) (κ : C(Yx, ℝ)) (s : Finset ι) (d : ι → JoinedSandwichData E Xx Yx Zx μx)
    (outerX : C(Zx × Yx, ℝ)) (P₁ : C(Yx, ℝ)) (inner : C(Yx × Xx, ℝ))
    (U : E →L[ℝ] Lp ℝ 2 μx) : C(Zx, E →L[ℝ] ℝ) :=
  (∑ i ∈ s, joinedPartitionedSandwich νx
    ⟨fun y ↦ joinedShellErrorCutoff K (κ y),
      (contDiff_joinedShellErrorCutoff K).continuous.comp κ.continuous⟩ (d i)) +
    joinedExtendedSandwich μx νx outerX P₁ inner U

end FiniteAssembly

section SmoothSandwich

variable {E X Y Z V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]

/-- Smoothness of each sandwich in an ambient output chart follows from
smoothness of the exterior kernel, even when the coefficient and input
are only continuous and of finite energy, respectively. -/
theorem contDiff_joinedExtendedSandwich (yChart : C(Y, V)) {k : Z × V → ℝ}
    (hk : ContDiff ℝ ∞ k) (c : C(Y, ℝ)) (inner : C(Y × X, ℝ))
    (slot : E →L[ℝ] Lp ℝ 2 μ) (u : E) :
    ContDiff ℝ ∞ (fun z ↦ joinedExtendedSandwich μ ν
      ⟨fun p ↦ k (p.1, yChart p.2),
        hk.continuous.comp (continuous_fst.prodMk (yChart.continuous.comp continuous_snd))⟩
      c inner slot z u) := by
  let v := joinedKernelOperator (joinedKernelFamily μ inner) (slot u)
  have hv (y : Y) : v y = ∫ x, inner (y, x) * slot u x ∂μ :=
    (joinedKernelOperator_apply _ _ _).trans (joinedKernelFamily_apply _ _ _ _)
  simp_rw [joinedExtendedSandwich_apply, ← hv]
  exact contDiff_joinedExteriorIntegral ν yChart (c * v) hk

/-- Near a seam, the sum in ball normalization is smooth in any common
lift on which the inverse source scale and the coordinate transition are smooth. -/
theorem contDiffOn_joinedCommonPerturbation {f g : Z → ℝ} {shift : Z → Z} {σ : Z → ℝ}
    {s : Set Z} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiff ℝ ∞ g)
    (hshift : ContDiffOn ℝ ∞ shift s) (hσ : ContDiffOn ℝ ∞ σ s) :
    ContDiffOn ℝ ∞ (fun z ↦ f z + σ z * g (shift z)) s :=
  hf.add (hσ.mul (hg.comp_contDiffOn hshift))

end SmoothSandwich

section NativeAnnularCoordinates

/-- Read a native compact chart point in radial, torus and sphere coordinates. -/
@[expose] def joinedNativeAnnularCoordinates {a b : ℝ} : C(ShellForcingDomain a b, Annulus) :=
  ⟨fun z ↦ (z.1.1.1, z.1.2, z.2),
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩

/-- Continuous use of the inverse chart on the whole shell by clamping its
scaled radius at a positive floor below the overlap. -/
@[expose] noncomputable def joinedAnnularClampedInverse (ε α L δ : ℝ) (Ω : ℝ × ℝ)
    {H : ℝ → ℝ} (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ) :
    C(Annulus, Annulus) := by
  let ξ : Annulus → ℝ := fun z ↦ Real.log (1 / (α * L * max δ (1 + ε * z.1))) / 2
  have hd : Continuous (fun z : Annulus ↦ α * L * max δ (1 + ε * z.1)) :=
    continuous_const.mul (continuous_const.max (continuous_const.add (continuous_fst.const_mul ε)))
  have hn (z : Annulus) : 0 < α * L * max δ (1 + ε * z.1) :=
    mul_pos (mul_pos hα hL) (hδ.trans_le (le_max_left _ _))
  have hi : Continuous (fun z : Annulus ↦ 1 / (α * L * max δ (1 + ε * z.1))) :=
    continuous_const.div hd fun z ↦ (hn z).ne'
  have hlog : Continuous (fun z : Annulus ↦ Real.log (1 / (α * L * max δ (1 + ε * z.1)))) :=
    continuous_iff_continuousAt.mpr fun z ↦
      ContinuousAt.comp (g := Real.log)
        (f := fun p : Annulus ↦ 1 / (α * L * max δ (1 + ε * p.1)))
        (Real.continuousAt_log (one_div_ne_zero (hn z).ne')) hi.continuousAt
  have hξ : Continuous ξ := hlog.div_const 2
  have hp : Continuous (fun t ↦ outerPhaseShift (ε⁻¹ • Ω) (H t)) := by
    unfold outerPhaseShift
    exact ((AddCircle.continuous_mk' 1).comp (hH.const_mul _)).prodMk
      ((AddCircle.continuous_mk' 1).comp (hH.const_mul _))
  exact ⟨fun z ↦ (ξ z, z.2.1 - outerPhaseShift (ε⁻¹ • Ω) (H (ξ z)), z.2.2),
    hξ.prodMk (((continuous_fst.comp continuous_snd).sub (hp.comp hξ)).prodMk
      (continuous_snd.comp continuous_snd))⟩

/-- Clamping is inactive throughout the region used for source matching. -/
theorem joinedAnnularClampedInverse_apply_of_le {ε α L δ : ℝ} (Ω : ℝ × ℝ)
    {H : ℝ → ℝ} (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (z : Annulus) (hz : δ ≤ 1 + ε * z.1) :
    joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ z =
      joinedAnnularChartInv ε α L Ω H z := by
  simp only [joinedAnnularClampedInverse, joinedAnnularChartInv, ContinuousMap.coe_mk,
    max_eq_right hz]

/-- The continuity of the forward chart lets each native ball output
evaluate the shell sandwich after the latter is formed. -/
theorem continuous_joinedAnnularChart (ε α L : ℝ) (Ω : ℝ × ℝ) {H : ℝ → ℝ}
    (hH : Continuous H) : Continuous (joinedAnnularChart ε α L Ω H) := by
  have hx : Continuous (radialOuterCoordinate ε α L id) :=
    continuous_iff_continuousAt.mpr fun ξ ↦
      (hasDerivAt_annularOuterCoordinate ε α L ξ).continuousAt
  have hp : Continuous (fun t ↦ outerPhaseShift (ε⁻¹ • Ω) (H t)) := by
    unfold outerPhaseShift
    exact ((AddCircle.continuous_mk' 1).comp (hH.const_mul _)).prodMk
      ((AddCircle.continuous_mk' 1).comp (hH.const_mul _))
  exact (hx.comp continuous_fst).prodMk
    (((continuous_fst.comp continuous_snd).add (hp.comp continuous_fst)).prodMk
       (continuous_snd.comp continuous_snd))

/-- On corresponding native points above the annular floor, the two
extended chart evaluations used by the assembly agree. -/
theorem joinedNativeAnnularCoordinates_overlap {ε α L δ R a xc : ℝ} (Ω : ℝ × ℝ)
    {H : ℝ → ℝ} (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (hδ : 0 < δ) (b : BallForcingDomain R) (x : ShellForcingDomain a xc)
    (hx : joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates b) =
      joinedNativeAnnularCoordinates x) (hfloor : δ ≤ 1 + ε * x.1.1.1) :
    joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ (joinedNativeAnnularCoordinates x) =
      joinedNativeAnnularCoordinates b := by
  rw [joinedAnnularClampedInverse_apply_of_le Ω hH hα hL hδ _ hfloor, ← hx]
  exact joinedAnnularChartInv_leftInverse hε.ne' hα hL Ω H _

end NativeAnnularCoordinates

section NormalizedAssembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε α L δ R a xc S : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}

/-- The native ball uses the reciprocal acoustic normalization on the
shell contribution evaluated there. -/
@[expose] noncomputable def joinedBallInverseSourceScale (ε α L : ℝ) (hε : 0 < ε)
    (hα : 0 < α) (hL : 0 < L) (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) :
    C(BallForcingDomain R, ℝ) := by
  have hc : Continuous (fun ξ ↦ radialKappa α L ξ) := by unfold radialKappa; fun_prop
  exact ⟨fun z ↦ (joinedAcousticSourceScale ε (d z.1.1.1) (radialKappa α L z.1.1.1))⁻¹,
    ((hd.mul continuous_const).div (hc.const_mul _) (fun ξ ↦
      mul_ne_zero (by norm_num) (radial_kappa_pos hα hL).ne')).inv₀
      (fun ξ ↦ div_ne_zero (mul_ne_zero (hd₀ ξ) (pow_ne_zero _ hε.ne'))
        (mul_ne_zero (by norm_num) (radial_kappa_pos hα hL).ne')) |>.comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))⟩

/-- The shell uses the acoustic source factor evaluated at the recovered
physical radius. The radial floor is below the interface. -/
@[expose] noncomputable def joinedShellSourceScale (ε α L δ : ℝ) (Ω : ℝ × ℝ)
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ) (hd : Continuous d) :
    C(ShellForcingDomain a xc, ℝ) := by
  let inv := (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ).comp
    (joinedNativeAnnularCoordinates : C(ShellForcingDomain a xc, Annulus))
  have hk : Continuous (fun z : ShellForcingDomain a xc ↦ max δ (1 + ε * z.1.1.1)) :=
    continuous_const.max (continuous_const.add ((continuous_subtypeVal.comp
      (continuous_fst.comp continuous_fst)).const_mul ε))
  exact ⟨fun z ↦ joinedAcousticSourceScale ε (d (inv z).1) (max δ (1 + ε * z.1.1.1)),
    (((hd.comp (continuous_fst.comp inv.continuous)).mul continuous_const).div
      (hk.const_mul _) fun z ↦ mul_ne_zero (by norm_num)
        (hδ.trans_le (le_max_left _ _)).ne')⟩

/-- On a common chart point the two source transfer multipliers are reciprocals. -/
theorem joinedSourceScale_overlap (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α)
    (hL : 0 < L) (hδ : 0 < δ) (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (b : BallForcingDomain R) (x : ShellForcingDomain a xc)
    (hx : joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates b) =
      joinedNativeAnnularCoordinates x) (hfloor : δ ≤ 1 + ε * x.1.1.1) :
    joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd x *
      joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ b = 1 := by
  have hcoord := joinedNativeAnnularCoordinates_overlap Ω hH hε hα hL hδ b x hx hfloor
  have hr : radialOuterCoordinate ε α L id b.1.1.1 = x.1.1.1 := congrArg Prod.fst hx
  have hk : 1 + ε * x.1.1.1 = radialKappa α L b.1.1.1 := by
    rw [← hr, radialOuterCoordinate, id_eq]
    field_simp
    ring
  have hδκ : δ ≤ radialKappa α L b.1.1.1 := hk ▸ hfloor
  simp only [joinedShellSourceScale, joinedBallInverseSourceScale, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply, hcoord, hk, max_eq_right hδκ]
  apply mul_inv_cancel₀
  exact div_ne_zero (mul_ne_zero (hd₀ _) (pow_ne_zero _ hε.ne'))
    (mul_ne_zero (by norm_num) (radial_kappa_pos hα hL).ne')

/-- Native output restrictions of the two extended chart families with the
radial and phase changes and acoustic normalization built into the maps. -/
noncomputable def joinedNativeFixedWidthPerturbation
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) :
    E →L[ℝ] JoinedL2Source R a xc S ρb ρx :=
  joinedFixedWidthPerturbation ρb ρx B O joinedNativeAnnularCoordinates
    ((⟨joinedAnnularChart ε α L Ω H, continuous_joinedAnnularChart ε α L Ω hH⟩ :
      C(Annulus, Annulus)).comp
      joinedNativeAnnularCoordinates)
    ((joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ).comp joinedNativeAnnularCoordinates)
    joinedNativeAnnularCoordinates (joinedBallInverseSourceScale ε α L hε hα hL hd hd₀)
    (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd)

/-- Compactness of the coordinate- and normalization-correct native
perturbation follows from the compact kernel source theorem. -/
theorem isCompactOperator_joinedNativeFixedWidthPerturbation
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) :
    IsCompactOperator (joinedNativeFixedWidthPerturbation (a := a) (xc := xc) (S := S) (Ω := Ω)
      ρb ρx hH hε hα hL hδ hd hd₀ B O) := by
  rw [joinedNativeFixedWidthPerturbation]
  exact isCompactOperator_joinedFixedWidthPerturbation ρb ρx _ _ _ _ _ _ _ _

/-- At corresponding output points near the seam, both native families
read the same two extended sandwiches with the acoustic source factor. -/
theorem joinedNativePerturbationFamily_overlap
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ))
    (b : BallForcingDomain R) (x : ShellForcingDomain a xc)
    (hx : joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates b) =
      joinedNativeAnnularCoordinates x) (hfloor : δ ≤ 1 + ε * x.1.1.1) (u : E) :
    joinedShellPerturbationFamily B O
      ((joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ).comp joinedNativeAnnularCoordinates)
      joinedNativeAnnularCoordinates (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd) x u =
    joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd x *
      joinedBallPerturbationFamily B O joinedNativeAnnularCoordinates
        ((⟨joinedAnnularChart ε α L Ω H, continuous_joinedAnnularChart ε α L Ω hH⟩ :
          C(Annulus, Annulus)).comp joinedNativeAnnularCoordinates)
        (joinedBallInverseSourceScale ε α L hε hα hL hd hd₀) b u :=
  joinedPerturbationFamily_overlap _ _ _ _ _ _ _ _ b x
    (joinedNativeAnnularCoordinates_overlap Ω hH hε hα hL hδ b x hx hfloor).symm hx
    (joinedSourceScale_overlap hH hε hα hL hδ hd hd₀ b x hx hfloor) u

end NormalizedAssembly

section CompactPartitionedPerturbation

variable {E Xb Yb Xx Yx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace Xb] [CompactSpace Xb] [MeasurableSpace Xb] [BorelSpace Xb]
variable [TopologicalSpace Yb] [CompactSpace Yb] [MeasurableSpace Yb] [BorelSpace Yb]
variable [TopologicalSpace Xx] [CompactSpace Xx] [MeasurableSpace Xx] [BorelSpace Xx]
variable [TopologicalSpace Yx] [CompactSpace Yx] [MeasurableSpace Yx] [BorelSpace Yx]
variable (μb : Measure Xb) [IsFiniteMeasure μb] (νb : Measure Yb) [IsFiniteMeasure νb]
variable (μx : Measure Xx) [IsFiniteMeasure μx] (νx : Measure Yx) [IsFiniteMeasure νx]
variable {ε α L δ R a xc S : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}

/-- The finite partitioned error and the exterior radial divergence together
give a compact operator from the energy slots into the joined weighted source. -/
theorem isCompactOperator_joinedNativePartitionedPerturbation {ιb ιx : Type*}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (K : ℝ) (κb : C(Yb, ℝ)) (κx : C(Yx, ℝ)) (sb : Finset ιb) (sx : Finset ιx)
    (B : ιb → JoinedSandwichData E Xb Yb Annulus μb)
    (O : ιx → JoinedSandwichData E Xx Yx Annulus μx)
    (outerX : C(Annulus × Yx, ℝ)) (P₁ : C(Yx, ℝ)) (inner : C(Yx × Xx, ℝ))
    (U : E →L[ℝ] Lp ℝ 2 μx) :
    IsCompactOperator (joinedNativeFixedWidthPerturbation (a := a) (xc := xc) (S := S) (Ω := Ω)
      ρb ρx hH hε hα hL hδ hd hd₀ (joinedPartitionedBallFamily μb νb K κb sb B)
      (joinedPartitionedShellFamily μx νx K κx sx O outerX P₁ inner U)) :=
  isCompactOperator_joinedNativeFixedWidthPerturbation ρb ρx hH hε hα hL hδ hd hd₀ _ _

end CompactPartitionedPerturbation

end NLW
