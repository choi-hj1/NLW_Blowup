module

public import NLW.Acoustic.ShiftedCloseSolverReadPoint
public import NLW.Acoustic.ShiftedCloseSolverReadPolar
public import NLW.Radial.JoinedEnergyInverse
import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Source transfer through charts with Jacobian factors

Theorem 3(i) and Proposition 5.3(i). The periodic source on the physical cylinder of radius `ρ` is
moved to the ball and shell source spaces of the joined problem. The charts need not preserve the
forcing measures, and they need only cover the cylinder: the transferred source carries the bounded
Jacobian factor and vanishes outside the preimage of the cylinder. Pairing it with the pulled back
value of a core test supported in the cylinder gives the periodic source pairing.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

section Pullback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pullback along a chart whose image measure is dominated by a finite multiple
of the target measure is bounded on `L²`. -/
theorem exists_lpTwo_pullback {μ : Measure X} {ν : Measure Y} {c : X → Y} (hc : Measurable c)
    {K : ℝ≥0∞} (hK : K ≠ ∞) (h : μ.map c ≤ K • ν) :
    ∃ P : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, ∀ f, P f =ᵐ[μ] f ∘ c := by
  have hf (f : Lp ℝ 2 ν) : MemLp (f ∘ c) 2 μ :=
    ((Lp.memLp f).of_measure_le_smul hK h).comp_of_map hc.aemeasurable
  have hac {q : Y → Prop} (hq : ∀ᵐ y ∂ν, q y) : ∀ᵐ x ∂μ, q (c x) :=
    ae_of_ae_map hc.aemeasurable ((Measure.absolutelyContinuous_of_le_smul h).ae_le hq)
  let M : ℝ≥0∞ := K ^ (1 / (2 : ℝ≥0∞)).toReal
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hK
  let L : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f ↦ (hf f).toLp (f ∘ c)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hac (Lp.coeFn_add f g))
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul r (hf f)]
        exact MemLp.toLp_congr _ _ (hac (Lp.coeFn_smul r f)) }
  refine ⟨L.mkContinuous M.toReal fun f ↦ ?_, fun f ↦ (hf f).coeFn_toLp⟩
  change ‖(hf f).toLp (f ∘ c)‖ ≤ M.toReal * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul,
    ← eLpNorm_map_measure ((Lp.memLp f).of_measure_le_smul hK h).aestronglyMeasurable
      hc.aemeasurable]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hM (Lp.eLpNorm_ne_top f))
    (eLpNorm_le_of_measure_le_smul h)

/-- One chart with a bounded Jacobian factor `j`. If the weighted measure on the
preimage of `D` is carried into `ν`, there is a bounded source transfer `P` such
that pairing with the pullback of a bounded function `t` is integration of
`t f` against the image measure. -/
theorem exists_lpTwo_jacobianTransfer {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    {c : X → Y} (hc : Measurable c) {D : Set Y} {j : X → ℝ≥0∞}
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hj : ∀ x, j x ≤ K)
    (h : ((μ.withDensity j).restrict (c ⁻¹' D)).map c ≤ ν) :
    ∃ P : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, ∀ (f : Lp ℝ 2 ν) {t : Y → ℝ} (ht : MemLp (t ∘ c) 2 μ),
      AEStronglyMeasurable t ν → ⟪ht.toLp (t ∘ c), P f⟫_ℝ =
        ∫ y, t y * f y ∂((μ.withDensity j).restrict (c ⁻¹' D)).map c := by
  let κ := (μ.withDensity j).restrict (c ⁻¹' D)
  have hκ : κ ≤ K • μ := by
    refine Measure.restrict_le_self.trans ?_
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall hj)
  obtain ⟨P, hP⟩ := exists_lpTwo_pullback (μ := κ) (ν := ν) hc ENNReal.one_ne_top
    (by rw [one_smul]; exact h)
  obtain ⟨R, hR⟩ := exists_lpTwo_pullback (μ := κ) (ν := μ) (c := id) measurable_id hK
    (by rw [Measure.map_id]; exact hκ)
  refine ⟨R.adjoint.comp P, fun f t ht htm ↦ ?_⟩
  have hac : κ ≪ μ := Measure.absolutelyContinuous_of_le_smul hκ
  have hm : AEStronglyMeasurable (fun y ↦ t y * f y) (κ.map c) :=
    (htm.mono_measure h).mul ((Lp.memLp f).aestronglyMeasurable.mono_measure h)
  change ⟪ht.toLp (t ∘ c), R.adjoint (P f)⟫_ℝ = ∫ y, t y * f y ∂κ.map c
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, integral_map hc.aemeasurable hm]
  refine integral_congr_ae ?_
  filter_upwards [hR (ht.toLp (t ∘ c)), hP f, hac.ae_le ht.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, Function.comp_apply, id, h₃, RCLike.inner_apply]
  exact mul_comm _ _

end Pullback

variable {R₀ : ℝ}

/-- A smooth core test is continuous. -/
theorem continuous_periodicDirichletCore (v : periodicDirichletCore R₀) : Continuous v.val :=
  continuous_periodicEnergyJet (fun _ : Empty ↦ 0) v.property.1 none

/-- A smooth core test is bounded. -/
theorem exists_bound_periodicDirichletCore (v : periodicDirichletCore R₀) :
    ∃ C, ∀ z, ‖v.val z‖ ≤ C := by
  obtain ⟨r, -, hv⟩ := v.property.2
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : Space) r)).exists_bound_of_continuousOn
    (s := (univ : Set OuterTorus) ×ˢ closedBall (0 : Space) r)
    (continuous_periodicDirichletCore v).continuousOn
  refine ⟨max C 0, fun z ↦ ?_⟩
  by_cases hz : ‖z.2‖ ≤ r
  · exact (hC z ⟨mem_univ _, mem_closedBall_zero_iff.mpr hz⟩).trans (le_max_left _ _)
  · rw [hv z (not_le.mp hz).le, norm_zero]
    exact le_max_right _ _

/-- The pullback of a core test to a finite measure space is square integrable. -/
theorem memLp_periodicDirichletCore_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {c : X → OuterTorus × Space} (hc : Measurable c)
    (v : periodicDirichletCore R₀) : MemLp (v.val ∘ c) 2 μ := by
  obtain ⟨C, hC⟩ := exists_bound_periodicDirichletCore v
  exact MemLp.of_bound ((continuous_periodicDirichletCore v).measurable.comp hc).aestronglyMeasurable
    C (Eventually.of_forall fun x ↦ hC (c x))

section Transfer

variable {R a b S : ℝ} {ρb : C(BallForcingDomain R, ℝ)}
variable {cb : BallForcingDomain R → OuterTorus × Space}
  {cx : ShellForcingDomain a b → OuterTorus × Space}

/-- Pairing of a joined source with the values of a core test in the two
charts. -/
noncomputable def shiftedChartSourceTest (hb : Measurable cb) (hx : Measurable cx)
    (v : periodicDirichletCore R₀) : JoinedL2Source R a b S ρb 1 →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_periodicDirichletCore_comp (μ := ballForcingMeasure R ρb) hb v).toLp
      (v.val ∘ cb))).comp (WithLp.fstL 1 ℝ _ _) +
    (innerSL ℝ ((memLp_periodicDirichletCore_comp (μ := shellForcingMeasure a b S 1) hx v).toLp
      (v.val ∘ cx))).comp (WithLp.sndL 1 ℝ _ _)

/-- Theorem 3(i). Two charts with bounded Jacobian factors `jb`, `jx` whose weighted images add up
to the periodic measure on the cylinder of radius `ρ` give a bounded source transfer `F`. Pairing
the transferred source with the chart values of a core test supported in the cylinder is the
periodic source pairing. -/
theorem exists_shiftedChartSourceTransfer {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
    {ρ : ℝ} (hb : Measurable cb) (hx : Measurable cx)
    {jb : BallForcingDomain R → ℝ≥0∞} {jx : ShellForcingDomain a b → ℝ≥0∞}
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hjb : ∀ x, jb x ≤ K) (hjx : ∀ x, jx x ≤ K)
    (hjac : (((ballForcingMeasure R ρb).withDensity jb).map cb).restrict (univ ×ˢ ball 0 ρ) +
      (((shellForcingMeasure a b S 1).withDensity jx).map cx).restrict (univ ×ˢ ball 0 ρ) =
        (periodicEnergyMeasure R₀).restrict (univ ×ˢ ball 0 ρ)) :
    ∃ F : Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ] JoinedL2Source R a b S ρb 1,
      ∀ v ∈ periodicLocalTests ρ R₀, ∀ f, shiftedChartSourceTest hb hx v (F f) =
        periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v) := by
  let D : Set (OuterTorus × Space) := univ ×ˢ ball 0 ρ
  have hD : MeasurableSet D := MeasurableSet.univ.prod measurableSet_ball
  let κb := (((ballForcingMeasure R ρb).withDensity jb).restrict (cb ⁻¹' D)).map cb
  let κx := (((shellForcingMeasure a b S 1).withDensity jx).restrict (cx ⁻¹' D)).map cx
  have hκ : κb + κx = (periodicEnergyMeasure R₀).restrict D := by
    rw [← hjac, Measure.restrict_map hb hD, Measure.restrict_map hx hD]
  have hκb : κb ≤ periodicEnergyMeasure R₀ :=
    (Measure.le_add_right le_rfl).trans (hκ.le.trans Measure.restrict_le_self)
  have hκx : κx ≤ periodicEnergyMeasure R₀ :=
    (Measure.le_add_left le_rfl).trans (hκ.le.trans Measure.restrict_le_self)
  obtain ⟨Pb, hPb⟩ := exists_lpTwo_jacobianTransfer hb hK hjb hκb
  obtain ⟨Px, hPx⟩ := exists_lpTwo_jacobianTransfer hx hK hjx hκx
  refine ⟨(WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp (Pb.prod Px),
    fun v hv f ↦ ?_⟩
  have hvm : AEStronglyMeasurable v.val (periodicEnergyMeasure R₀) :=
    (continuous_periodicDirichletCore v).measurable.aestronglyMeasurable
  have hv2 : MemLp v.val 2 (periodicEnergyMeasure R₀) :=
    memLp_periodicDirichletCore_comp measurable_id v
  have hint : Integrable (fun z ↦ v.val z * f z) (periodicEnergyMeasure R₀) :=
    hv2.integrable_mul (Lp.memLp f)
  obtain ⟨s, hs, hvs⟩ := hv
  have hzero : ∀ z ∉ D, v.val z * f z = 0 := by
    intro z hz
    have hzρ : ρ ≤ ‖z.2‖ := by
      by_contra hlt
      exact hz ⟨mem_univ _, mem_ball_zero_iff.mpr (not_le.mp hlt)⟩
    rw [hvs z (hs.le.trans hzρ), zero_mul]
  change ⟪(memLp_periodicDirichletCore_comp hb v).toLp (v.val ∘ cb), Pb f⟫_ℝ +
    ⟪(memLp_periodicDirichletCore_comp hx v).toLp (v.val ∘ cx), Px f⟫_ℝ =
      ⟪f, (memLp_periodicEnergyJet dirs v none).toLp _⟫_ℝ
  rw [hPb f _ hvm, hPx f _ hvm]
  change (∫ y, v.val y * f y ∂κb) + (∫ y, v.val y * f y ∂κx) = _
  rw [← integral_add_measure (hint.mono_measure hκb) (hint.mono_measure hκx), hκ,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_periodicEnergyJet dirs v none).coeFn_toLp] with z hz
  rw [hz, RCLike.inner_apply]
  rfl

end Transfer

end NLW
