module

public import NLW.Radial.WavePacketActualVector
public import NLW.Angular.ChartDilation

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The flow of translations and rotations on the sphere times the line

Section 5.3 (the vector fields `∂ₓ` and the scaled rotations). On the line times the ambient space
of the sphere of radius `R` the flow translates the line with speed `a` and rotates the space with
the vector `v / R`. It preserves the area of the sphere times the measure of the line. Restrictions
of smooth functions with compact support are dense in `L²` of the sphere times the line.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

variable {R a : ℝ} {v : Space}

/-- The translation by `a t` and the rotation with vector `t v / R`. -/
@[expose] noncomputable def wavePacketMove (R a : ℝ) (v : Space) (t : ℝ) (z : ℝ × Space) :
    ℝ × Space :=
  (z.1 + a * t, smallExp ((R⁻¹ * t) • v) z.2)

theorem wavePacketMove_zero (z : ℝ × Space) : wavePacketMove R a v 0 z = z := by
  rw [wavePacketMove, mul_zero, mul_zero, zero_smul, smallExp_zero, add_zero]

theorem wavePacketMove_add (s t : ℝ) (z : ℝ × Space) :
    wavePacketMove R a v (s + t) z = wavePacketMove R a v t (wavePacketMove R a v s z) := by
  refine Prod.ext ?_ ?_
  · change z.1 + a * (s + t) = z.1 + a * s + a * t
    ring
  · change smallExp ((R⁻¹ * (s + t)) • v) z.2 = _
    rw [mul_add, smallExp_add_smul]
    rfl

theorem contDiff_wavePacketMove (R a : ℝ) (v : Space) (t : ℝ) :
    ContDiff ℝ ∞ (wavePacketMove R a v t) :=
  (contDiff_fst.add contDiff_const).prodMk
    ((smallExp ((R⁻¹ * t) • v)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_snd)

theorem continuous_wavePacketMove (R a : ℝ) (v : Space) :
    Continuous fun q : ℝ × (ℝ × Space) => wavePacketMove R a v q.1 q.2 :=
  ((continuous_fst.comp continuous_snd).add (continuous_const.mul continuous_fst)).prodMk
    (continuous_smallExp.comp (((continuous_const.mul continuous_fst).smul continuous_const).prodMk
      (continuous_snd.comp continuous_snd)))

/-- The derivative of a smooth function along the flow. -/
theorem hasDerivAt_wavePacketMove {f : ℝ × Space → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℝ × Space)
    (t : ℝ) : HasDerivAt (fun t => f (wavePacketMove R a v t z))
      (wavePacketFlowDeriv R a v f (wavePacketMove R a v t z)) t := by
  have h₁ : HasDerivAt (fun t : ℝ => z.1 + a * t) a t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).const_add z.1
  have h₂ : HasDerivAt (fun t : ℝ => smallExp ((R⁻¹ * t) • v) z.2)
      (R⁻¹ • smallCross v (smallExp ((R⁻¹ * t) • v) z.2)) t := by
    simpa only [mul_one, Function.comp_def] using
      (hasDerivAt_smallExp v z.2 (R⁻¹ * t)).scomp t ((hasDerivAt_id' t).const_mul R⁻¹)
  exact ((hf.differentiable (by simp)) (wavePacketMove R a v t z)).hasFDerivAt.comp_hasDerivAt t
    (h₁.prodMk h₂)

/-- The derivative along the flow commutes with the flow. -/
theorem wavePacketFlowDeriv_move {f : ℝ × Space → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℝ × Space)
    (t : ℝ) : wavePacketFlowDeriv R a v (fun z => f (wavePacketMove R a v t z)) z =
      wavePacketFlowDeriv R a v f (wavePacketMove R a v t z) := by
  have h₁ := hasDerivAt_wavePacketMove (R := R) (a := a) (v := v)
    (hf.comp (contDiff_wavePacketMove R a v t)) z 0
  rw [wavePacketMove_zero] at h₁
  have h₂ := (hasDerivAt_wavePacketMove (R := R) (a := a) (v := v) hf z (0 + t)).comp_add_const 0 t
  rw [zero_add] at h₂
  refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  exact congrArg f (wavePacketMove_add s t z).symm

theorem continuous_wavePacketFlowDeriv {f : ℝ × Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (wavePacketFlowDeriv R a v f) :=
  (hf.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk
    (((smallCross v).continuous.comp continuous_snd).const_smul R⁻¹))

local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)

/-- The flow of the translations and rotations on the sphere times the line. -/
@[expose] noncomputable def wavePacketShellFlow (R a : ℝ) (v : Space) :
    SmallPointFlow (UnitSphere × ℝ) μ[R] where
  map t z := ((smallExpFlow R v).map t z.1, z.2 + a * t)
  continuous_map := ((smallExpFlow R v).continuous_map.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk ((continuous_snd.comp continuous_snd).add
      (continuous_const.mul continuous_fst))
  map_zero z := Prod.ext ((smallExpFlow R v).map_zero z.1) (by
    change z.2 + a * 0 = z.2
    rw [mul_zero, add_zero])
  map_add s t z := Prod.ext ((smallExpFlow R v).map_add s t z.1) (by
    change z.2 + a * (s + t) = z.2 + a * s + a * t
    ring)
  measurePreserving t := (((smallExpFlow R v).measurePreserving t).smul_measure _).prod
    (measurePreserving_add_right volume (a * t))

/-- The flow on the sphere is the restriction of the flow on the ambient space. -/
theorem wavePacketShellFlow_map (R a : ℝ) (v : Space) (t : ℝ) (z : UnitSphere × ℝ) :
    (((wavePacketShellFlow R a v).map t z).2, (((wavePacketShellFlow R a v).map t z).1 : Space)) =
      wavePacketMove R a v t (z.2, z.1) := rfl

private theorem isClosedEmbedding_swap :
    Topology.IsClosedEmbedding fun z : UnitSphere × ℝ => (z.2, (z.1 : Space)) := by
  have h : Topology.IsClosedEmbedding (Subtype.val : UnitSphere → Space) :=
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal
  exact (Topology.IsClosedEmbedding.id.prodMap h).comp
    (Homeomorph.prodComm UnitSphere ℝ).isClosedEmbedding

/-- Restrictions of smooth functions with compact support are dense in `L²` of the sphere
times the line. -/
theorem dense_wavePacket_smooth (R : ℝ) : Dense {u : Lp ℝ 2 μ[R] | ∃ f : ℝ × Space → ℝ,
    u =ᵐ[μ[R]] (fun z => f (z.2, z.1)) ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f} := by
  let j : UnitSphere × ℝ → ℝ × Space := fun z => (z.2, (z.1 : Space))
  have hj : Topology.IsClosedEmbedding j := isClosedEmbedding_swap
  have hm : MeasurableEmbedding j := hj.measurableEmbedding
  let ν : Measure (ℝ × Space) := Measure.map j μ[R]
  have instWavePacketActualMoveFinite : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hm.map_apply]
    exact (hj.isCompact_preimage hK).measure_lt_top⟩
  have hp : MeasurePreserving j μ[R] ν := ⟨hm.measurable, rfl⟩
  let Φ := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) j hp
  intro u
  have hg : MemLp (Function.extend j u 0) 2 ν := by
    rw [hm.memLp_map_measure_iff, show Function.extend j u 0 ∘ j = u from
      funext fun z => hj.injective.extend_apply _ _ z]
    exact Lp.memLp u
  let w : Lp ℝ 2 ν := hg.toLp _
  have hw : Φ w = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving w hp,
      hp.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp] with z h₁ h₂
    refine h₁.trans (h₂.trans ?_)
    exact hj.injective.extend_apply _ _ z
  rw [← hw]
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := ν) (p := 2) (by norm_num) w
  refine closure_mono ?_ (image_closure_subset_closure_image Φ.continuous (mem_image_of_mem Φ hd))
  rintro _ ⟨g, ⟨f, hgf, hfc, hfs⟩, rfl⟩
  refine ⟨f, ?_, hfc, hfs⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving g hp,
    hp.quasiMeasurePreserving.ae_eq_comp hgf] with z h₁ h₂
  exact h₁.trans h₂

end NLW
