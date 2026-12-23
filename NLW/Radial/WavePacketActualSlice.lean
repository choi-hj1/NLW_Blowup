module

public import NLW.Radial.PrincipalSmallFlowProduct
public import NLW.Radial.JoinedNativeBasic

import all NLW.Radial.JoinedNativeBasic
import all NLW.Radial.SphereChartMultiplier
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Phase slices of fields on the line

Lemma 5.5. A real square integrable field on the product of the radial line, the phase torus and the
sphere is regrouped into complex fields on the sphere times the line, one for each phase. This is an
isometry.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

/-- The point of the line space with phase `θ` and spatial part `z`. -/
@[expose] def wavePacketLinePoint (θ : OuterTorus) (z : UnitSphere × ℝ) : SmallLine :=
  (z.2, (θ, z.1))

theorem measurePreserving_wavePacketLine (R : ℝ) :
    MeasurePreserving (fun q : OuterTorus × (UnitSphere × ℝ) => wavePacketLinePoint q.1 q.2)
      (outerTorusMeasure.prod ((physicalSphereArea R).prod (volume : Measure ℝ)))
      (smallLineMeasure R) := by
  have harea : joinedAngularArea R • outerTransverseMeasure =
      outerTorusMeasure.prod (physicalSphereArea R) := sphereArea_eq R
  rw [smallLineMeasure, harea]
  exact Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc _ _ _).symm

local instance wavePacketActualSlice_fact_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The regrouping of a real field on the line space into complex shell fields, one for
each phase. -/
noncomputable def wavePacketPhaseSlice (R : ℝ) :
    Lp ℝ 2 (smallLineMeasure R) →ₗᵢ[ℝ] Lp Shell[R] 2 outerTorusMeasure :=
  (joinedLpCurry outerTorusMeasure ((physicalSphereArea R).prod (volume : Measure ℝ))).comp
    ((nativeComplexL2 _).comp
      (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_wavePacketLine R)))

/-- The slices of a field are read from any representative. -/
theorem wavePacketPhaseSlice_ae {R : ℝ} (u : Lp ℝ 2 (smallLineMeasure R)) {f : SmallLine → ℝ}
    (hf : u =ᵐ[smallLineMeasure R] f) :
    ∀ᵐ θ ∂outerTorusMeasure, wavePacketPhaseSlice R u θ
      =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)]
        fun z => (f (wavePacketLinePoint θ z) : ℂ) := by
  have hq := (measurePreserving_wavePacketLine R).quasiMeasurePreserving
  refine joinedLpCurry_ae _ _ _ (g := fun q => (f (wavePacketLinePoint q.1 q.2) : ℂ)) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Lp.compMeasurePreserving _
    (measurePreserving_wavePacketLine R) u), Lp.coeFn_compMeasurePreserving u
      (measurePreserving_wavePacketLine R), hq.ae_eq_comp hf] with q h₁ h₂ h₃
  refine h₁.trans ?_
  rw [h₂]
  exact congrArg _ h₃

/-- A property which holds almost everywhere holds on almost every slice. -/
theorem ae_ae_wavePacketLine {R : ℝ} {P : SmallLine → Prop} (h : ∀ᵐ q ∂smallLineMeasure R, P q) :
    ∀ᵐ θ ∂outerTorusMeasure, ∀ᵐ z ∂(physicalSphereArea R).prod (volume : Measure ℝ),
      P (wavePacketLinePoint θ z) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_wavePacketLine R).quasiMeasurePreserving.ae h)

end NLW
