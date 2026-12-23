module

public import NLW.Radial.JoinedLinearBridgeJets
public import NLW.Radial.PrincipalSmallDescent
public import NLW.Radial.WavePacketActualOperator
public import NLW.Radial.WavePacketActualWords

import Mathlib.Tactic.Linarith

/-! # Smooth periodic functions in the wave test

Lemma 5.5. A smooth function `F` of the outer variables which is periodic in the angles is a field
for the wave test: its radial derivative is `∂ₓ F`, and its load is the function `∂_Ω ∂ₓ F + ¼ Δ_*
F`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The field of a smooth function: at the phase `θ` the function `(x, y) ↦ F(x, θ, y)`. -/
@[expose] noncomputable def wavePacketOuterField
    (F : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space)) (θ : OuterTorus) (z : ℝ × Space) : ℝ :=
  joinedLinearDescent F z.1 θ z.2

/-- The load `∂_Ω ∂ₓ F + ¼ Δ_* F` with the velocity `Ω` and the radius `R`. -/
@[expose] noncomputable def wavePacketOuterLoad (Ω : ℝ × ℝ) (R : ℝ)
    (F : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space)) : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space) :=
  joinedLinearPhase Ω (joinedSmoothRadial F) + (1 / 4 : ℝ) • joinedLinearSphere R F

variable {F : Smooth} {Ω : ℝ × ℝ} {R : ℝ}

private theorem contDiff_outerField (F : Smooth) (θ : OuterTorus) :
    ContDiff ℝ ∞ (wavePacketOuterField F θ) :=
  (joinedSmoothAlgebra_contDiff F).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

private theorem continuous_outerField (hF : F ∈ smallPeriodic) :
    Continuous (Function.uncurry (wavePacketOuterField F)) := by
  have hq : IsOpenQuotientMap joinedLinearTorusMk :=
    IsOpenQuotientMap.prodMap QuotientAddGroup.isOpenQuotientMap_mk
      QuotientAddGroup.isOpenQuotientMap_mk
  have h : IsOpenQuotientMap (Prod.map joinedLinearTorusMk id :
      (ℝ × ℝ) × (ℝ × Space) → OuterTorus × (ℝ × Space)) := hq.prodMap IsOpenQuotientMap.id
  refine h.continuous_comp_iff.1 ?_
  have h₁ : Function.uncurry (wavePacketOuterField F) ∘ Prod.map joinedLinearTorusMk id =
      fun q : (ℝ × ℝ) × (ℝ × Space) => (F : Outer → ℝ) (q.2.1, q.1, q.2.2) :=
    funext fun q => joinedLinearDescent_mk hF q.2.1 q.1 q.2.2
  rw [h₁]
  exact (joinedSmoothAlgebra_contDiff F).continuous.comp ((continuous_fst.comp
    continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- A smooth periodic function is a field for the wave test. -/
theorem isWavePacketField_outer (hF : F ∈ smallPeriodic) (Ω : ℝ × ℝ) :
    IsWavePacketField Ω (wavePacketOuterField F) (wavePacketOuterField (joinedSmoothRadial F))
      (wavePacketOuterField (joinedLinearPhase Ω (joinedSmoothRadial F))) where
  smooth := contDiff_outerField F
  smooth_radial := contDiff_outerField _
  continuous_radial := continuous_outerField (radial_mem_smallPeriodic hF)
  continuous_flow := continuous_outerField
    (phase_mem_smallPeriodic (radial_mem_smallPeriodic hF) Ω)
  radial θ x y := hasDerivAt_joinedLinearDescent_radial F x θ y
  flow θ z := by
    have h := hasDerivAt_joinedLinearDescent_phase (radial_mem_smallPeriodic hF) Ω z.1 0 θ z.2
    have h₀ : θ + outerPhaseShift Ω 0 = θ := by simp [outerPhaseShift]
    rw [h₀] at h
    exact h

/-- The load of the wave test is the function `∂_Ω ∂ₓ F + ¼ Δ_* F`. -/
theorem wavePacketLoad_outer (z : SmallLine) :
    wavePacketLoad R (wavePacketOuterField F z.2.1)
      (wavePacketOuterField (joinedLinearPhase Ω (joinedSmoothRadial F)) z.2.1) (z.2.2, z.1) =
        smallLineFun (wavePacketOuterLoad Ω R F) z := by
  have h := sphereLaplacian_joinedLinearDescent F R z.1 z.2.1 z.2.2
  rw [sphereLaplacian_restrict (contDiff_joinedLinearDescent F z.1 z.2.1)] at h
  change joinedLinearDescent _ z.1 z.2.1 z.2.2 + 4⁻¹ * ((R ^ 2)⁻¹ * sphericalLaplaceAt
    (joinedLinearDescent F z.1 z.2.1) z.2.2) = _
  rw [h, ← one_div]
  rfl

end NLW
