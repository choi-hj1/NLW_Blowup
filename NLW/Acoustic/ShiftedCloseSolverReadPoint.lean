module

public import NLW.Acoustic.ShiftedPointwiseEquation
import all NLW.Acoustic.ShiftedPointwiseEquation

/-! # Pointwise recovery from tests supported in the physical cylinder

Theorem 3(i). The pointwise interior equation on the cylinder of radius `ρ` uses the weak equation
only for core tests supported inside that cylinder. A periodic Dirichlet field on a larger ball,
obtained from the auxiliary joined solution by a cutoff, satisfies the weak equation for exactly
these tests.
-/

public section

open Set Function Filter MeasureTheory Metric
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Index" => Option (Fin 3)

/-- Smooth core tests on the ball of radius `R` whose support stays inside the
cylinder of radius `ρ`. -/
@[expose] def periodicLocalTests (ρ R : ℝ) : Set (periodicDirichletCore R) :=
  {v | ∃ s < ρ, ∀ z : OuterTorus × Space, s ≤ ‖z.2‖ → v.val z = 0}

/-- Theorem 3(i). A smooth representative of a periodic Dirichlet field satisfies the normalized
equation on the cylinder of radius `ρ ≤ R` as soon as the weak equation holds for core tests
supported in that cylinder. -/
theorem shiftedInteriorNormalizedOperator_eq_of_periodicLocalWeak
    {α δ γ ε ρ R : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0) (hρR : ρ ≤ R) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    (A : PeriodicEnergyCoefficients Index R)
    (u : periodicDirichletEnergy (shiftedPeriodicEnergyDirection rate e) R)
    (f : Lp ℝ 2 (periodicEnergyMeasure R)) {g u₀ F : Slow → ℝ} :
    let U : Set Slow := univ ×ˢ ball (0 : Space) ρ
    ∀ (_hweak : ∀ w ∈ periodicLocalTests ρ R,
      let d := shiftedPeriodicEnergyDirection rate e
      let v := periodicDirichletCoreInclusion d R w
      periodicEnergyForm d R A u v = periodicEnergySourceTest d R f v)
    (_ha : ∀ i j, (fun z ↦ A i j (periodicEnergyCover z)) =ᵐ[volume.restrict U]
      shiftedActualCoefficient α δ γ e rate g i j)
    (_hval : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict U] u₀)
    (_hf : (fun z ↦ f (periodicEnergyCover z)) =ᵐ[volume.restrict U] F)
    (_hg : ContDiffOn ℝ 2 g U) (_hu : ContDiffOn ℝ 2 u₀ U) (_hF : ContinuousOn F U)
    (_hp : ContinuousOn (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) U)
    (_hH : ContinuousOn (shiftedInteriorChartGraphSecond e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) U)
    (_hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z)) U)
    (_hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (_hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    {η : Angles} {y : Space} (_hz : (η, similarityToHyperboloid y) ∈ U),
    shiftedInteriorNormalizedOperator α δ γ ε e (graphTrialBallSlowSlice rate η g)
      (graphTrialBallSlowSlice rate η u₀) y = F (η, similarityToHyperboloid y) := by
  intro U hweak ha hval hf hg hu hF hp hH hM hW hw η y hz
  let a : Angles := (η.1 - 1 / 2, η.2 - 1 / 2)
  let V := U ∩ openBox a ρ
  have hV : IsOpen V := (isOpen_univ.prod isOpen_ball).inter (isOpen_openBox a ρ)
  have hzV : (η, similarityToHyperboloid y) ∈ V :=
    ⟨hz, ⟨⟨⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩,
      ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩⟩, hz.2⟩⟩
  have hVU : V ⊆ U := inter_subset_left
  have hVρ : V ⊆ openBox a ρ := inter_subset_right
  have hVB : V ⊆ openBox a R := hVρ.trans (prod_mono subset_rfl (ball_subset_ball hρR))
  refine shiftedInteriorNormalizedOperator_eq_of_weak hV hα hε rate e
    (fun η ↦ graphTrialBallSlowSlice rate η g)
    (hu.mono hVU) (hF.mono hVU) (hp.mono hVU) (hH.mono hVU) (hM.mono hVU)
    (fun z hz' ↦ hW z (hVU hz')) (fun z hz' ↦ hw z (hVU hz')) ?_ hzV
  intro φ hφ hc hs
  rw [← periodic_form_chart_test hV hα hε a hVB rate e A u f
    (fun i j ↦ ae_restrict_of_ae_restrict_of_subset hVU (ha i j))
    (ae_restrict_of_ae_restrict_of_subset hVU hval)
    (ae_restrict_of_ae_restrict_of_subset hVU hf)
    (hg.mono hVU) (hu.mono hVU) (hF.mono hVU) (hp.mono hVU) (hH.mono hVU)
    (hM.mono hVU) (fun z hz' ↦ hW z (hVU hz')) (fun z hz' ↦ hw z (hVU hz'))
    hφ hc hs]
  exact sub_eq_zero.mpr (hweak (testCore a hφ hc (hs.trans hVB))
    (testCore a hφ hc (hs.trans hVρ)).property.2)

end NLW
