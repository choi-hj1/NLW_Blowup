module

public import NLW.Acoustic.SeedCompatibleInfSup
public import NLW.Acoustic.SeedModalPhysicalSolve
public import NLW.Radial.JoinedPerturbationAssembly

import all NLW.Acoustic.GraphTrialSeedInverseActual
import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedPerturbationAssembly
import all NLW.Radial.JoinedRegularizationCompact

/-! # Physical source pairing and kernel control for the radial seed

Section 5.6. The native fixed-width perturbation has a scaled kernel representation at each positive
parameter. The physical shell endpoint escapes every fixed interval as the parameter tends to zero.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

/-- Section 5.6. The physical joining abscissa eventually exceeds every fixed proposed shell
endpoint. -/
theorem eventually_lt_seedPhysicalShellEndpoint (b ℓ α : ℝ) (v : ℝ → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), b < (radialOuterCoefficients ε ℓ α v).xc := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall,
    tendsto_radialCut_atTop.eventually_gt_atTop (max b 0 + 1)] with ε hε hε₁ hK
  change 0 < ε at hε
  change b < (radialCut ε - 1) / ε
  apply (lt_div_iff₀ hε).2
  have hb : b * ε ≤ max b 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left b 0) hε.le).trans
      (mul_le_of_le_one_right (le_max_right b 0) hε₁.le)
  exact hb.trans_lt ((lt_sub_iff_add_lt).2 hK)

/-- Section 5.6. The native physical solves cannot have a common untransferred shell endpoint on any
positive parameter interval. -/
theorem not_exists_seedPhysicalShellEndpoint_eq_const (b ℓ α : ℝ) (v : ℝ → ℝ) :
    ¬ ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, (radialOuterCoefficients ε ℓ α v).xc = b := by
  rintro ⟨ε₀, hε₀, heq⟩
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ :=
    Ioo_mem_nhdsGT hε₀
  obtain ⟨ε, hε, hlt⟩ :=
    (hnear.and (eventually_lt_seedPhysicalShellEndpoint b ℓ α v)).exists
  exact hlt.ne (heq ε hε).symm

section Pairing

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}
variable (hR : 0 < R) (hab : a < b)

local notation "U" => joinedCompatibleSpace ε Ω S hR hab
local notation "Src" => JoinedL2Source R a b S 1 1
local notation "PhysicalTest" =>
  WithLp 2 (Lp ℝ 2 (ballForcingMeasure R 1) × Lp ℝ 2 (shellForcingMeasure a b S 1))

/-- Section 5.6. The physical source pairing detects every test image. Consequently a test
annihilating the base form on all completed shoots has zero physical test image. -/
theorem seedPhysicalTest_eq_zero_of_annihilates_base_range
    (test : U →L[ℝ] PhysicalTest) (B : U →L[ℝ] U →L[ℝ] ℝ)
    (G : Src →L[ℝ] U)
    (hweak : ∀ f, B (G f) = joinedCompatibleInnerRhs hR hab test
      (seedModalPhysicalSourceEquiv R a b S).toContinuousLinearMap f)
    (z : U) (hz : ∀ f, B (G f) z = 0) :
    test z = 0 := by
  let e := seedModalPhysicalSourceEquiv R a b S
  let f : Src := e.symm (test z)
  have heq := congrArg (fun L : U →L[ℝ] ℝ => L z) (hweak f)
  have hpair : B (G f) z = ⟪e f, test z⟫_ℝ := heq
  rw [hz f, show e f = test z from e.apply_symm_apply (test z)] at hpair
  exact inner_self_eq_zero.mp hpair.symm

end Pairing

section Correction

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}
variable (hR : 0 < R) (hab : a < b)
variable (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))

local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "U" => joinedCompatibleSpace ε Ω S hR hab
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

private theorem joinedSeedKernelCorrection_inv_smul
    (hε : ε ≠ 0)
    (kb : C(BallForcingDomain R, Energy →L[ℝ] ℝ))
    (kx : C(ShellForcingDomain a b, Energy →L[ℝ] ℝ)) :
    joinedSeedKernelCorrection (ρb := ρb) (ρx := ρx) hR hab ε Ω
        (ε⁻¹ • kb) (ε⁻¹ • kx) =
      ((joinedContinuousSourceMap (a := a) (xc := b) (S := S) ρb ρx).comp
        ((joinedKernelOperator kb).prod (joinedKernelOperator kx))).comp
          (Submodule.subtypeL U) := by
  let assemble := joinedContinuousSourceMap (a := a) (xc := b) (S := S) ρb ρx
  apply ContinuousLinearMap.ext
  intro u
  change ε • assemble (joinedKernelOperator (ε⁻¹ • kb) (u : Energy),
      joinedKernelOperator (ε⁻¹ • kx) (u : Energy)) =
    assemble (joinedKernelOperator kb (u : Energy), joinedKernelOperator kx (u : Energy))
  rw [← assemble.map_smul]
  apply congrArg assemble
  apply Prod.ext
  · apply ContinuousMap.ext
    intro z
    change ε • (ε⁻¹ • kb z (u : Energy)) = kb z (u : Energy)
    rw [smul_smul, mul_inv_cancel₀ hε, one_smul]
  · apply ContinuousMap.ext
    intro z
    change ε • (ε⁻¹ • kx z (u : Energy)) = kx z (u : Energy)
    rw [smul_smul, mul_inv_cancel₀ hε, one_smul]

/-- Section 5.6. The fixed-width native perturbation, including the annular transition and acoustic
source factors, restricts to the scaled kernel correction on compatible fields. -/
theorem exists_seedNativeFixedWidthPerturbation_eq_scaledKernel
    {α L δ : ℝ} {H d : ℝ → ℝ}
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (B O : C(Annulus, Energy →L[ℝ] ℝ)) :
    let P := joinedNativeFixedWidthPerturbation
      (a := a) (xc := b) (S := S) (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O
    ∃ (kb : C(BallForcingDomain R, Energy →L[ℝ] ℝ))
      (kx : C(ShellForcingDomain a b, Energy →L[ℝ] ℝ)),
      P.comp (Submodule.subtypeL U) =
        joinedSeedKernelCorrection (ρb := ρb) (ρx := ρx) hR hab ε Ω kb kx ∧
      IsCompactOperator (P.comp (Submodule.subtypeL U)) := by
  intro P
  let bb : C(BallForcingDomain R, Annulus) := joinedNativeAnnularCoordinates
  let xx : C(ShellForcingDomain a b, Annulus) := joinedNativeAnnularCoordinates
  let forward : C(Annulus, Annulus) :=
    ⟨joinedAnnularChart ε α L Ω H, continuous_joinedAnnularChart ε α L Ω hH⟩
  let bx := forward.comp bb
  let xb := (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ).comp xx
  let kb₀ := joinedBallPerturbationFamily B O bb bx
    (joinedBallInverseSourceScale ε α L hε hα hL hd hd₀)
  let kx₀ := joinedShellPerturbationFamily B O xb xx
    (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd)
  refine ⟨ε⁻¹ • kb₀, ε⁻¹ • kx₀, ?_, ?_⟩
  · exact (joinedSeedKernelCorrection_inv_smul (Ω := Ω)
      hR hab ρb ρx hε.ne' kb₀ kx₀).symm
  · have hP : IsCompactOperator P :=
      isCompactOperator_joinedNativeFixedWidthPerturbation
        ρb ρx hH hε hα hL hδ hd hd₀ B O
    exact hP.comp_clm (Submodule.subtypeL U)

end Correction

end NLW
