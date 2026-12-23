module

public import NLW.Radial.JoinedPhysicalModalEquation
public import NLW.Radial.JoinedFullWeakForm

import all NLW.Radial.JoinedFullWeakForm
import Mathlib.MeasureTheory.Function.Holder

/-! # Full-domain forms for the joined problem

Section 5.6. The native ball and shell bulk pairings and the lifted interface correction define a
bounded bilinear form on `JoinedPhysicalModalL2`. The independent slots of this ambient product have
a kernel: uniqueness requires a smaller space of compatible fields.

Separately we prove the Green identity and collar restriction in the separated
modal representation. There the ball is kept in the regularized clock and the
shell is integrated in its native coordinate, increasing toward the interface.
The factor `2 / ε` converts the shell conormal to the negative of the ball
flux. Identification of the native bilinear form with modal testing after the
change of test coordinates, and weak-to-classical modal recovery on the
compatible energy space, are not proved here.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval RealInnerProductSpace Topology

namespace NLW

/-- The two radial test factors of a separated test, in ball clock and native
shell coordinates. In the clock representation the regular test factor vanishes
at the center (the conjugating amplitude vanishes there). -/
structure JoinedFullDomainModalTest (rc a b : ℝ) where
  ball : ℝ → ℂ
  shell : ℝ → ℂ
  ball_smooth : ContDiff ℝ 1 ball
  shell_smooth : ContDiff ℝ 1 shell
  center : ball 0 = 0
  seam : ball rc = shell b
  outer : shell a = 0

/-- The full native shell Green integrand, excluding the forcing. -/
noncomputable def joinedFullDomainShellTerm (c : OuterCoefficients) (ε ν S : ℝ)
    (l : ℕ) (ψ F J : ℝ → ℂ) (x : ℝ) : ℂ :=
  J x * deriv ψ x +
    (-shellFourierDrift ε ν c.k c.B * (J x / (c.P x : ℂ)) +
      shellFourierPotential l S c.b c.q x * F x) * ψ x

section ShellEnergy

variable {R a b S : ℝ}

private theorem shell_memLp_top {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    MemLp w ∞ (shellIntervalMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact memLp_top_of_bound ((hw.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    C ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))

private noncomputable def mulEnergyCoeff {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure X}
    {w : X → ℝ} (hw : MemLp w ∞ μ) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 (hw.toLp w)

private noncomputable def mulShellCoeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    Lp V 2 (shellIntervalMeasure a b) →L[ℝ] Lp V 2 (shellIntervalMeasure a b) :=
  mulEnergyCoeff (shell_memLp_top hw)

private noncomputable def fullShellScalarSlot (i : Fin 3) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S) i).comp
    ((WithLp.fstL 2 ℝ _ (JoinedPhysicalShellGradientL2 a b S)).comp
      (WithLp.sndL 2 ℝ (JoinedPhysicalBallL2 R S) _))

private noncomputable def fullShellAngularSlot :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalShellGradientL2 a b S :=
  (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)

/-- The native shell bulk form on two physical energy vectors. For a field `F`
and test `ψ`, the terms are `P Fₓ ψₓ`, `k Fₓ D₀ψ`, `ε B Fₓ ψ`,
`(b/4) ∇*F ⋅ ∇*ψ`, and `q F ψ`, integrated in native abscissa and round area.
The sign is the negative of the tested strong operator after integration by
parts, before including the boundary flux. -/
noncomputable def joinedFullDomainShellEnergyForm (c : OuterCoefficients)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  let p := fullShellScalarSlot (R := R) (a := a) (b := b) (S := S)
  let z := fullShellAngularSlot (R := R) (a := a) (b := b) (S := S)
  (innerSL ℝ).bilinearComp ((mulShellCoeff hP).comp (p 1)) (p 1) +
    c.k • (innerSL ℝ).bilinearComp (p 1) (p 2) +
    (c.eps * c.B) • (innerSL ℝ).bilinearComp (p 1) (p 0) +
    (1 / 4 : ℝ) • (innerSL ℝ).bilinearComp ((mulShellCoeff hb).comp z) z +
    (innerSL ℝ).bilinearComp ((mulShellCoeff hq).comp (p 0)) (p 0)

/-- Section 5.6: the full native shell bulk is jointly bounded in the physical energy norms, with no
hypothesis of derivative compatibility on the slots. -/
theorem norm_joinedFullDomainShellEnergyForm_le (c : OuterCoefficients)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) (u v : JoinedPhysicalModalL2 R a b S) :
    ‖joinedFullDomainShellEnergyForm c hP hb hq u v‖ ≤
      ‖joinedFullDomainShellEnergyForm (R := R) (S := S) c hP hb hq‖ * ‖u‖ * ‖v‖ :=
  (joinedFullDomainShellEnergyForm c hP hb hq).le_opNorm₂ u v

end ShellEnergy

section NativeEnergy

variable {R a b S : ℝ}

local notation "Tr" => OuterTorus × UnitSphere
local notation "BallMeasure" => (Measure.prod (Measure.restrict volume (Ioc 0 R))
  (joinedAngularArea S • outerTransverseMeasure))
local notation "BallScalars" => EuclideanSpace ℝ (Fin 3)
local notation "BallAngular" => EuclideanSpace ℝ (Fin 3 × Fin 3)

private theorem ball_radial_memLp_top {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 R)) :
    MemLp (w ∘ (Prod.fst : ℝ × Tr → ℝ)) ∞ BallMeasure := by
  have hp : QuasiMeasurePreserving (Prod.fst : ℝ × Tr → ℝ) BallMeasure
      (volume.restrict (Ioc 0 R)) := Measure.quasiMeasurePreserving_fst
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine memLp_top_of_bound (((hw.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc).comp_quasiMeasurePreserving hp) C ?_
  exact hp.ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))

private noncomputable def fullBallScalarSlot (i : Fin 3) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] Lp ℝ 2 BallMeasure :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp
      (WithLp.fstL 2 ℝ BallScalars BallAngular)).compLpL 2 BallMeasure |>.comp
    (WithLp.fstL 2 ℝ _ _)

private noncomputable def fullBallAngularSlot :
    JoinedPhysicalModalL2 R a b S →L[ℝ] Lp BallAngular 2 BallMeasure :=
  ((WithLp.sndL 2 ℝ BallScalars BallAngular).compLpL 2 BallMeasure).comp (WithLp.fstL 2 ℝ _ _)

/-- The ball drift after transferring the radial divergence to the test.
The background slope equation has eliminated the polar cotangent singularity. -/
noncomputable def joinedBallGreenDrift (α : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-2 * α * v x / (1 - v x ^ 2)) * (2 * (1 - α) - radialA α (v x) * deriv v x)

private theorem continuousOn_radialA_comp {α : ℝ} {v : ℝ → ℝ} {s : Set ℝ}
    (hv : ContinuousOn v s) (hden : ∀ x ∈ s, 1 - v x ^ 2 ≠ 0) :
    ContinuousOn (fun x => radialA α (v x)) s :=
  (continuousOn_const.sub ((hv.pow 2).const_mul _)).div
    (continuousOn_const.sub (hv.pow 2)) hden

private theorem joinedBallGreenDrift_continuousOn (α : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    ContinuousOn (joinedBallGreenDrift α v) (Icc 0 R) := by
  have hv₀ := hv.continuous.continuousOn (s := Icc 0 R)
  have hA := continuousOn_radialA_comp (α := α) hv₀ hden
  exact ((hv₀.const_mul _).div (continuousOn_const.sub (hv₀.pow 2)) hden).mul
    (continuousOn_const.sub (hA.mul (hv.continuous_deriv le_rfl).continuousOn))

private noncomputable def weightedBallPair (i j : Fin 3) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 R)) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  let p := fullBallScalarSlot (R := R) (a := a) (b := b) (S := S)
  (innerSL ℝ).bilinearComp ((mulEnergyCoeff (ball_radial_memLp_top (S := S) hk)).comp (p i)) (p j)

/-- The physical ball bulk, integrated against the hyperbolic volume carried
by the scalar slots and the rotation-area measure carried by the angular slot. -/
noncomputable def joinedFullDomainBallEnergyForm (α : ℝ) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  let z := fullBallAngularSlot (R := R) (a := a) (b := b) (S := S)
  let hv₀ := hv.continuous.continuousOn (s := Icc 0 R)
  let hA := continuousOn_radialA_comp (α := α) hv₀ hden
  let hM := (hv₀.const_mul (-2 * (1 + 2 * α)))
  let hN : ContinuousOn (fun x => -(1 + 2 * α) * (1 - v x ^ 2)) (Icc 0 R) :=
    (continuousOn_const.sub (hv₀.pow 2)).const_mul _
  let hD := joinedBallGreenDrift_continuousOn α hv hden
  weightedBallPair (a := a) (b := b) (S := S) 0 0 hA +
    weightedBallPair 0 1 hM + weightedBallPair 1 1 hN + weightedBallPair 0 2 hD +
    ((innerSL ℝ).bilinearComp z z :
      JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ)

/-- The interface correction lifted into shell volume. The first bracket lifts `F ψ` by the radial
product rule. The second lifts `(D₀ F) ψ` by the radial product rule and skew-adjointness of the
derivative `D₀` (`∂_Ω` in the paper). For compatible smooth jets with `ψ(a)=0`, only the seam
endpoint appears in these two lifts. -/
noncomputable def joinedFullDomainInterfaceForm (ε α vR : ℝ) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  let p := fullShellScalarSlot (R := R) (a := a) (b := b) (S := S)
  radialConjugationLogRate α R •
    ((innerSL ℝ).bilinearComp (p 1) (p 0) + (innerSL ℝ).bilinearComp (p 0) (p 1)) -
  (radialConjugationShiftRate α vR / ε) •
    ((innerSL ℝ).bilinearComp (p 2) (p 1) - (innerSL ℝ).bilinearComp (p 1) (p 2))

/-- The native full-domain first-order form. On the smooth core the second
argument is the energy vector of a joined test with zero exterior value.
The ball scaling normalizes its radial Green flux at `R`; the shell scaling
is the signed clock-to-shell flux conversion with the boundary orientation
accounted for. The interface correction uses no endpoint derivative traces
on the ambient product of independent energy slots. -/
noncomputable def joinedFullDomainEnergyForm (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  (S ^ 2 / Real.sinh R ^ 2) • joinedFullDomainBallEnergyForm (a := a) (b := b) (S := S) α v hv hden +
    (2 / c.eps) • joinedFullDomainShellEnergyForm (R := R) (S := S) c hP hb hq +
    joinedFullDomainInterfaceForm (R := R) (a := a) (b := b) (S := S) c.eps α (v R)

/-- Section 5.6: the native ball, interface and shell form is jointly bounded on the project's
physical energy product. -/
theorem norm_joinedFullDomainEnergyForm_le (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) (u w : JoinedPhysicalModalL2 R a b S) :
    ‖joinedFullDomainEnergyForm α v c hv hden hP hb hq u w‖ ≤
      ‖joinedFullDomainEnergyForm (S := S) α v c hv hden hP hb hq‖ * ‖u‖ * ‖w‖ :=
  (joinedFullDomainEnergyForm α v c hv hden hP hb hq).le_opNorm₂ u w

/-- Away from the axis the regularized drift is the coefficient obtained
by integrating the physical radial divergence against hyperbolic volume. -/
theorem joinedBallGreenDrift_eq {α x : ℝ} {v : ℝ → ℝ} (hden : 1 - v x ^ 2 ≠ 0)
    (hode : radialA α (v x) * deriv v x = 2 * (1 - α) - 2 * v x * Real.coth x) :
    joinedBallGreenDrift α v x = 2 * (radialA α (v x) - 1) * Real.coth x := by
  have hA : radialA α (v x) - 1 = -2 * α * v x ^ 2 / (1 - v x ^ 2) := by
    unfold radialA
    field_simp [hden]
    ring
  rw [joinedBallGreenDrift, hode, hA]
  ring

end NativeEnergy

section Physical

variable {ε ℓ α a rc T : ℝ} {v ξ q : ℝ → ℝ}
  {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "K" => radialCut ε
local notation "R" => radialXi α (ε ^ 2 * ℓ) K
local notation "S" => radialOuterRadius ε ℓ α
local notation "A" => (fun r => radialA α (v (ξ r)))
local notation "b" => localizedBallCoefficients α ξ A
local notation "ν" => matchedBallFrequency m Ω ε
local notation "H" => radialConjugationShift α rc (v ∘ ξ)
local notation "G" => (fun r => normalizedBallModeFactor α ν rc v ξ r *
  ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l * h (ξ r)))

variable (f : PhysicalJoinedDirichletMode ε α a
  (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (radialCut ε) (radialOuterRadius ε ℓ α)
  v (radialOuterCoefficients ε ℓ α v) m Ω l Y h g)

local notation "B" => f.ballClockAmplitude rc ξ q H
local notation "U" => derivWithin B (Icc 0 rc)
local notation "F" => f.shellAmplitude
local notation "J" => f.shellFlux

/-- The full-domain separated modal residual. The ball integrand is the one
used in `JoinedPhysicalModalEquation`; the shell extends all the way to `a`
and uses the native shell coefficients, not their physical-overlap formulas. -/
noncomputable def joinedFullDomainModalResidual
    (φ : JoinedFullDomainModalTest rc a (c).xc) : ℂ :=
  (∫ r in 0..rc, joinedClockEquationEnergyTerm b ν l φ.ball B U r + G r * φ.ball r) + 
    ((2 / ε : ℝ) : ℂ) *
      ∫ x in a..(c).xc, joinedFullDomainShellTerm c ε ν S l φ.shell F J x + g x * φ.shell x

private theorem integral_flux_mul_test {d e : ℝ} (hde : d ≤ e)
    {P D ψ : ℝ → ℂ} (hP : ContinuousOn P (Icc d e))
    (hψ : ContDiff ℝ 1 ψ) (hD : ∀ x ∈ Ioo d e, HasDerivAt P (D x) x)
    (hi : IntervalIntegrable (fun x => P x * deriv ψ x + D x * ψ x) volume d e) :
    (∫ x in d..e, P x * deriv ψ x + D x * ψ x) = P e * ψ e - P d * ψ d := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hde
    (hP.mul hψ.continuous.continuousOn) (fun x hx => ?_) hi
  exact ((hD x hx).mul (hψ.differentiable_one x).hasDerivAt).congr_deriv (add_comm _ _)

private theorem ball_green_full
    (hrc : 0 < rc) (hB : ContDiffOn ℝ ∞ B (Icc 0 rc))
    (heq : ∀ r ∈ Ioo 0 rc,
      deriv (deriv B) r + ((2 * (b).B : ℝ) + Complex.I * ((-2 * (b).s * ν : ℝ) : ℂ)) *
        deriv B r - (((l : ℝ) * (l + 1) * (b).C r + (b).Q r : ℝ) : ℂ) * B r = G r)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : φ 0 = 0) :
    (∫ r in 0..rc, joinedClockEquationEnergyTerm b ν l φ B U r + G r * φ r) =
      U rc * φ rc := by
  let W := derivWithin U (Icc 0 rc)
  have hu := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hB |>.2
  have hw := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hu |>.2
  have hn (r : ℝ) (hr : r ∈ Ioo 0 rc) : Icc 0 rc ∈ 𝓝 r :=
    Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
  have hd (r : ℝ) (hr : r ∈ Ioo 0 rc) : HasDerivAt U (W r) r :=
    (hu.differentiableOn (by simp) r (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt (hn r hr)
  calc
    _ = ∫ r in 0..rc, U r * deriv φ r + W r * φ r := by
      apply intervalIntegral.integral_congr_Ioo_of_le hrc.le
      intro r hr
      have hnear : U =ᶠ[𝓝 r] deriv B :=
        Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2)
          fun y hy => derivWithin_of_mem_nhds (hn y hy)
      have hW : W r = deriv (deriv B) r := (hd r hr).deriv.symm.trans hnear.deriv_eq
      dsimp only [joinedClockEquationEnergyTerm]
      have eq := heq r hr
      dsimp only at eq
      rw [hW, hnear.eq_of_nhds, ← eq]
      ring
    _ = _ := by
      rw [integral_flux_mul_test (P := U) (D := W) hrc.le hu.continuousOn hφ hd
        (((hu.continuousOn.mul (hφ.continuous_deriv le_rfl).continuousOn).add
          (hw.continuousOn.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc hrc.le),
        hφ₀, mul_zero, sub_zero]

/-- Section 5.6: the native shell contributes its conormal at the seam and no term at the Dirichlet
end when the test vanishes there. -/
theorem integral_joinedFullDomainShellTerm (ha : a ≤ (c).xc)
    (hP : ContinuousOn (c).P (Icc a (c).xc))
    (hP₀ : ∀ x ∈ Icc a (c).xc, (c).P x ≠ 0)
    (hb : ContinuousOn (c).b (Icc a (c).xc)) (hq : ContinuousOn (c).q (Icc a (c).xc))
    (hg : ContinuousOn g (Icc a (c).xc))
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    (∫ x in a..(c).xc, joinedFullDomainShellTerm c ε ν S l ψ F J x + g x * ψ x) =
      J (c).xc * ψ (c).xc - J a * ψ a := by
  let D := shellFourierDrift ε ν (c).k (c).B
  let V := shellFourierPotential l S (c).b (c).q
  let W := fun x => g x - D * (J x / ((c).P x : ℂ)) + V x * F x
  have hV : ContinuousOn V (Icc a (c).xc) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((((hb.mul continuousOn_const).mul continuousOn_const).div_const _).add hq)
  have hJ := f.smoothFlux.continuousOn
  have hW : ContinuousOn W (Icc a (c).xc) :=
    (hg.sub (continuousOn_const.mul (hJ.div (Complex.continuous_ofReal.comp_continuousOn hP)
      (fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx))))).add
        (hV.mul f.smoothShell.continuousOn)
  calc
    _ = ∫ x in a..(c).xc, J x * deriv ψ x + W x * ψ x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [joinedFullDomainShellTerm, W, D, V]
      ring
    _ = _ := integral_flux_mul_test ha hJ hψ
      (fun x hx => (f.matched.shell.hasDerivWithinAt_flux x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self))
      (((hJ.mul (hψ.continuous_deriv le_rfl).continuousOn).add
        (hW.mul hψ.continuous.continuousOn)).intervalIntegrable_of_Icc ha)

/-- Section 5.6: a classical joined Dirichlet mode satisfies the full-interval Green identity. The
test can reach the center and the Dirichlet end, and is unrestricted in value at the seam. -/
theorem PhysicalJoinedCollarData.joinedFullDomainModalResidual_eq_zero
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) (hc : rc ∈ Ioo 0 T)
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A r) r)
    (hq : ContDiff ℝ ∞ q)
    (hq' : ∀ r ∈ Ioc 0 rc,
      q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (hg : ContinuousOn g (Icc a (c).xc))
    (ha : a ≤ (c).xc) (hP : ContinuousOn (c).P (Icc a (c).xc))
    (hP₀ : ∀ x ∈ Icc a (c).xc, (c).P x ≠ 0)
    (hb : ContinuousOn (c).b (Icc a (c).xc)) (hqS : ContinuousOn (c).q (Icc a (c).xc))
    (φ : JoinedFullDomainModalTest rc a (c).xc) :
    joinedFullDomainModalResidual (ξ := ξ) (q := q) f φ = 0 := by
  have hR := data.radius_pos
  have hv := data.slope_smooth
  have ho := data.slope_odd
  have hcoeff := physical_clock_coefficient_bounds hα hα₁ ho data.slope_bounds
  have hden (x : ℝ) : 1 - v x ^ 2 ≠ 0 := (hcoeff x).1.ne'
  have hA (x : ℝ) : radialA α (v x) ≠ 0 := (hcoeff x).2.1.ne'
  have hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R) := by
    intro r hr
    constructor
    · have hlow := hmono.monotoneOn (left_mem_Icc.mpr hc.1.le) hr hr.1
      rw [hξ₀] at hlow
      exact (neg_nonpos.mpr hR.le).trans hlow
    · exact (hmono.monotoneOn hr (right_mem_Icc.mpr hc.1.le) hr.2).trans_eq hξc
  have hB := f.contDiffOn_ballClockAmplitude hR hv (fun x _ => hden x) (fun x _ => hA x)
    hh hξ hq (contDiff_radialConjugationShift (α := α) (rc := rc) (hv.comp hξ)) hmap
  have heq := fun r (hr : r ∈ Ioo 0 rc) => f.ballClockAmplitude_modalEquation hh hα hR hc hv ho
    (hξ.of_le (by simp)) hξ₀ hξc hξpos hmono (fun x _ => hden x) (fun x _ => hA x)
    (fun r _ => hden (ξ r)) hclock (fun r hr => data.slope_equation _ (hξpos hr)) hq' hr
  have hseam := (data.mode_ballClockAmplitude_seam f hε hℓ hα hα₁ hc.1 hξc hmap
    hξ.continuous hq.continuous (hq' rc ⟨hc.1, le_rfl⟩) (hclock rc hc)).2
  have hX : radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc = (c).xc := by
    change (radialKappa α (ε ^ 2 * ℓ) (ξ rc) - 1) / ε = (K - 1) / ε
    rw [hξc, radialKappa_radialXi hα (mul_pos (pow_pos hε _) hℓ)
      (zero_lt_one.trans_le data.cut_ge_one)]
  change U rc = ((-2 / ε : ℝ) : ℂ) * J (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ rc) at hseam
  rw [hX] at hseam
  rw [joinedFullDomainModalResidual, ball_green_full f hc.1 hB heq φ.ball_smooth φ.center,
    integral_joinedFullDomainShellTerm f ha hP hP₀ hb hqS hg φ.shell_smooth,
    hseam, φ.seam, φ.outer, mul_zero, sub_zero]
  push_cast
  ring

section Collar

local notation "X" => radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
local notation "W" => (F ∘ X)
local notation "Q" => (fun r => ((-2 / ε : ℝ) : ℂ) * J (X r))
local notation "Gₛ" => (fun r => ((4 * OuterCoefficients.P c (X r) / ε ^ 2 : ℝ) : ℂ) * g (X r))

private theorem integral_zero_off_collar {p s t : ℝ} (hps : p ≤ s)
    {k : ℝ → ℂ} (hzero : EqOn k 0 (Ioo p s))
    (hi : IntervalIntegrable k volume s t) :
    (∫ x in p..t, k x) = ∫ x in s..t, k x := by
  have hz : IntervalIntegrable k volume p s :=
    (intervalIntegrable_congr_uIoo (g := fun _ => (0 : ℂ)) (by rwa [uIoo_of_le hps])).mpr
      intervalIntegrable_const
  rw [← intervalIntegral.integral_add_adjacent_intervals hz hi,
    intervalIntegral.integral_congr_Ioo_of_le hps hzero]
  simp

private theorem deriv_eq_zero_of_eqOn_Ioo {φ : ℝ → ℂ} {d e x : ℝ}
    (hz : EqOn φ 0 (Ioo d e)) (hx : x ∈ Ioo d e) : deriv φ x = 0 := by
  have he : φ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy => hz hy
  rw [he.deriv_eq, deriv_const]

/-- Section 5.6: on supported collar tests the full-interval modal residual is exactly the
common-clock collar residual. Here the two radial factors are identified on the collar by pullback,
not by an extension by zero of an arbitrary test with nonzero endpoint derivatives. -/
theorem PhysicalJoinedCollarData.joinedFullDomainModalResidual_eq_collar
    (data : PhysicalJoinedCollarData ε ℓ α v) {s t : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hs : 0 ≤ s) (hct : rc ≤ t)
    (hξc : ξ rc = R) (hξpos : MapsTo ξ (Icc rc t) (Ioi 0))
    (hclock : ∀ r ∈ Icc rc t, HasDerivAt ξ (A r) r)
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hat : a ≤ X t) (htc : X t ≤ (c).xc)
    (hX : MapsTo X (Icc rc t) (Icc (X t) (c).xc))
    (φ : JoinedFullDomainModalTest rc a (c).xc)
    (hball : EqOn φ.ball 0 (Ioo 0 s)) (hshell : EqOn φ.shell 0 (Ioo a (X t)))
    {ψ : ℝ → ℂ} (hpull : EqOn ψ (φ.shell ∘ X) (Icc rc t))
    (hi : IntervalIntegrable
      (fun r => joinedClockEquationEnergyTerm b ν l φ.ball B U r + G r * φ.ball r) volume s rc)
    (hP : ContinuousOn (c).P (Icc a (c).xc))
    (hP₀ : ∀ x ∈ Icc a (c).xc, (c).P x ≠ 0)
    (hb : ContinuousOn (c).b (Icc a (c).xc)) (hqS : ContinuousOn (c).q (Icc a (c).xc))
    (hg : ContinuousOn g (Icc a (c).xc)) :
    joinedFullDomainModalResidual (ξ := ξ) (q := q) f φ =
      (∫ r in s..rc, joinedClockEquationEnergyTerm b ν l φ.ball B U r + G r * φ.ball r) +
      ∫ r in rc..t, joinedClockEquationEnergyTerm b ν l ψ W Q r + Gₛ r * ψ r := by
  let N := fun x => joinedFullDomainShellTerm c ε ν S l φ.shell F J x + g x * φ.shell x
  have hJ := f.smoothFlux.continuousOn
  have hV : ContinuousOn (shellFourierPotential l S (c).b (c).q) (Icc a (c).xc) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((((hb.mul continuousOn_const).mul continuousOn_const).div_const _).add hqS)
  have hN : ContinuousOn N (Icc a (c).xc) :=
    ((hJ.mul (φ.shell_smooth.continuous_deriv le_rfl).continuousOn).add
      (((continuousOn_const.mul (hJ.div (Complex.continuous_ofReal.comp_continuousOn hP)
        (fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx)))).add
          (hV.mul f.smoothShell.continuousOn)).mul φ.shell_smooth.continuous.continuousOn)).add
            (hg.mul φ.shell_smooth.continuous.continuousOn)
  have hNb : (∫ x in a..(c).xc, N x) = ∫ x in X t..(c).xc, N x := by
    refine integral_zero_off_collar hat (fun x hx => ?_)
      ((hN.mono (Icc_subset_Icc_left hat)).intervalIntegrable_of_Icc htc)
    simp only [N, joinedFullDomainShellTerm, hshell hx, deriv_eq_zero_of_eqOn_Ioo hshell hx,
      Pi.zero_apply, mul_zero, add_zero]
  have hBb : (∫ r in 0..rc, joinedClockEquationEnergyTerm b ν l φ.ball B U r + G r * φ.ball r) =
      ∫ r in s..rc, joinedClockEquationEnergyTerm b ν l φ.ball B U r + G r * φ.ball r := by
    refine integral_zero_off_collar hs (fun r hr => ?_) hi
    simp only [joinedClockEquationEnergyTerm, hball hr, deriv_eq_zero_of_eqOn_Ioo hball hr,
      Pi.zero_apply, mul_zero, add_zero]
  rw [joinedFullDomainModalResidual, hBb]
  congr 1
  change ((2 / ε : ℝ) : ℂ) * (∫ x in a..(c).xc, N x) = _
  rw [hNb, ← data.integral_clock_to_shell hε hℓ hα hα₁ hct hξc hξpos hclock hphysical
      ((hN.mono (Icc_subset_Icc_left hat)).mono hX.image_subset),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hct
  intro r hr
  have hrr := Ioo_subset_Icc_self hr
  have hpr := hphysical r hrr
  have hpos := hξpos hrr
  obtain ⟨hv, hv₁⟩ := data.slope_bounds _ hpos
  have hp := (physical_joined_collar_principal hε hℓ hα hα₁ hpos
    data.unit_radius_pos hv hv₁ hpr).1
  change (c).P (X r) = radialKappa α (ε ^ 2 * ℓ) (ξ r) * A r at hp
  have hd : HasDerivAt X (-(2 * (c).P (X r) / ε)) r := by
    rw [hp]
    exact hasDerivAt_radialOuterCoordinate (hclock r hrr)
  have hnear : ψ =ᶠ[𝓝 r] φ.shell ∘ X :=
    Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun y hy => hpull (Ioo_subset_Icc_self hy)
  have hψd : deriv ψ r = (deriv φ.shell (X r)) * ((-(2 * (c).P (X r) / ε) : ℝ) : ℂ) := by
    rw [hnear.deriv_eq]
    exact ((φ.shell_smooth.differentiable_one _).hasDerivAt.scomp r hd).deriv.trans
      (by rw [Complex.real_smul, mul_comm])
  have hpot := outerFourierPotential_eq_scaled_ball l hε hℓ hα hα₁ hpos
    data.unit_radius_pos hv hv₁ hpr
  change outerFourierPotential l S c (X r) = ε ^ 2 / (4 * (c).P (X r)) *
    ((l : ℝ) * (l + 1) * (b).C r + (b).Q r) at hpot
  have hPc := Complex.ofReal_ne_zero.mpr (hP₀ _ (Icc_subset_Icc_left hat (hX hrr)))
  have hec := Complex.ofReal_ne_zero.mpr hε.ne'
  have hk : (c).k = (b).s := rfl
  have hBcoef : (c).B = (b).B := rfl
  dsimp only [N, joinedFullDomainShellTerm, joinedClockEquationEnergyTerm, Function.comp_apply]
  rw [hψd, hpull hrr, shellFourierPotential_radialOuterCoefficients, hpot,
    shellFourierDrift, hk, hBcoef, Complex.real_smul]
  dsimp only [Function.comp_apply]
  push_cast
  field_simp [hec, hPc]
  ring

end Collar

end Physical

section RawKernel

variable {R a b S : ℝ}

private theorem interfaceForm_eq_zero_of_shellSlots {u w : JoinedPhysicalModalL2 R a b S}
    (ε α vR : ℝ) (hs : ∀ i, fullShellScalarSlot i u = 0) :
    joinedFullDomainInterfaceForm ε α vR u w = 0 := by
  change radialConjugationLogRate α R *
    (⟪fullShellScalarSlot 1 u, fullShellScalarSlot 0 w⟫_ℝ +
      ⟪fullShellScalarSlot 0 u, fullShellScalarSlot 1 w⟫_ℝ) -
    (radialConjugationShiftRate α vR / ε) *
      (⟪fullShellScalarSlot 2 u, fullShellScalarSlot 1 w⟫_ℝ -
        ⟪fullShellScalarSlot 1 u, fullShellScalarSlot 2 w⟫_ℝ) = 0
  simp only [hs, inner_zero_left, add_zero, sub_zero, mul_zero]

private theorem innerBall_compLpL_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3))}
    (L : _ →L[ℝ] V) (hL : L e = 0) (u : ℝ) :
    L.compLpL 2 _ (joinedInnerBallField R a b S u e).fst = 0 := by
  let μ := Measure.prod (volume.restrict (Ioc 0 R)) (joinedAngularArea S • outerTransverseMeasure)
  let H := measurableSet_joinedInnerBallStrip u
  let H' := joinedInnerBallStrip_ne_top u R S
  let E := indicatorConstLp 2 H H' e
  change L.compLpL 2 μ E = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [L.coeFn_compLpL (p := 2) E, indicatorConstLp_coeFn (p := 2)
    (hs := H) (hμs := H') (c := e)] with x hx hy
  change L.compLpL 2 μ E x = 0
  rw [hx, show E x = _ from hy]
  by_cases hs : x ∈ Ioc 0 u ×ˢ (univ : Set (OuterTorus × UnitSphere))
  · simpa only [indicator_of_mem hs] using hL
  · simp only [indicator_of_notMem hs, map_zero]

private theorem ballEnergyForm_eq_zero_of_slots (α : ℝ) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    {u : JoinedPhysicalModalL2 R a b S} (h₀ : fullBallScalarSlot 0 u = 0)
    (h₁ : fullBallScalarSlot 1 u = 0) (hG : fullBallAngularSlot u = 0)
    (w : JoinedPhysicalModalL2 R a b S) : joinedFullDomainBallEnergyForm α v hv hden u w = 0 := by
  have hz (i j : Fin 3) {k : ℝ → ℝ} (hk : ContinuousOn k (Icc 0 R))
      (hi : fullBallScalarSlot i u = 0) : weightedBallPair i j hk u w = 0 := by
    change ⟪mulEnergyCoeff (ball_radial_memLp_top (S := S) hk) (fullBallScalarSlot i u),
      fullBallScalarSlot j w⟫_ℝ = 0
    rw [hi, map_zero, inner_zero_left]
  change weightedBallPair 0 0 _ u w + weightedBallPair 0 1 _ u w +
    weightedBallPair 1 1 _ u w + weightedBallPair 0 2 _ u w +
    ⟪fullBallAngularSlot u, fullBallAngularSlot w⟫_ℝ = 0
  rw [hz 0 0 _ h₀, hz 0 1 _ h₀, hz 1 1 _ h₁, hz 0 2 _ h₀, hG, inner_zero_left]
  simp only [add_zero]

private theorem shellEnergyForm_eq_zero_of_slots (c : OuterCoefficients)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) {u : JoinedPhysicalModalL2 R a b S}
    (hs : ∀ i, fullShellScalarSlot i u = 0) (hsG : fullShellAngularSlot u = 0)
    (w : JoinedPhysicalModalL2 R a b S) : joinedFullDomainShellEnergyForm c hP hb hq u w = 0 := by
  change ⟪mulShellCoeff hP (fullShellScalarSlot 1 u), fullShellScalarSlot 1 w⟫_ℝ +
    c.k * ⟪fullShellScalarSlot 1 u, fullShellScalarSlot 2 w⟫_ℝ +
    (c.eps * c.B) * ⟪fullShellScalarSlot 1 u, fullShellScalarSlot 0 w⟫_ℝ +
    (1 / 4 : ℝ) * ⟪mulShellCoeff hb (fullShellAngularSlot u), fullShellAngularSlot w⟫_ℝ +
    ⟪mulShellCoeff hq (fullShellScalarSlot 0 u), fullShellScalarSlot 0 w⟫_ℝ = 0
  rw [hs 1, hs 0, hsG]
  simp only [map_zero, inner_zero_left, mul_zero, add_zero]

/-- Section 5.6: adding full spatial support does not by itself give uniqueness on the *raw* energy
product. An independent ball value slot with all derivative slots zero is invisible to the native
form and has zero exterior trace. It is not a compatible first jet. Modal nonresonance concerns
solutions with compatible jets, not these extra elements of the ambient product. -/
theorem exists_joinedFullDomainEnergyForm_raw_kernel (hab : a < b) (hR : 0 < R) (hS : S ≠ 0)
    (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    ∃ u : JoinedPhysicalModalL2 R a b S, u ≠ 0 ∧ joinedPhysicalModalTrace hab u = 0 ∧
      ∀ w, joinedFullDomainEnergyForm α v c hv hden hP hb hq u w = 0 := by
  let e : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
    WithLp.toLp 2 (EuclideanSpace.single 2 1, 0)
  let u := joinedInnerBallField R a b S R e
  have he : e ≠ 0 := by
    intro h
    have heval := congrArg (fun x : WithLp 2
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3)) => x.fst 2) h
    simp [e] at heval
  refine ⟨u, joinedInnerBallField_ne_zero hR hR hS he,
    joinedPhysicalModalTrace_joinedInnerBallField hab e, fun w => ?_⟩
  have hp (i : Fin 3) (hi : i ≠ 2) : fullBallScalarSlot i u = 0 := by
    refine innerBall_compLpL_eq_zero (R := R) (a := a) (b := b) (S := S) (e := e) _ ?_ R
    change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) i = 0
    rw [PiLp.single_apply, ite_eq_right hi]
  have h₀ := hp 0 (by decide)
  have h₁ := hp 1 (by decide)
  have hG : fullBallAngularSlot u = 0 := by
    exact innerBall_compLpL_eq_zero (R := R) (a := a) (b := b) (S := S) (e := e)
      (WithLp.sndL 2 ℝ _ _) rfl R
  have hs (i : Fin 3) : fullShellScalarSlot i u = 0 := by
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S) i) 0 = 0
    exact map_zero _
  have hsG : fullShellAngularSlot u = 0 := rfl
  have hbal := ballEnergyForm_eq_zero_of_slots α v hv hden h₀ h₁ hG w
  have hsh := shellEnergyForm_eq_zero_of_slots c hP hb hq hs hsG w
  have hse := interfaceForm_eq_zero_of_shellSlots (w := w) c.eps α (v R) hs
  change (S ^ 2 / Real.sinh R ^ 2) * joinedFullDomainBallEnergyForm α v hv hden u w +
    (2 / c.eps) * joinedFullDomainShellEnergyForm c hP hb hq u w +
      joinedFullDomainInterfaceForm c.eps α (v R) u w = 0
  rw [hbal, hsh, hse, mul_zero, mul_zero, add_zero, add_zero]

end RawKernel

end NLW
