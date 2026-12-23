module

public import NLW.Acoustic.OuterDampingZero
import NLW.Acoustic.OuterDampingSphere
import NLW.Acoustic.OuterDampingBudget
import NLW.Acoustic.OuterDampingSecondJet
import all NLW.Acoustic.OuterDampingUndamped
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith

/-! # Translation of the graph parameter

Section 4.1, (4.8), and Section 6.2, (6.6). The finite system does not contain the parameter of the
graphs. A slab with any parameters can be translated to one which starts at the parameter one. The
coefficients at zero difference depend on the phase through its values at unit directions only.

The results summarized here hold under the hypotheses of `exists_outerDampingUndamped`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

/-- The height with the parameter translated by `c`. -/
@[expose] def dampingShiftHeight (height : P → ℝ) (c : ℝ) (z : P) : ℝ := height (z.1 + c, z.2)

private theorem damping_shift_eq (c : ℝ) (z : P) : z + ((c, 0) : P) = (z.1 + c, z.2) :=
  Prod.ext rfl (add_zero _)

private theorem fderiv_damping_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : P → F) (c : ℝ) (x : P) :
    fderiv ℝ (fun z : P ↦ g (z.1 + c, z.2)) x = fderiv ℝ g (x.1 + c, x.2) := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := x) ((c, 0) : P)
  simp only [damping_shift_eq] at h
  exact h

/-- The geometry of the graphs after a translation of the parameter. -/
private theorem damping_shift_background (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : ℝ × ℝ)
    (height f : P → ℝ) (c : ℝ) (x : P) :
    acousticPhysicalTensorBackground mode ε J Ω (dampingShiftHeight height c) f x =
      acousticPhysicalTensorBackground mode ε J Ω height f (x.1 + c, x.2) := by
  have hs : acousticPhysicalHeightSpeed mode ε (dampingShiftHeight height c) =
      fun z ↦ acousticPhysicalHeightSpeed mode ε height (z.1 + c, z.2) := by
    funext z
    have h := fderiv_damping_shift height c z
    change fderiv ℝ (dampingShiftHeight height c) z = _ at h
    cases mode <;> simp only [acousticPhysicalHeightSpeed, h]
  have hg (F : P → ℝ) : acousticPhysicalSectionGradient J Ω (fun z ↦ F (z.1 + c, z.2)) =
      fun z ↦ acousticPhysicalSectionGradient J Ω F (z.1 + c, z.2) := by
    funext z i
    simp only [acousticPhysicalSectionGradient, fderiv_damping_shift F c z]
  have hshear : acousticPhysicalSectionGradient J Ω (dampingShiftHeight height c) =
      fun z ↦ acousticPhysicalSectionGradient J Ω height (z.1 + c, z.2) := hg height
  let b : P → ℝ := fun z ↦ mode.b ε (acousticPhysicalHeightSpeed mode ε height z)
  have hconn : acousticPhysicalConnection mode ε J Ω
      (fun z ↦ acousticPhysicalHeightSpeed mode ε height (z.1 + c, z.2))
      (fun z ↦ acousticPhysicalSectionGradient J Ω height (z.1 + c, z.2)) x =
      acousticPhysicalConnection mode ε J Ω (acousticPhysicalHeightSpeed mode ε height)
        (acousticPhysicalSectionGradient J Ω height) (x.1 + c, x.2) := by
    funext i
    unfold acousticPhysicalConnection acousticPhysicalConnectionTensor
    rw [fderiv_damping_shift (fun v ↦ acousticPhysicalSignedColumns mode ε
      (acousticPhysicalHeightSpeed mode ε height v)
        (acousticPhysicalSectionGradient J Ω height v) v.2.2 i) c x]
  have hb₁ := congrFun (hg b) x
  have hb₂ := congrArg (fun T ↦ T (1, (0, 0), 0)) (fderiv_damping_shift b c x)
  unfold acousticPhysicalTensorBackground
  rw [hs, hshear]
  dsimp only
  rw [hconn, show acousticPhysicalSectionGradient J Ω
    (fun z ↦ mode.b ε (acousticPhysicalHeightSpeed mode ε height (z.1 + c, z.2))) x = _ from hb₁,
    show fderiv ℝ (fun z ↦ mode.b ε (acousticPhysicalHeightSpeed mode ε height (z.1 + c, z.2))) x
      (1, (0, 0), 0) = _ from hb₂]
  rfl

theorem dampingZeroPoint_shift (ε J : ℝ) (Ω : ℝ × ℝ) (height f : P → ℝ) (c : ℝ)
    (pole y : UnitSphere) (t : ℝ) (θ : ℝ × ℝ) :
    dampingZeroPoint ε J Ω (dampingShiftHeight height c) f pole y t θ =
      dampingZeroPoint ε J Ω height f pole y (t + c) θ := by
  unfold dampingZeroPoint
  rw [damping_shift_background]

/-- The coefficients at zero difference depend on the phase through its values
at unit directions. -/
theorem dampingZeroPoint_congr_sphere {ε α L J : ℝ} (hR : nullSphereRadius (α * L) = ε * J)
    (Ω : ℝ × ℝ) (height : P → ℝ) {f₁ f₂ : P → ℝ} {pole y : UnitSphere} {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) (t : ℝ) (θ : ℝ × ℝ)
    (h₁ : ContDiffAt ℝ 2 f₁ (height (t, θ, (y : Space)), θ, (y : Space)))
    (h₂ : ContDiffAt ℝ 2 f₂ (height (t, θ, (y : Space)), θ, (y : Space)))
    (h : ∀ᶠ q in 𝓝 ((height (t, θ, (y : Space)), θ, (y : Space)) : P),
      ‖q.2.2‖ = 1 → f₁ q = f₂ q) :
    dampingZeroPoint ε J Ω height f₁ pole y t θ = dampingZeroPoint ε J Ω height f₂ pole y t θ := by
  have hj := scaledAcousticGraphJet_congr_sphere (J := nullSphereRadius (α * L))
    (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) h₁ (by simp))
    (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) h₂ (by simp))
    (eventually_dampingOrbit_sphere h) (acousticCapBasis pole y hcap)
    (acousticCapBasis_apply pole y hcap 0)
  have e₁ := (acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y pole hcap f₁
    (h₁.differentiableAt (by simp))).trans ((congrArg acousticOuterFirst hj).trans
      (acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y pole hcap f₂
        (h₂.differentiableAt (by simp))).symm)
  have e₂ := (acousticCapComparisonSecond_eq_scaledAcousticGraphJet hR Ω θ y pole hcap f₁
    h₁).trans ((congrArg acousticOuterSecond hj).trans
      (acousticCapComparisonSecond_eq_scaledAcousticGraphJet hR Ω θ y pole hcap f₂ h₂).symm)
  unfold dampingZeroPoint acousticCapBackground acousticPhysicalTensorBackground
  dsimp only
  rw [e₁, e₂]

/-- Sections 6.2 and 6.3: the structure of the undamped outer solution from an exact phase on a slab
with arbitrary parameters `s₀ ≤ t ≤ s₁`, with the bounds `DampingZeroBounds` and the condition `2 ^
18 * F * (s₁ - s₀) ≤ c * J`. The parameter is translated so that the slab starts at one. -/
theorem exists_outerDampingUndamped {k : ℕ} {ε α L J c F s₀ s₁ : ℝ} {Ω : ℝ × ℝ}
    {height graph : P → ℝ} (hε : 0 < ε) (hs : s₀ < s₁) (hJ : 4 ≤ J)
    (hR : nullSphereRadius (α * L) = ε * J) (hh : ContDiff ℝ ∞ height)
    (hhp : AcousticPhysicalPeriodic height) (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0)
    (hg : ContDiff ℝ k graph) (hgp : AcousticPhysicalPeriodic graph)
    (heq : ∀ t ∈ Icc s₀ s₁, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      scaledAcousticGraphRhs α L 0 (fun s ↦ graph (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, (y : Space))) y = 0)
    (hc : 0 < c) (hF : 0 < F)
    (hzero : ∀ t ∈ Icc s₀ s₁, ∀ (θ : ℝ × ℝ) (pole y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
        DampingZeroBounds ε α L J c F Ω height graph pole y t θ)
    (hreach : 2 ^ 18 * F * (s₁ - s₀) ≤ c * J) :
    ∃ v : OuterDampingUndamped k ε α L J 1 (1 + (s₁ - s₀)) Ω,
      v.height = dampingShiftHeight height (s₀ - 1) ∧ v.graph = graph := by
  have hin {t : ℝ} (ht : t ∈ Icc 1 (1 + (s₁ - s₀))) : t + (s₀ - 1) ∈ Icc s₀ s₁ :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hsm : ContDiff ℝ ∞ (dampingShiftHeight height (s₀ - 1)) :=
    hh.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  refine ⟨{
    height := dampingShiftHeight height (s₀ - 1)
    graph := graph
    mass := c
    flux := F
    eps_pos := hε
    start_pos := one_pos
    start_lt := by linarith only [hs]
    radius_large := hJ
    radius_eq := hR
    height_smooth := hsm
    height_periodic := fun i z ↦ ?_
    height_rate := fun x ↦ ?_
    graph_smooth := hg
    graph_periodic := hgp
    equation := fun t ht θ y ↦ heq _ (hin ht) θ y
    mass_pos := hc
    flux_pos := hF
    domain := fun t ht θ pole y hy ↦ ?_
    mass_lower := fun t ht θ pole y hy ↦ ?_
    flux_le := fun t ht θ pole y hy ↦ ?_
    reach := by
      rw [add_sub_cancel_left]
      exact hreach }, rfl, rfl⟩
  · have hz : (((z + acousticPhysicalAnglePeriod i).1 + (s₀ - 1),
        (z + acousticPhysicalAnglePeriod i).2) : P) =
        (z.1 + (s₀ - 1), z.2) + acousticPhysicalAnglePeriod i :=
      Prod.ext (add_right_comm _ _ _) rfl
    unfold dampingShiftHeight
    rw [hz, hhp i]
  · have h := fderiv_damping_shift height (s₀ - 1) x
    change fderiv ℝ (dampingShiftHeight height (s₀ - 1)) x = _ at h
    rw [h]
    exact hrate _
  · rw [dampingZeroPoint_shift]
    exact (hzero _ (hin ht) θ pole y hy).1
  · rw [dampingZeroPoint_shift]
    exact (hzero _ (hin ht) θ pole y hy).2.1
  · rw [dampingZeroPoint_shift]
    exact (hzero _ (hin ht) θ pole y hy).2.2

end NLW
