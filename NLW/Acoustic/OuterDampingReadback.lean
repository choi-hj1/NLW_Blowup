module

public import NLW.Acoustic.OuterDampingUndamped
public import NLW.Acoustic.FinitePhysicalConstraint
import NLW.Acoustic.FiniteFrameCovariance
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Tactic.Linarith

/-! # Reading derivatives of sections in different forms

Section 6.2. The finite system uses derivatives of continuous sections along the time and the
tangential flows, while the array of a graph is a function on the lifted section. If the two agree
on the sphere near a point, their derivatives in the directions of the system agree there. The
coefficients do not depend on the cap in whose frame they are read.

The results summarized here hold under the hypotheses of `finiteAcousticClockDirections_eq_fderiv`
and `section_time_eq_fderiv` and `finiteAcousticPointCoefficients_cap_eq`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingReadback : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The directional derivatives along `Y` of a section which agrees on the
sphere with a function on the lifted section. -/
theorem finiteAcousticClockDirections_eq_fderiv {J : ℝ} (hJ : J ≠ 0) (Ω : ℝ × ℝ) {g : C(X, Vec)}
    {d : L → C(X, Vec)}
    (hd : ∀ j, HasDerivAt (fun r ↦ g.comp (finiteAcousticTangentialFlow J j r)) (d j) 0)
    {A : P → Vec} {t : ℝ} {θ : ℝ × ℝ} {y : UnitSphere}
    (hA : DifferentiableAt ℝ A (t, θ, (y : Space)))
    (heq : ∀ᶠ z : E in 𝓝 (θ, (y : Space)), ∀ hz : ‖z.2‖ = 1,
      A (t, z) = g (((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)),
        ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩)) (i : Fin 4) :
    finiteAcousticClockDirections Ω
        (fun j ↦ d j (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) i =
      fderiv ℝ A (t, θ, (y : Space))
        (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ) := by
  rw [finiteAcousticPhysical_words_apply_eq_fderiv hJ Ω θ y g d hd i]
  obtain ⟨c, hc₀, hcn, hc⟩ := exists_finiteAcousticPhysical_orbit J Ω θ y i
  let Y := (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2
  have hc' : HasDerivAt c Y 0 := by
    have h := hc 0
    rwa [hc₀] at h
  have hlift : DifferentiableAt ℝ (finiteAcousticAmbientLift g) (θ, (y : Space)) :=
    (hasFDerivAt_finiteAcousticAmbientLift hJ (p := (θ, (y : Space)))
      (norm_ne_zero_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp y.property]
        exact one_ne_zero)) hd).differentiableAt
  have h₁ : HasDerivAt (fun r ↦ finiteAcousticAmbientLift g (c r))
      (fderiv ℝ (finiteAcousticAmbientLift g) (θ, (y : Space)) Y) 0 :=
    (hc₀.symm ▸ hlift.hasFDerivAt : HasFDerivAt (finiteAcousticAmbientLift g)
      (fderiv ℝ (finiteAcousticAmbientLift g) (θ, (y : Space))) (c 0)).comp_hasDerivAt 0 hc'
  have h₂ : HasDerivAt (fun r ↦ A (t, c r)) (fderiv ℝ A (t, θ, (y : Space)) (0, Y)) 0 :=
    (hc₀.symm ▸ hA.hasFDerivAt : HasFDerivAt A (fderiv ℝ A (t, θ, (y : Space)))
      (t, c 0)).comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) t).prodMk hc')
  have hev : (fun r ↦ A (t, c r)) =ᶠ[𝓝 0] fun r ↦ finiteAcousticAmbientLift g (c r) := by
    have hcc : Tendsto c (𝓝 0) (𝓝 (θ, (y : Space))) := hc₀ ▸ hc'.continuousAt
    filter_upwards [hcc.eventually heq] with r hr
    rw [hr (hcn r)]
    have h := finiteAcousticAmbientLift_unit g (c r).1
      ⟨(c r).2, mem_sphere_zero_iff_norm.mpr (hcn r)⟩
    exact h.symm
  have hgen' (i : Fin 4) : ((0 : ℝ), (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2) =
      acousticPhysicalSectionGenerators J Ω (y : Space) i.succ :=
    Fin.cases rfl (fun _ ↦ rfl) i
  have hgen : ((0 : ℝ), Y) = acousticPhysicalSectionGenerators J Ω (y : Space) i.succ := hgen' i
  rw [← hgen]
  exact h₁.unique (h₂.congr_of_eventuallyEq hev.symm)

/-- The time derivative of a path of sections which agrees at a point with a
function on the lifted section. -/
theorem section_time_eq_fderiv {a b : ℝ} (hab : a < b) {v : ℝ → C(X, Vec)} {V : C(X, Vec)} {t : ℝ}
    (ht : t ∈ Icc a b) (hv : HasDerivWithinAt v V (Icc a b) t) {A : P → Vec} {θ : ℝ × ℝ}
    {y : UnitSphere} (hA : DifferentiableAt ℝ A (t, θ, (y : Space)))
    (heq : ∀ᶠ s in 𝓝[Icc a b] t, A (s, θ, (y : Space)) =
      v s (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) :
    V (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      fderiv ℝ A (t, θ, (y : Space)) (1, (0, 0), 0) := by
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have h₁ : HasDerivWithinAt (fun s ↦ v s x) (V x) (Icc a b) t :=
    (ContinuousMap.evalCLM ℝ x : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivWithinAt t hv
  have h₂ : HasDerivAt (fun s ↦ A (s, θ, (y : Space)))
      (fderiv ℝ A (t, θ, (y : Space)) (1, (0, 0), 0)) t :=
    hA.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, (y : Space))))
  have h₃ := h₂.hasDerivWithinAt (s := Icc a b)
  have h₄ : HasDerivWithinAt (fun s ↦ A (s, θ, (y : Space))) (V x) (Icc a b) t :=
    h₁.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)
  exact ((uniqueDiffOn_Icc hab) t ht).eq_deriv _ h₄ h₃

/-- The coefficients read in the frames of two caps agree. -/
theorem finiteAcousticPointCoefficients_cap_eq {mode : FiniteGraphNormalization} {ε α ℓ δ γ : ℝ}
    {p q y : UnitSphere} {r s : ℝ} (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) (B : AcousticPhysicalBackgroundPoint)
    (hB : ∀ u v, B.prevHessian u v = B.prevHessian v u) (z : Vec) :
    ((acousticCapBackground p y B, z) ∈ finiteAcousticPointDomain mode ε α ℓ γ ↔
      (acousticCapBackground q y B, z) ∈ finiteAcousticPointDomain mode ε α ℓ γ) ∧
    ((acousticCapBackground q y B, z) ∈ finiteAcousticPointDomain mode ε α ℓ γ →
      finiteAcousticPointCoefficients mode ε α ℓ δ γ (acousticCapBackground p y B, z) =
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (acousticCapBackground q y B, z)) := by
  have hO := acousticCapFrameTransition_orthogonal p q y hp hq
  rw [acousticCapBackground_transition p q y hp hq B hB z]
  exact ⟨finiteAcousticPointDomain_changeFrame hO mode ε α ℓ γ _,
    fun h ↦ finiteAcousticPointCoefficients_changeFrame hO mode ε α ℓ δ γ _ h⟩

/-- In the frame of a cap the coefficients are the physical ones. -/
theorem finiteAcousticPointCoefficients_cap_physical {mode : FiniteGraphNormalization}
    {ε α ℓ δ γ : ℝ} (p y : UnitSphere) (B : AcousticPhysicalBackgroundPoint) (z : Vec) :
    finiteAcousticPointCoefficients mode ε α ℓ δ γ (acousticCapBackground p y B, z) =
      finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ (acousticCapBackground p y B, z) y :=
  finiteAcousticPointCoefficients_eq_physical mode ε α ℓ δ γ _ y rfl

/-- The ball of radius `1/8` about a point lies in its cap of radius `1/4`. -/
theorem mem_cap_quarter_of_dist {p y : UnitSphere} (h : dist y p < 1 / 8) :
    (y : Space) ∈ acousticSphericalCap p (1 / 4) := by
  have hd : ‖(y : Space) - (p : Space)‖ < 1 / 8 := by
    rwa [Subtype.dist_eq, dist_eq_norm] at h
  have hy₁ : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hp₁ : ‖(p : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hsq := norm_sub_sq_real (y : Space) (p : Space)
  rw [hy₁, hp₁, real_inner_comm] at hsq
  have hn := norm_nonneg ((y : Space) - (p : Space))
  have hd₂ : ‖(y : Space) - (p : Space)‖ ^ 2 ≤ 1 / 64 := by nlinarith only [hd, hn]
  rw [mem_acousticSphericalCap_iff (by norm_num) (by norm_num)]
  refine lt_of_lt_of_le ?_ (show 127 / 128 ≤ inner ℝ (p : Space) (y : Space) by
    nlinarith only [hsq, hd₂])
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- A cap contains the caps of smaller radius. -/
theorem acousticSphericalCap_mono {p : UnitSphere} {r s : ℝ} (h : r ≤ s) :
    acousticSphericalCap p r ⊆ acousticSphericalCap p s :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans_le h⟩

end NLW
