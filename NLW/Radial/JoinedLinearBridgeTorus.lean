module

public import NLW.Radial.OuterAverage
public import NLW.Radial.SmallProductTangential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Maps.OpenQuotient

/-! # Periodic smooth functions as functions on the torus

Sections 5.1 and 5.2. The energy inequality is stated for functions on the torus, and the joined
fields are smooth functions on its cover of period one in both angles. The file defines the function
on the torus given by a periodic smooth function, and proves its continuity and the formulas for its
derivatives in the radial variable and along the phase velocity.
-/

public section

open Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Z" => OuterTorus × UnitSphere

/-- The point of the torus with the given angles. -/
@[expose] def joinedLinearTorusMk (Θ : ℝ × ℝ) : OuterTorus := (↑Θ.1, ↑Θ.2)

/-- The angles in the unit cell of a point of the torus. -/
@[expose] noncomputable def joinedLinearTorusRep (θ : OuterTorus) : ℝ × ℝ :=
  (↑(AddCircle.equivIco 1 0 θ.1), ↑(AddCircle.equivIco 1 0 θ.2))

theorem joinedLinearTorusMk_rep (θ : OuterTorus) :
    joinedLinearTorusMk (joinedLinearTorusRep θ) = θ :=
  Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco

theorem joinedLinearTorusRep_mem (θ : OuterTorus) :
    joinedLinearTorusRep θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have h (x : UnitAddCircle) : (↑(AddCircle.equivIco 1 0 x) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h := (AddCircle.equivIco 1 0 x).2
    exact ⟨h.1, h.2.le.trans_eq (zero_add 1)⟩
  exact ⟨h _, h _⟩

theorem joinedLinearTorusMk_add (Θ Ω : ℝ × ℝ) (t : ℝ) :
    joinedLinearTorusMk Θ + outerPhaseShift Ω t = joinedLinearTorusMk (Θ + t • Ω) := by
  refine Prod.ext ?_ ?_
  · change (Θ.1 : UnitAddCircle) + ((Ω.1 * t : ℝ) : UnitAddCircle) = ((Θ.1 + t * Ω.1 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, mul_comm]
  · change (Θ.2 : UnitAddCircle) + ((Ω.2 * t : ℝ) : UnitAddCircle) = ((Θ.2 + t * Ω.2 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, mul_comm]

/-- A function of the outer variables as a function on the torus: the angles are taken in
the unit cell. -/
@[expose] noncomputable def joinedLinearDescent (u : Smooth) (x : ℝ) (θ : OuterTorus) (y : Space) : ℝ :=
  (u : Outer → ℝ) (x, joinedLinearTorusRep θ, y)

section Values

variable {u : Smooth}

/-- A periodic function takes equal values at angles with the same point of the torus. -/
theorem smallPeriodic_eq_of_mk_eq (hu : u ∈ smallPeriodic) (x : ℝ) (y : Space) {Θ Θ' : ℝ × ℝ}
    (h : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') :
    (u : Outer → ℝ) (x, Θ, y) = (u : Outer → ℝ) (x, Θ', y) := by
  have h₁ (s : ℝ) : Function.Periodic (fun r => (u : Outer → ℝ) (x, (r, s), y)) 1 := fun r => by
    have h := hu 0 (x, (r, s), y)
    simpa [smallTorusUnit] using h
  have h₂ (r : ℝ) : Function.Periodic (fun s => (u : Outer → ℝ) (x, (r, s), y)) 1 := fun s => by
    have h := hu 1 (x, (r, s), y)
    simpa [smallTorusUnit] using h
  have e₁ : (Θ.1 : UnitAddCircle) = Θ'.1 := congrArg Prod.fst h
  have e₂ : (Θ.2 : UnitAddCircle) = Θ'.2 := congrArg Prod.snd h
  calc
    (u : Outer → ℝ) (x, (Θ.1, Θ.2), y) = (h₁ Θ.2).lift (Θ.1 : UnitAddCircle) := rfl
    _ = (u : Outer → ℝ) (x, (Θ'.1, Θ.2), y) := by rw [e₁]; rfl
    _ = (h₂ Θ'.1).lift (Θ.2 : UnitAddCircle) := rfl
    _ = (u : Outer → ℝ) (x, (Θ'.1, Θ'.2), y) := by rw [e₂]; rfl

theorem joinedLinearDescent_mk (hu : u ∈ smallPeriodic) (x : ℝ) (Θ : ℝ × ℝ) (y : Space) :
    joinedLinearDescent u x (joinedLinearTorusMk Θ) y = (u : Outer → ℝ) (x, Θ, y) :=
  smallPeriodic_eq_of_mk_eq hu x y (joinedLinearTorusMk_rep _)

theorem joinedLinearDescent_shift (hu : u ∈ smallPeriodic) (Ω : ℝ × ℝ) (x t : ℝ) (θ : OuterTorus)
    (y : Space) : joinedLinearDescent u x (θ + outerPhaseShift Ω t) y =
      (u : Outer → ℝ) (x, joinedLinearTorusRep θ + t • Ω, y) := by
  nth_rewrite 1 [← joinedLinearTorusMk_rep θ]
  rw [joinedLinearTorusMk_add, joinedLinearDescent_mk hu]

private theorem isOpenQuotientMap_mk : IsOpenQuotientMap joinedLinearTorusMk :=
  IsOpenQuotientMap.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    QuotientAddGroup.isOpenQuotientMap_mk

/-- The function on the torus of a periodic smooth function is continuous. -/
theorem continuous_joinedLinearDescent (hu : u ∈ smallPeriodic) :
    Continuous fun q : ℝ × Z => joinedLinearDescent u q.1 q.2.1 q.2.2 := by
  have h : IsOpenQuotientMap (Prod.map id (Prod.map joinedLinearTorusMk id) :
      ℝ × (ℝ × ℝ) × UnitSphere → ℝ × Z) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id)
  refine h.continuous_comp_iff.1 ?_
  have h₁ : (fun q : ℝ × Z => joinedLinearDescent u q.1 q.2.1 q.2.2) ∘
      Prod.map id (Prod.map joinedLinearTorusMk id) =
      fun q : ℝ × (ℝ × ℝ) × UnitSphere => (u : Outer → ℝ) (q.1, q.2.1, q.2.2) :=
    funext fun q => joinedLinearDescent_mk hu q.1 q.2.1 q.2.2
  rw [h₁]
  exact (joinedSmoothAlgebra_contDiff u).continuous.comp (continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))))

theorem contDiff_joinedLinearDescent (u : Smooth) (x : ℝ) (θ : OuterTorus) :
    ContDiff ℝ ∞ (joinedLinearDescent u x θ) :=
  (joinedSmoothAlgebra_contDiff u).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

end Values

section Derivatives

/-- The derivative `Ω · ∂_Θ` along the phase velocity. -/
@[expose] noncomputable def joinedLinearPhase (Ω : ℝ × ℝ) : Derivation ℝ Smooth Smooth :=
  joinedAffineDerivation (0, Ω, 0) 0

/-- The rotation field in the ordered coordinate plane `(i, j)`, divided by `R`. -/
@[expose] noncomputable def joinedLinearPlane (R : ℝ) (ij : Fin 3 × Fin 3) : Outer →L[ℝ] Outer :=
  R⁻¹ • (ContinuousLinearMap.inr ℝ ℝ Cell ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space ∘L
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.1 : Space →L[ℝ] ℝ).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ ij.2) -
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.2 : Space →L[ℝ] ℝ).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ ij.1)) ∘L
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell)

/-- The derivative along the rotation field in an ordered coordinate plane, divided by `R`. -/
@[expose] noncomputable def joinedLinearAngular (R : ℝ) (ij : Fin 3 × Fin 3) :
    Derivation ℝ Smooth Smooth := joinedAffineDerivation 0 (joinedLinearPlane R ij)

theorem joinedLinearPlane_eq_zero (R : ℝ) (ij : Fin 3 × Fin 3) {z : Outer} (hz : z.2.2 = 0) :
    joinedLinearPlane R ij z = 0 := by
  simp [joinedLinearPlane, hz]

theorem joinedLinearPlane_apply (R : ℝ) (ij : Fin 3 × Fin 3) (z : Outer) :
    joinedLinearPlane R ij z = ((0 : ℝ), (0 : ℝ × ℝ), R⁻¹ •
      (z.2.2 ij.1 • EuclideanSpace.basisFun (Fin 3) ℝ ij.2 -
        z.2.2 ij.2 • EuclideanSpace.basisFun (Fin 3) ℝ ij.1)) := by
  simp [joinedLinearPlane]

variable (u : Smooth)

theorem phase_mem_smallPeriodic {u : Smooth} (hu : u ∈ smallPeriodic) (Ω : ℝ × ℝ) :
    joinedLinearPhase Ω u ∈ smallPeriodic := affineDerivation_mem_smallPeriodic hu _ fun _ => rfl

theorem angular_mem_smallPeriodic {u : Smooth} (hu : u ∈ smallPeriodic) (R : ℝ)
    (ij : Fin 3 × Fin 3) : joinedLinearAngular R ij u ∈ smallPeriodic :=
  affineDerivation_mem_smallPeriodic hu _ fun _ => joinedLinearPlane_eq_zero R ij rfl

theorem joinedSmoothRadial_phase (Ω : ℝ × ℝ) :
    joinedSmoothRadial (joinedLinearPhase Ω u) = joinedLinearPhase Ω (joinedSmoothRadial u) := by
  rw [← sub_eq_zero]
  exact (joinedAffineDerivation_comm _ _ _ _ u).trans
    (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) u)

theorem joinedSmoothRadial_angular (R : ℝ) (ij : Fin 3 × Fin 3) :
    joinedSmoothRadial (joinedLinearAngular R ij u) =
      joinedLinearAngular R ij (joinedSmoothRadial u) := by
  rw [← sub_eq_zero]
  refine (joinedAffineDerivation_comm _ _ _ _ u).trans
    (joinedAffineDerivation_eq_zero ?_ (by simp) u)
  rw [joinedLinearPlane_eq_zero R ij rfl]
  exact sub_self 0

theorem joinedLinearPhase_angular (Ω : ℝ × ℝ) (R : ℝ) (ij : Fin 3 × Fin 3) :
    joinedLinearPhase Ω (joinedLinearAngular R ij u) =
      joinedLinearAngular R ij (joinedLinearPhase Ω u) := by
  rw [← sub_eq_zero]
  refine (joinedAffineDerivation_comm _ _ _ _ u).trans
    (joinedAffineDerivation_eq_zero ?_ (by simp) u)
  rw [joinedLinearPlane_eq_zero R ij rfl]
  exact sub_self 0

private theorem hasFDerivAt_smooth (z : Outer) :
    HasFDerivAt (u : Outer → ℝ) (fderiv ℝ (u : Outer → ℝ) z) z :=
  ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) z).hasFDerivAt

theorem hasDerivAt_joinedLinearRadial (x : ℝ) (y : Cell) :
    HasDerivAt (fun s => (u : Outer → ℝ) (s, y)) ((joinedSmoothRadial u : Outer → ℝ) (x, y)) x := by
  have h := (hasFDerivAt_smooth u (x, y)).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  refine h.congr_deriv ?_
  change _ = fderiv ℝ (u : Outer → ℝ) (x, y) ((1, 0, 0) + 0)
  rw [add_zero]
  rfl

theorem hasDerivAt_joinedLinearPhase (Ω : ℝ × ℝ) (x t : ℝ) (Θ : ℝ × ℝ) (y : Space) :
    HasDerivAt (fun s : ℝ => (u : Outer → ℝ) (x, Θ + s • Ω, y))
      ((joinedLinearPhase Ω u : Outer → ℝ) (x, Θ + t • Ω, y)) t := by
  have h₁ : HasDerivAt (fun s : ℝ => Θ + s • Ω) Ω t := by
    simpa using ((hasDerivAt_id' t).smul_const Ω).const_add Θ
  have h := (hasFDerivAt_smooth u (x, Θ + t • Ω, y)).comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (h₁.prodMk (hasDerivAt_const t y)))
  refine h.congr_deriv ?_
  change _ = fderiv ℝ (u : Outer → ℝ) (x, Θ + t • Ω, y) ((0, Ω, 0) + 0)
  rw [add_zero]

theorem hasDerivAt_joinedLinearDescent_radial (x : ℝ) (θ : OuterTorus) (y : Space) :
    HasDerivAt (fun s => joinedLinearDescent u s θ y)
      (joinedLinearDescent (joinedSmoothRadial u) x θ y) x :=
  hasDerivAt_joinedLinearRadial u x (joinedLinearTorusRep θ, y)

theorem hasDerivAt_joinedLinearDescent_phase {u : Smooth} (hu : u ∈ smallPeriodic) (Ω : ℝ × ℝ)
    (x t : ℝ) (θ : OuterTorus) (y : Space) :
    HasDerivAt (fun s => joinedLinearDescent u x (θ + outerPhaseShift Ω s) y)
      (joinedLinearDescent (joinedLinearPhase Ω u) x (θ + outerPhaseShift Ω t) y) t := by
  rw [joinedLinearDescent_shift (phase_mem_smallPeriodic hu Ω)]
  simp only [joinedLinearDescent_shift hu]
  exact hasDerivAt_joinedLinearPhase u Ω x t _ y

/-- The angular derivatives of a slice are the slices of the rotation derivatives. -/
theorem scaledAngularWord_joinedLinearDescent (R : ℝ) (ij : Fin 3 × Fin 3) (x : ℝ)
    (θ : OuterTorus) : scaledAngularWord R [ij] (joinedLinearDescent u x θ) =
      joinedLinearDescent (joinedLinearAngular R ij u) x θ := by
  funext y
  have h := ((hasFDerivAt_smooth u (x, joinedLinearTorusRep θ, y)).comp y
    ((hasFDerivAt_const x y).prodMk ((hasFDerivAt_const (joinedLinearTorusRep θ) y).prodMk
      (hasFDerivAt_id y)))).fderiv
  change R⁻¹ * fderiv ℝ (joinedLinearDescent u x θ) y _ =
    fderiv ℝ (u : Outer → ℝ) (x, joinedLinearTorusRep θ, y) (0 + joinedLinearPlane R ij _)
  rw [zero_add, joinedLinearPlane_apply]
  have h₁ : fderiv ℝ (joinedLinearDescent u x θ) y = _ := h
  rw [h₁, ← smul_eq_mul, ← map_smul]
  rfl

end Derivatives

end NLW
