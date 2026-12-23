module

public import NLW.Acoustic.SeedTaperAtlas
public import NLW.Angular.InverseEquation
import NLW.Cauchy.Rotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled rotations in the charts of the layer

Section 4.2: the angular operators of the layer equation are the squares and pairings of the three
rotation fields scaled by `ε/J`. In a chart with translated angles a scaled rotation is `ε` times a
derivative in the chart position plus a derivative in the angles, with coefficients in the class. On
a function without angular dependence it gains a factor `ε` (`rot_eq_of_slow` in `SeedTaperRotate`).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

section Class

variable {K : Type*} {W : SeedTaperWindow K} {f : K → Lift → ℝ}

/-- The class is closed under square roots of functions with a positive lower
bound. -/
theorem SeedTaperClass.sqrt (h : SeedTaperClass W f) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ k, ∀ q ∈ W.dom k, c ≤ f k q) : SeedTaperClass W (fun k q ↦ √(f k q)) := by
  have hpos : ∀ k, ∀ q ∈ W.dom k, 0 < f k q := fun k q hq ↦ hc.trans_le (hlow k q hq)
  have hr : SeedTaperReg W fun k q ↦ √(f k q) :=
    ⟨fun k ↦ (h.reg.smooth k).sqrt fun q hq ↦ (hpos k q hq).ne',
      fun k z hz t s ↦ congrArg Real.sqrt (h.reg.per₁ k z hz t s),
      fun k z hz s t ↦ congrArg Real.sqrt (h.reg.per₂ k z hz s t)⟩
  have hinv := h.inv hc hlow
  have hz : SeedTaperJets W 0 (fun k q ↦ √(f k q)) := by
    obtain ⟨C, hC, b, hb⟩ := (h 0).exists_abs_le
    refine seedTaperJets_zero_of_abs_le hr (add_nonneg zero_le_one hC) b fun k q hq ↦ ?_
    have hw := one_le_pow₀ (W.one_le_wt hq) (n := b)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    have h1 := (le_abs_self _).trans (hb k q hq)
    have h2 : 0 ≤ C * W.wt q ^ b := mul_nonneg hC (zero_le_one.trans hw)
    refine ⟨by positivity, ?_⟩
    nlinarith only [h1, h2, hw]
  have hhalf : SeedTaperClass W fun (_ : K) (_ : Lift) ↦ (1 / 2 : ℝ) :=
    seedTaperClass_const (C := 1 / 2) fun _ ↦ by norm_num
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
    refine hz.succ_of_dir fun d ↦
      ((((hhalf n).mul (h.dir d n)).mul (ih.mul (hinv n)))).congr fun k q hq ↦ ?_
    have h0 := hpos k q hq
    have h1 := DFunLike.congr_fun
      (((h.reg.differentiableAt hq).hasFDerivAt.sqrt h0.ne').fderiv) d
    refine h1.trans ?_
    change 1 / (2 * √(f k q)) * fderiv ℝ (f k) q d = 1 / 2 * fderiv ℝ (f k) q d *
      (√(f k q) * (f k q)⁻¹)
    have h2 : √(f k q) * (f k q)⁻¹ = (√(f k q))⁻¹ := by
      have h3 := Real.sqrt_pos.mpr h0
      rw [← div_eq_mul_inv, div_eq_iff h0.ne', inv_mul_eq_div, eq_div_iff h3.ne',
        Real.mul_self_sqrt h0.le]
    rw [h2, one_div, mul_inv]
    ring

/-- A multiple `c ℓ` of a linear function which does not see the angles belongs
to the class if `c` and `c ℓ` are bounded on the charts. -/
theorem seedTaperClass_linear (ℓ : Lift →L[ℝ] ℝ) (hℓ : ∀ w, ℓ (0, w) = 0) {c : K → ℝ} {C D : ℝ}
    (hc : ∀ k, |c k| ≤ C) (hD : ∀ k, ∀ q ∈ W.dom k, |c k * ℓ q| ≤ D) :
    SeedTaperClass W (fun k q ↦ c k * ℓ q) := by
  have hang (z : ℝ × (ℝ × ℝ)) (a b : Angles) : ℓ (z, a) = ℓ (z, b) := by
    have h1 (a : Angles) : ((z, a) : Lift) = (z, 0) + (0, a) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [h1 a, h1 b, map_add, map_add, hℓ, hℓ]
  have hr : SeedTaperReg W fun k q ↦ c k * ℓ q :=
    ⟨fun k ↦ (contDiff_const.mul ℓ.contDiff).contDiffOn,
      fun k z _ t s ↦ congrArg (c k * ·) (hang z _ _),
      fun k z _ s t ↦ congrArg (c k * ·) (hang z _ _)⟩
  have hz : SeedTaperJets W 0 fun k q ↦ c k * ℓ q :=
    seedTaperJets_zero_of_abs_le hr (le_max_right D 0) 0 fun k q hq ↦ by
      rw [pow_zero, mul_one]
      exact (hD k q hq).trans (le_max_left _ _)
  intro n
  cases n with
  | zero => exact hz
  | succ n =>
    refine hz.succ_of_dir fun d ↦ ((seedTaperClass_const (W := W) (c := fun k ↦ c k * ℓ d)
      (C := C * |ℓ d|) fun k ↦ ?_) n).congr fun k q _ ↦ ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _)
    · exact DFunLike.congr_fun ((ℓ.hasFDerivAt (x := q)).const_mul (c k)).fderiv d

end Class

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The velocity of a rotation field in the chart, in units of the radius. -/
@[expose] def frame (a : Plane) (k : K) (q : Lift) : ℝ × ℝ :=
  let v : Space := A.point k q.1.2
  frameProjection (A.center k)
    (v a.1 • EuclideanSpace.basisFun (Fin 3) ℝ a.2 - v a.2 • EuclideanSpace.basisFun (Fin 3) ℝ a.1)

/-- The rotation field scaled by `ε/J` in the chart with translated angles. -/
@[expose] def rot (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  fderiv ℝ (F k) q ((0, A.eps (A.base k) • A.frame a k q), A.shear • A.frame a k q)

private theorem abs_component_le (x : Space) (hx : ‖x‖ ≤ 1) (m : Fin 3) : |x m| ≤ 1 :=
  (PiLp.norm_apply_le x m).trans hx

private theorem norm_basis (l : Fin 3) : ‖EuclideanSpace.basisFun (Fin 3) ℝ l‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one l

private theorem scaled_class (ℓ : Lift →L[ℝ] ℝ) (hℓ : ∀ w, ℓ (0, w) = 0)
    (hb : ∀ q : Lift, ℓ q ^ 2 ≤ q.1.2.1 ^ 2 + q.1.2.2 ^ 2) :
    SeedTaperClass A.toSeedTaperWindow (fun k q ↦ (A.radius (A.base k))⁻¹ * ℓ q) := by
  refine seedTaperClass_linear ℓ hℓ (C := 1) (D := 1) (fun k ↦ ?_) fun k q hq ↦ ?_
  · rw [abs_of_pos (inv_pos.mpr (A.radius_pos _))]
    exact inv_le_one_of_one_le₀ (A.one_le_radius _)
  · have hJ := A.radius_pos (A.base k)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hJ), inv_mul_le_iff₀ hJ, mul_one]
    refine abs_le_of_sq_le_sq ((hb q).trans ((A.disk_small k _ hq.1.2).trans ?_)) hJ.le
    linarith only [sq_nonneg (A.radius (A.base k))]

private def coordCLM (j : Fin 2) : Lift →L[ℝ] ℝ :=
  let Y := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y, (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y] j

private def unitCoord (l : Fin 3) (k : K) (q : Lift) : ℝ :=
  let u := (A.radius (A.base k))⁻¹ * coordCLM 0 q
  let v := (A.radius (A.base k))⁻¹ * coordCLM 1 q
  ![u, v, √(1 - (u * u + v * v))] l

private theorem unitCoord_class (l : Fin 3) :
    SeedTaperClass A.toSeedTaperWindow (A.unitCoord l) := by
  have hu : SeedTaperClass A.toSeedTaperWindow
      (fun k q ↦ (A.radius (A.base k))⁻¹ * coordCLM 0 q) :=
    A.scaled_class (coordCLM 0) (fun w ↦ rfl) fun q ↦ by
      change q.1.2.1 ^ 2 ≤ _
      linarith only [sq_nonneg q.1.2.2]
  have hv : SeedTaperClass A.toSeedTaperWindow
      (fun k q ↦ (A.radius (A.base k))⁻¹ * coordCLM 1 q) :=
    A.scaled_class (coordCLM 1) (fun w ↦ rfl) fun q ↦ by
      change q.1.2.2 ^ 2 ≤ _
      linarith only [sq_nonneg q.1.2.1]
  have h1 : SeedTaperClass A.toSeedTaperWindow fun (_ : K) (_ : Lift) ↦ (1 : ℝ) :=
    seedTaperClass_const (C := 1) fun _ ↦ by simp
  fin_cases l
  · exact hu
  · exact hv
  · refine (h1.sub ((hu.mul hu).add (hv.mul hv))).sqrt (c := 1 / 2) (by norm_num) fun k q hq ↦ ?_
    have hJ := A.radius_pos (A.base k)
    have h2 : q.1.2.1 ^ 2 + q.1.2.2 ^ 2 ≤ A.radius (A.base k) ^ 2 / 4 :=
      A.disk_small k _ hq.1.2
    change 1 / 2 ≤ 1 - ((A.radius (A.base k))⁻¹ * q.1.2.1 * ((A.radius (A.base k))⁻¹ * q.1.2.1) +
      (A.radius (A.base k))⁻¹ * q.1.2.2 * ((A.radius (A.base k))⁻¹ * q.1.2.2))
    have h3 : (A.radius (A.base k))⁻¹ * q.1.2.1 * ((A.radius (A.base k))⁻¹ * q.1.2.1) +
        (A.radius (A.base k))⁻¹ * q.1.2.2 * ((A.radius (A.base k))⁻¹ * q.1.2.2) =
          (q.1.2.1 ^ 2 + q.1.2.2 ^ 2) / A.radius (A.base k) ^ 2 := by
      field_simp
    have h4 : (q.1.2.1 ^ 2 + q.1.2.2 ^ 2) / A.radius (A.base k) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (pow_pos hJ 2)]
      linarith only [h2]
    rw [h3]
    linarith only [h4]

private theorem coe_point_eq_sum {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    (A.point k q.1.2 : Space) = ∑ l, A.unitCoord l k q •
      (sphereFrame (A.center k)).symm (EuclideanSpace.basisFun (Fin 3) ℝ l) := by
  have hJ := A.radius_pos (A.base k)
  rw [A.coe_point hq.1.2, frameChart_eq]
  simp_rw [← map_smul]
  rw [← map_sum]
  refine congrArg _ ?_
  apply PiLp.ext
  intro m
  have h3 : (A.radius (A.base k))⁻¹ * √(A.radius (A.base k) ^ 2 - (q.1.2.1 ^ 2 + q.1.2.2 ^ 2)) =
      √(1 - ((A.radius (A.base k))⁻¹ * q.1.2.1 * ((A.radius (A.base k))⁻¹ * q.1.2.1) +
        (A.radius (A.base k))⁻¹ * q.1.2.2 * ((A.radius (A.base k))⁻¹ * q.1.2.2))) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hJ.le), ← Real.sqrt_mul (sq_nonneg _)]
    refine congrArg Real.sqrt ?_
    rw [Real.sqrt_sq (inv_nonneg.mpr hJ.le)]
    field_simp
  fin_cases m
  · simp [Fin.sum_univ_three, unitCoord, coordCLM]
  · simp [Fin.sum_univ_three, unitCoord, coordCLM]
  · simpa [Fin.sum_univ_three, unitCoord, coordCLM] using h3

/-- The coefficients of the scaled rotations belong to the class. -/
theorem frame_class (a : Plane) :
    SeedTaperClass A.toSeedTaperWindow (fun k q ↦ (A.frame a k q).1) ∧
      SeedTaperClass A.toSeedTaperWindow (fun k q ↦ (A.frame a k q).2) := by
  have hcoord (m : Fin 3) :
      SeedTaperClass A.toSeedTaperWindow (fun k q ↦ (A.point k q.1.2 : Space) m) := by
    have h1 := SeedTaperClass.sum (W := A.toSeedTaperWindow) Finset.univ
      (F := fun (l : Fin 3) k q ↦ ((sphereFrame (A.center k)).symm
        (EuclideanSpace.basisFun (Fin 3) ℝ l)) m * A.unitCoord l k q)
      fun l _ ↦ (A.unitCoord_class l).const_mul (C := 1) fun k ↦
        abs_component_le _ (by rw [LinearIsometryEquiv.norm_map, norm_basis]) m
    refine h1.congr fun k q hq ↦ ?_
    rw [A.coe_point_eq_sum hq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hcomp (m : Fin 3) : SeedTaperClass A.toSeedTaperWindow (fun k q ↦
      (sphereFrame (A.center k) (EuclideanSpace.basisFun (Fin 3) ℝ a.2)) m *
          (A.point k q.1.2 : Space) a.1 -
        (sphereFrame (A.center k) (EuclideanSpace.basisFun (Fin 3) ℝ a.1)) m *
          (A.point k q.1.2 : Space) a.2) :=
    ((hcoord a.1).const_mul (C := 1) fun k ↦
      abs_component_le _ (by rw [LinearIsometryEquiv.norm_map, norm_basis]) m).sub
    ((hcoord a.2).const_mul (C := 1) fun k ↦
      abs_component_le _ (by rw [LinearIsometryEquiv.norm_map, norm_basis]) m)
  constructor
  · refine (hcomp 0).congr fun k q _ ↦ ?_
    simp only [frame, frameProjection, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · refine (hcomp 1).congr fun k q _ ↦ ?_
    simp only [frame, frameProjection, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring

end SeedTaperAtlas

end NLW
