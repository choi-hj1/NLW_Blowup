module

public import NLW.Acoustic.OutwardFoliationCoefficients
public import NLW.Acoustic.TiltedShiftedStraighten
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The derivative matrix of the straightening map

(4.8), Lemma 6.5 and Theorem 3(i). The derivative of the straightening map sends the four slow
directions (the orbit direction and the three space directions) to combinations of the same four
directions. The angle derivative of the time function enters the row of the orbit direction. The
matrix pulls the radial conormal back to `dτ / (2 √τ)`, and its transpose is injective. These are
the two facts that turn round spheres into the levels of `τ`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space

variable {τ : Slow → ℝ} {rate : Angles}

/-- The coefficient of the direction `l` in the image of the direction `i`
under the derivative of the straightening map. -/
@[expose] def tiltedShiftedMatrix (rate : Angles) (τ : Slow → ℝ) (l i : Fin 4) (z : Slow) : ℝ :=
  (spacetimeBasisDirection l).1 * (spacetimeBasisDirection i).1 +
    ⟪(spacetimeBasisDirection l).2,
      (fderiv ℝ (tiltedShiftedMap τ) z (outwardFoliationDirection rate i)).2⟫_ℝ

/-- Expansion of a spacetime vector in the four directions. -/
private theorem tiltedShifted_sum_basis (p : ST) :
    ∑ l, ((spacetimeBasisDirection l).1 * p.1 + ⟪(spacetimeBasisDirection l).2, p.2⟫_ℝ) •
      spacetimeBasisDirection l = p := by
  refine Prod.ext ?_ ?_
  · simp [Fin.sum_univ_succ]
  · ext k
    fin_cases k <;> simp [Fin.sum_univ_succ, EuclideanSpace.inner_single_left]

/-- The derivative of the straightening map in the four slow directions. -/
theorem fderiv_tiltedShiftedMap_direction (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (i : Fin 4) :
    fderiv ℝ (tiltedShiftedMap τ) z (outwardFoliationDirection rate i) =
      ∑ l, tiltedShiftedMatrix rate τ l i z • outwardFoliationDirection rate l := by
  let l₀ : ST →L[ℝ] Slow := ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)
  have hl (l : Fin 4) : outwardFoliationDirection rate l = l₀ (spacetimeBasisDirection l) := rfl
  have h := congrArg l₀ (tiltedShifted_sum_basis ((spacetimeBasisDirection i).1,
    (fderiv ℝ (tiltedShiftedMap τ) z (outwardFoliationDirection rate i)).2))
  rw [map_sum] at h
  simp only [map_smul, ← hl] at h
  refine Eq.trans ?_ h.symm
  refine Prod.ext ?_ rfl
  rw [fderiv_tiltedShiftedMap_fst hτ hz hpos]
  rfl

theorem contDiffAt_tiltedShiftedMatrix (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (l i : Fin 4) : ContDiffAt ℝ ∞ (tiltedShiftedMatrix rate τ l i) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (tiltedShiftedMap τ)) z :=
    (contDiffAt_tiltedShiftedMap hτ hz hpos).fderiv_right (by simp)
  exact contDiffAt_const.add (contDiffAt_const.inner ℝ (h.clm_apply contDiffAt_const).snd)

theorem periodic_tiltedShiftedMatrix {d : Angles} (hτ : Periodic τ (d, 0)) (l i : Fin 4) :
    Periodic (tiltedShiftedMatrix rate τ l i) (d, 0) := fun z ↦ by
  have h : fderiv ℝ (tiltedShiftedMap τ) (z + (d, 0)) = fderiv ℝ (tiltedShiftedMap τ) z := by
    rw [← fderiv_comp_add_right, funext fun x ↦ tiltedShiftedMap_add hτ x, fderiv_add_const]
  simp only [tiltedShiftedMatrix, h]

/-- The matrix pulls the radial conormal at the straightened point back to
`dτ / (2 √τ)`. -/
theorem tiltedShiftedMatrix_normal (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (i : Fin 4) :
    ∑ l, tiltedShiftedMatrix rate τ l i z * outwardFoliationNormal (tiltedShiftedMap τ z).2 l =
      (2 * √(τ z))⁻¹ * outwardFoliationGradient rate τ z i := by
  set e := outwardFoliationDirection rate i with he
  have hs : 0 < √(τ z) := Real.sqrt_pos.mpr hpos
  have hn : ‖(tiltedShiftedMap τ z).2‖ = √(τ z) := norm_tiltedShiftedMap hz
  have hd := ((contDiffAt_tiltedShiftedMap hτ hz hpos).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the squared norm of the straightened point
  have h₁ : HasFDerivAt (fun x ↦ ‖(tiltedShiftedMap τ x).2‖ ^ 2)
      (2 • (innerSL ℝ (tiltedShiftedMap τ z).2).comp ((ContinuousLinearMap.snd ℝ Angles Space).comp
        (fderiv ℝ (tiltedShiftedMap τ) z))) z := hd.snd.norm_sq
  have h₂ : (fun x ↦ ‖(tiltedShiftedMap τ x).2‖ ^ 2) =ᶠ[𝓝 z] τ := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hz,
      (isOpen_lt continuous_const hτ.continuous).mem_nhds hpos] with x hx hx'
    rw [norm_tiltedShiftedMap hx, Real.sq_sqrt (le_of_lt hx')]
  have h₃ : outwardFoliationGradient rate τ z i =
      2 * ⟪(tiltedShiftedMap τ z).2, (fderiv ℝ (tiltedShiftedMap τ) z e).2⟫_ℝ := by
    have h := congrArg (fun l : Slow →L[ℝ] ℝ ↦ l e) (h₂.fderiv_eq.symm.trans h₁.fderiv)
    refine Eq.trans h ?_
    simp [two_smul, two_mul]
  -- the conormal is linear in the direction
  have h₄ : ∑ l, tiltedShiftedMatrix rate τ l i z *
      outwardFoliationNormal (tiltedShiftedMap τ z).2 l =
        ⟪‖(tiltedShiftedMap τ z).2‖⁻¹ • (tiltedShiftedMap τ z).2,
          (fderiv ℝ (tiltedShiftedMap τ) z e).2⟫_ℝ := by
    have h := congrArg (fun p : ST ↦ ⟪‖(tiltedShiftedMap τ z).2‖⁻¹ • (tiltedShiftedMap τ z).2,
      p.2⟫_ℝ) (tiltedShifted_sum_basis ((spacetimeBasisDirection i).1,
        (fderiv ℝ (tiltedShiftedMap τ) z e).2))
    refine Eq.trans ?_ h
    simp only [Prod.snd_sum, inner_sum, Prod.smul_snd, real_inner_smul_right]
    rfl
  rw [h₃, h₄, real_inner_smul_left, hn]
  field_simp

/-- The transposed matrix is injective. -/
theorem tiltedShiftedMatrix_transpose_injective (hτ : ContDiff ℝ ∞ τ) {z : Slow} (hz : z.2 ≠ 0)
    (hpos : 0 < τ z) (hrad : 0 < fderiv ℝ τ z (0, z.2)) {w : Fin 4 → ℝ}
    (hw : ∀ i, ∑ l, tiltedShiftedMatrix rate τ l i z * w l = 0) : w = 0 := by
  let q : Space := WithLp.toLp 2 fun j : Fin 3 ↦ w j.succ
  have hrow (i : Fin 4) : (spacetimeBasisDirection i).1 * w 0 +
      ⟪(fderiv ℝ (tiltedShiftedMap τ) z (outwardFoliationDirection rate i)).2, q⟫_ℝ = 0 := by
    rw [← hw i]
    simp [tiltedShiftedMatrix, Fin.sum_univ_succ, q, PiLp.inner_apply]
    ring
  have hinj := fderiv_tiltedShiftedMap_injective hτ hz hpos hrad
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (tiltedShiftedMap τ) z : Slow →ₗ[ℝ] Slow))).mp hinj ((0 : Angles), q)
  have hv' : fderiv ℝ (tiltedShiftedMap τ) z v = (0, q) := hv
  have hv₁ : v.1 = 0 := by
    rw [← fderiv_tiltedShiftedMap_fst hτ hz hpos v, hv']
  have hvsum : v = ∑ j : Fin 3, v.2 j • outwardFoliationDirection rate j.succ := by
    refine Prod.ext ?_ ?_
    · simp [hv₁, outwardFoliationDirection, Prod.fst_sum]
    · ext k
      fin_cases k <;> simp [Fin.sum_univ_three, outwardFoliationDirection]
  have hqq : ⟪q, q⟫_ℝ = 0 := by
    have h : (fderiv ℝ (tiltedShiftedMap τ) z v).2 = q := by rw [hv']
    nth_rewrite 1 [← h]
    rw [hvsum, map_sum, Prod.snd_sum, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h' := hrow j.succ
    rw [spacetimeBasisDirection_succ, zero_mul, zero_add] at h'
    rw [map_smul, Prod.smul_snd, real_inner_smul_left, h', mul_zero]
  have hq : q = 0 := inner_self_eq_zero.mp hqq
  have h₀ : w 0 = 0 := by
    have h := hrow 0
    rwa [hq, inner_zero_right, add_zero, spacetimeBasisDirection_zero, one_mul] at h
  funext i
  refine Fin.cases h₀ (fun j ↦ ?_) i
  exact congrArg (fun x : Space ↦ x j) hq

end NLW
